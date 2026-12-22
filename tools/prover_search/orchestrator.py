"""Whole-term generation, compiler feedback, and append-only progress."""

from concurrent.futures import as_completed
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from time import monotonic

from .axiom_guard import Rejected
from .budget_ledger import clock
from .lean_verifier import CompilationError, Task, Verifier, pool
from .sandbox import Sandbox
from .vllm_manager import server


def prompt_for(item, config):
    task = Task(**item["task"])
    signature = task.signature or ": " + task.prop
    symbols = set(re.findall(r"\w+", signature))
    # The frozen per-task premise pool contains only admitted upstream signatures.
    def overlap(text):
        return len(symbols.intersection(re.findall(r"\w+", text)))

    premises = sorted(item.get("premises", []), key=overlap, reverse=True)[:config["premises"]]
    context = "\n".join([item["context"], *premises])[-12000:]
    return (f"{context}\n{task.scope}\ntheorem _formalchem_target {signature} :=\n"
            "Return only a complete Lean 4 by proof. No declarations or options.")


def proof_text(output):
    code = re.fullmatch(r"```(?:lean4?)?\s*\n(.*?)\n```", output.strip(), re.S)
    return (code[1] if code else output).strip()


def rank(errors):
    text = "\n".join(m["data"] for m in errors)
    return ("unexpected token" in text, text.count("⊢"), -max(
        (m["pos"]["line"] for m in errors), default=0))


def search(item, config, verifier, generate, deadline, stopping=lambda: False):
    prompt = prompt_for(item, config)
    requests = [(prompt, config["samples"])]
    result = dict(status="guard_rejected", llm_calls=0, repair_rounds_used=0, initial_samples=0)
    try:
        with pool() as workers:
            for turn in range(config["repair_rounds"] + 1):
                futures, failures = {}, []
                for query, count in requests:
                    if stopping() or monotonic() >= deadline:
                        raise TimeoutError
                    seed = item["seed"] + result["llm_calls"]
                    outputs = generate(query, count, seed, deadline)
                    if not outputs:
                        result.setdefault("rejections", []).append("empty generation batch")
                        result["status"] = "failed"
                        continue
                    if len(outputs) != count:
                        result.setdefault("rejections", []).append(
                            f"short generation batch: got {len(outputs)} expected {count}")
                    result["llm_calls"] += len(outputs)
                    result["repair_rounds_used"] = turn
                    if turn == 0:
                        result["initial_samples"] = len(outputs)
                    for output in outputs:
                        proof = proof_text(output)
                        futures[workers.submit(verifier.verify, proof, deadline)] = proof
                for future in as_completed(futures):
                    body = futures[future]
                    try:
                        audit = future.result()
                    except CompilationError as exc:
                        if exc.stage == "Candidate":
                            failures.append((rank(exc.errors), body, exc.errors))
                            result["status"] = "failed"
                        elif exc.stage == "Parse":
                            result.setdefault("rejections", []).append(f"parse: {str(exc)[:280]}")
                        else:
                            raise
                    except Rejected as exc:
                        result.setdefault("rejections", []).append(str(exc)[:300])
                    except (TimeoutError, subprocess.TimeoutExpired):
                        result["status"] = "timeout"
                    except (RuntimeError, OSError, json.JSONDecodeError) as exc:
                        result.setdefault("rejections", []).append(f"verifier_error: {str(exc)[:280]}")
                        result["status"] = "failed"
                    else:
                        for other in futures:
                            other.cancel()
                        result.update(status="verified", proof=body, audit=audit)
                        return result
                if not failures:
                    break
                requests = [(prompt + "\nPrevious proof:\n" + body + "\nLean diagnostics:\n" +
                             json.dumps(errors, ensure_ascii=False)[:6000] +
                             "\nReturn a corrected complete by proof.", 1)
                            for _, body, errors in sorted(failures, key=lambda f: f[:2])[:config["repair_width"]]]
    except TimeoutError:
        result["status"] = "timeout"
    return result


def append(path, row):
    with path.open("a") as out:
        print(json.dumps(row, ensure_ascii=False), file=out)
        out.flush()
        os.fsync(out.fileno())


def run_items(items, config, generate, output, make_verifier, end, stopping, attempt):
    output.mkdir(parents=True, exist_ok=True)
    progress = output / "progress.jsonl"
    done = set()
    if progress.exists():
        for line in progress.read_text().splitlines():
            if not line.strip():
                continue
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            if row.get("status") != "not_run" and "lemma_id" in row:
                done.add(row["lemma_id"])
    seconds = (config["gpu_seconds"] - config["fixed_seconds"]) // len(items) // config["gpus"]
    for item in items:
        name = item["lemma_id"]
        if name in done:
            continue
        start = monotonic()
        if stopping() or start >= end:
            result = dict(status="not_run", llm_calls=0)
        else:
            result = search(item, config, make_verifier(item), generate, min(start+seconds, end), stopping)
        if "proof" in result:
            path = output / f"{name}.{attempt}.lean"
            with path.open("x") as proof:
                proof.write(Task(**item["task"]).source(result.pop("proof")))
            result["verified_proof_path"] = str(path)
        result.update(lemma_id=name, attempt_id=attempt, tactic_expansions=0,
                      gpu_seconds=0 if result["status"] == "not_run" else
                      config["gpus"] * math.ceil(monotonic() - start))
        append(progress, result)


def worker(job, config, output):
    stopped = False

    def stop(*_):
        nonlocal stopped
        stopped = True

    signal.signal(signal.SIGUSR1, stop)
    soft_ns = int(os.environ["PROBE_SOFT_NS"])
    end = monotonic() + max(0.0, (soft_ns - clock()) / 1e9)
    attempt = os.environ["PROBE_ATTEMPT"]

    def verifier(item):
        box = Sandbox(item["snapshot"], output.parents[2] / "build-slots",
                      item["libraries"], config["lean_timeout"])
        return Verifier(box, Task(**item["task"]))

    with server(config, job["revisions"][config["model"]], end) as generate:
        run_items(job["items"], config, generate, output, verifier, end,
                  lambda: stopped or clock() >= soft_ns, attempt)


if __name__ == "__main__":
    worker(json.loads(sys.stdin.read()), json.loads(sys.argv[1]), Path(sys.argv[2]))
