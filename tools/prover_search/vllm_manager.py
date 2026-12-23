"""Local-only, offline vLLM. Workers inherit the supervised orchestrator's process group."""

from contextlib import contextmanager
import json
import os
import re
import secrets
import socket
import subprocess
import sys
import time
from urllib.error import URLError
from urllib.request import Request, ProxyHandler, build_opener


@contextmanager
def server(config, revision, deadline):
    if not re.fullmatch("[a-f0-9]{40}", revision):
        raise ValueError("missing pinned HF revision")
    if not os.environ.get("PROBE_ATTEMPT") or len(os.environ["CUDA_VISIBLE_DEVICES"].split(",")) != config["gpus"]:
        raise RuntimeError("missing supervisor or incorrect TP allocation")
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    base = f"http://127.0.0.1:{port}/v1/"
    key = secrets.token_urlsafe()
    env = dict(os.environ, VLLM_API_KEY=key, HF_HUB_OFFLINE="1")
    env.pop("HF_ENDPOINT", None)
    args = [sys.executable, "-m", "vllm.entrypoints.openai.api_server",
            "--host", "127.0.0.1", "--port", str(port),
            "--model", config["model"], "--revision", revision, "--tokenizer-revision", revision,
            "--tensor-parallel-size", str(config["gpus"]), "--dtype", "bfloat16",
            "--gpu-memory-utilization", "0.88", "--max-model-len", "32768",
            "--enable-prefix-caching" if config["prefix_caching"] else "--no-enable-prefix-caching"]
    opener = build_opener(ProxyHandler({}))

    def request(route, end, data=None):
        remaining = end - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("model deadline")
        req = Request(base + route, data=json.dumps(data).encode() if data else None,
                      headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"})
        with opener.open(req, timeout=remaining) as response:
            return json.load(response)

    def generate(prompt, n, seed, end):
        data = request("chat/completions", end, dict(model=config["model"], seed=seed, n=n,
                       messages=[dict(role="user", content=prompt)], temperature=config["temperature"],
                       max_tokens=8192))
        return [item["message"]["content"] for item in data["choices"]]

    process = subprocess.Popen(args, env=env)
    try:
        while time.monotonic() < deadline:
            if process.poll() is not None:
                raise RuntimeError(f"vLLM exited {process.returncode}")
            try:
                models = request("models", min(deadline, time.monotonic() + 2))
            except (URLError, TimeoutError):
                models = {"data": []}
            if config["model"] in {m["id"] for m in models["data"]}:
                yield generate
                return
            time.sleep(1)
        raise TimeoutError("vLLM startup")
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
