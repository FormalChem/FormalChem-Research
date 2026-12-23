"""Frozen task fragments are trusted. Only the by term comes from the model."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import axiom_guard as guard
from .sandbox import precheck


@dataclass(frozen=True)
class Task:
    # Shared owns every prefix constant. Replay only lexical scope (namespace, open,
    # section, universe, variable, include...) in Candidate and Spec.
    shared: str
    target: str
    scope: str = ""
    closing: str = ""
    prop: str = ""
    signature: str = ""
    reference: str = ""
    prop_module: str = "Shared"

    @property
    def header(self):
        return f"theorem {self.target.split('.')[-1]} {self.signature or ': ' + self.prop} := "

    @property
    def spec(self):
        return self.target + "_frozen"

    def source(self, body, spec=False):
        header = self.header if not spec else f"theorem {self.spec.split('.')[-1]} {self.signature} := "
        return f"import Shared\n{self.scope}\n{header}{body}\n{self.closing}\n"


class CompilationError(guard.Rejected):
    def __init__(self, stage, errors):
        self.stage, self.errors = stage, errors
        super().__init__(f"{stage}: {errors}")


def pool(workers=8):
    precheck(workers)
    return ThreadPoolExecutor(max_workers=workers)


LEAN = ["lake", "env", "lean", "-j1"]


def project(path):
    (path / "lakefile.toml").write_text('name = "Probe"\n')
    (path / "lake-manifest.json").write_text(json.dumps({
        "version": "1.3.0", "name": "Probe", "lakeDir": ".lake",
        "packagesDir": ".lake/packages", "packages": []}))


def compile_source(box, path, name, source, deadline, emit=False):
    args = [*LEAN, "--json"]
    (path / f"{name}.lean").write_text(source)
    with TemporaryDirectory() as out:
        if emit:
            args += ["-o", f"/out/{name}.olean"]
        result = box.run([*args, f"{name}.lean"], path, out if emit else None, deadline=deadline)
        messages = []
        for line in result.stdout.splitlines():
            if not line.strip():
                continue
            try:
                messages.append(json.loads(line))
            except json.JSONDecodeError:
                messages.append({"severity": "error", "data": f"non-json stdout: {line[:200]}", "pos": {"line": 0}})
        errors = [m for m in messages if m["severity"] == "error" or
                  (m["severity"] == "warning" and
                   any(word in m["data"] for word in ("sorry", "admit")))]
        if result.returncode or result.stderr or errors:
            raise CompilationError(name, errors or messages)
        if emit:
            # Only a regular .olean crosses the process boundary. Never promote
            # untrusted paths, symlinks, plugins, Lake files or executables.
            artifact = Path(out) / f"{name}.olean"
            if artifact.is_symlink() or not artifact.is_file():
                raise RuntimeError("missing or invalid olean")
            (path / artifact.name).write_bytes(artifact.read_bytes())


class Verifier:
    def __init__(self, box, task):
        self.box, self.task = box, task
        if bool(task.prop) == bool(task.signature) or bool(task.signature) != bool(task.reference):
            raise ValueError("provide a Prop or a signature plus frozen original proof")
        self.audit = guard.audit_source(task.target, task.prop or None,
                                        task.spec if task.signature else None, task.prop_module)

    def verify(self, body, deadline=None):
        guard.guard(body)
        task = self.task
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            project(path)

            def compile(name, source, emit=False):
                compile_source(self.box, path, name, source, deadline, emit)

            compile("Shared", task.shared, True)
            compile("Parse", guard.parser_source(task.scope, task.header, body, task.closing))
            compile("Candidate", task.source(body), True)
            # Spec is deliberately unavailable to the candidate.
            if task.signature:
                compile("Spec", task.source(task.reference, spec=True), True)
            result = self.box.run([*LEAN, "--stdin"], path, stdin=self.audit, deadline=deadline)
            return guard.check_output(result, task.target)
