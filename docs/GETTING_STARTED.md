# Getting Started

A five-minute path from opening the repository to verifying a result.

## 1. Read a study

Each directory under [`studies/`](../studies/) is one self-contained research study:

- `paper/main.pdf` — the compiled manuscript (496 pages across all 23 studies).
- `README.md` — a one-page English landing page with the key result and verification command.
- `README.zh-CN.md` — a Chinese deep-dive guide.
- `evidence/` and `workspaces/` — verification artifacts and standalone Lean developments, where present.

Start with the index in [`studies/README.md`](../studies/README.md), or with the four flagship
results highlighted on the [home page](../README.md). For the full list including the 8 foundational
`lean/Papers/` suites and the 8 `lean/ComparatorChallenges/`, see [`docs/CATALOG.md`](CATALOG.md).

## 2. Verify one study

The uniform entry point is [`scripts/verify.py`](../scripts/verify.py), driven by
[`registry/studies.json`](../registry/studies.json):

```bash
python3 -B scripts/verify.py --list                      # all 23 studies grouped by chemlib domain
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py perdew-sun-exact-exchange --dry-run
```

Without `--dry-run` the script runs the study's verification command(s) from the repository root:

```bash
python3 -B scripts/verify.py lj2d-crystallization        # rooted verifier (Lean rebuild + axiom audit)
python3 -B scripts/verify.py perdew-sun-exact-exchange   # Stage 8 universal D=128 / D=512 and two-electron sharp-constant verifiers
python3 -B scripts/verify.py morse8-global-optimality    # Morse8Lean workspace verifier + audit
```

Full Lean builds require the pinned toolchain (`leanprover/lean4:v4.36.0`) and prebuilt dependencies:

```bash
lake exe cache get
```

See [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for every individual command, worker-count
option, and external certificate archive.

## 3. Check repository integrity (fast, no Lean)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py   # 19/19 locked statements
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms # layout, registries, links
```

`check_repo.py --skip-axioms` validates the 19 statement-lock digests, every path in the
registries, the 23 study directories (PDFs, English and Chinese READMEs), zero broken relative
links, zero case collisions, and zero TeX intermediates. Drop `--skip-axioms` to also run the live
Lean axiom audit of all 1,118 registered `verified_declarations` across 108 module groups (with 18 `audited_declarations` across 8 module groups cataloged separately for the `statement_audited` entries).

## 4. Build Lean libraries directly

[`lakefile.toml`](../lakefile.toml) sets `defaultTargets = []`, so a bare `lake build` is a no-op.
Build explicit targets instead:

```bash
lake build Papers
lake build Conjectures.Mohar.General.MoharAllD
lake build ComparatorChallenges.ComplexBalancedGAC
bash scripts/build_all.sh          # GACPersistence + Papers + ComparatorChallenges + Conjectures
```

Standalone workspaces bundled inside studies use isolated `LEAN_PATH`s and their own runners; the
exact command for each is in `registry/studies.json` and printed by `scripts/verify.py --list`.

## 5. Where things live

```text
studies/    23 self-contained studies (paper/, README.md, README.zh-CN.md, evidence/, workspaces/)
lean/       Lean 4 sources: Papers/ (8), ComparatorChallenges/ (8), Conjectures/ (root library)
docs/       This guide, CATALOG.md, ARCHITECTURE.md, REPRODUCIBILITY.md
registry/   studies.json, workspaces.json, formalization.yaml, statement_hashes.json
scripts/    verify.py, check_repo.py, check_statement_hashes.py, verify_axioms.sh, build_all.sh
vendor/     Read-only third-party proof base (openai-math-persistence, Apache-2.0)
```

Every formalized result is checked with zero `sorry` and the standard axiom set
`{propext, Classical.choice, Quot.sound}`; each paper states its own trust boundary (what is
kernel-checked, what is certified by exact-arithmetic replay, and what is proved analytically).

Superseded drafts, exploratory workspaces, and the historical audit archive are preserved in the
immutable tag `v2.0-pre-cleanup-archive` (`git checkout v2.0-pre-cleanup-archive -- <path>`);
`v1.0-chemlib-v0.5.0-archive` holds the pre-`chemlib@v0.9.0` snapshot.
