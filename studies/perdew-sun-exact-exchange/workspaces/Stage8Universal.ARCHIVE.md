# Archived: `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`

This directory is not present in the current checkout. It was removed from the
working tree in the v3.0 repository slim-down and remains fully preserved in the
immutable git tag `v3.0-pre-overhaul-archive`.

- **Archived path:** `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`
- **Archive tag:** `v3.0-pre-overhaul-archive`
- **Original size:** 92 MB
- **Original file count:** 3,768 files (including the sentinels `verify.py`, `verify_d512.py`, `Main.lean`)
- **Why archived:** the Stage 8 universal development carries 3,768 Lean source and
  certificate files; the verification records were preserved in tree at
  `studies/perdew-sun-exact-exchange/evidence/Stage8Universal/Verification.txt` (D=128)
  and `studies/perdew-sun-exact-exchange/evidence/Stage8Universal/Verification.D512.txt`
  (D=512). `Stage8N2Sharp/` and `SchurPSD/` remain in tree.

## Restore

Recommended (isolated temporary worktree, no changes to your checkout):

```bash
tmpdir=$(mktemp -d)
git worktree add --detach "$tmpdir" v3.0-pre-overhaul-archive
# read "$tmpdir/studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/"
git worktree remove "$tmpdir"
```

In place (no staging-area pollution; check `git status` first):

```bash
git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal
```

After an in-place restore, verify the full 3,768-file set before running
`verify.py` / `verify_d512.py`; a partial restore is rejected by
`scripts/check_repo.py` and `scripts/verify.py`.
