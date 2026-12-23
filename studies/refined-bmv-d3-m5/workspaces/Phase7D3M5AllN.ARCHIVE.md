# Archived: `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`

This directory is not present in the current checkout. It was removed from the
working tree in the v3.0 repository slim-down and remains fully preserved in the
immutable git tag `v3.0-pre-overhaul-archive`.

- **Archived path:** `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`
- **Archive tag:** `v3.0-pre-overhaul-archive`
- **Original size:** 33 MB
- **Original file count:** 5,101 files (including the sentinels `verify.py` and `AllN.lean`)
- **Why archived:** the 5,100-module all-`n` development carries 5,101 files; the
  `evidence/` directory and the root-Lake companion modules
  `lean/Conjectures/RefinedBMV/` remain in tree.

## Restore

Recommended (isolated temporary worktree, no changes to your checkout):

```bash
tmpdir=$(mktemp -d)
git worktree add --detach "$tmpdir" v3.0-pre-overhaul-archive
# read "$tmpdir/studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/"
git worktree remove "$tmpdir"
```

In place (no staging-area pollution; check `git status` first):

```bash
git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN
```

After an in-place restore, verify the full 5,101-file set (for example
`git ls-tree -r --name-only v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN`)
before running `verify.py`; a partial restore is rejected by
`scripts/check_repo.py` and `scripts/verify.py`.
