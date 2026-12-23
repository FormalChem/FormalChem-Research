# Archived: `studies/morse8-global-optimality/evidence/morse8_data/orbits/`

This directory is not present in the current checkout. It was removed from the
working tree in the v3.0 repository slim-down and remains fully preserved in the
immutable git tag `v3.0-pre-overhaul-archive`.

- **Archived path:** `studies/morse8-global-optimality/evidence/morse8_data/orbits/`
- **Archive tag:** `v3.0-pre-overhaul-archive`
- **Original size:** 286 MB
- **Original file count:** 385 files (including the sentinel `orbits/8_390.json` and the `8_390/` shard directory)
- **Why archived:** the orbit-shard JSON data dominate the working-tree size; the core
  coefficients (`cell_coefficients.json`, `orbit_coefficients.json`,
  `projection_coefficients.json`) and the Lean sources remain in tree.

## Restore

Recommended (isolated temporary worktree, no changes to your checkout):

```bash
tmpdir=$(mktemp -d)
git worktree add --detach "$tmpdir" v3.0-pre-overhaul-archive
# read "$tmpdir/studies/morse8-global-optimality/evidence/morse8_data/orbits/"
git worktree remove "$tmpdir"
```

In place (no staging-area pollution; check `git status` first):

```bash
git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits
```

After an in-place restore, verify the full 385-file set (for example
`git ls-tree -r --name-only v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits`)
before running the full orbit replay. Without `orbits/`, `Morse8Lean/orbit_data.py`
raises a `FileNotFoundError` with these restore instructions; core-only verification
(`verify.py .lake/packages` without `--archives`) does not need this directory.
