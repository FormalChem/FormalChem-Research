# Lean 4.34.1 kernel benchmark and allocation manifest

## Ordered gaps

The root degree is m=Rn as in verify_ordered.py. Each case uses one CPU and `decide +kernel`. The calculation forms Z, Q and P, checks the two exact divisions, a carry bound, the top Q₀ digit and all four coefficient signs. The homogeneous center is set to one for packing. The real-polynomial bridge is proved separately in `OrderedGapBridge.lean`.

| n | root degree m | Lean type checking (s) | process wall (s) | maximum RSS (MiB) |
|---:|---:|---:|---:|---:|
| 1 | 3 | 0.0747 | 5.83 | 776.4 |
| 2 | 6 | 0.0530 | 4.49 | 784.0 |
| 3 | 3 | 0.0221 | 4.78 | 784.0 |
| 6 | 6 | 0.1810 | 4.95 | 777.4 |
| 8 | 24 | 1.1500 | 3.84 | 908.9 |
| 10 | 30 | 2.3800 | 4.66 | 1165.5 |
| 14 | 42 | 14.3000 | 17.57 | 2520.4 |

## Uniform interior sample

| Selection | Checked arithmetic | Commands | Summed type checking (s) | Summed wall (s) | Maximum RSS (MiB) |
|---|---|---:|---:|---:|---:|
| 100 box positions, β orders 18–27 and q orders 13–22 | rounded power or Bernstein lower bound compared with the enclosure error | 1 | 7.89 | 15.10 | 898.9 |
| 10 β-strip rows, orders 18–27 | negative controls times rounded axis ratios compared with leader capacities | 1 | 6.50 | 39.78 | 845.2 |
| rectangle (480,115), 75,439 negative monomials and 11 anchors | integer ceilings, exact subtotals and strict capacity for each anchor | 35 | 45.07 | 408.21 | 925.9 |
| 2,739 distinct axis comparisons from the strip and rectangle selections | coupled-integral and degree-raising bounds computed from both exponent tuples, rounded up at 96 bits | 43 | 53.96 | 100.55 | 811.3 |
| box (18,13), complete jet and contraction calculation | 999 axis jets from their exponents, 23,435 coefficient vectors, both rounding errors, exact packed output and a strict sign | 126 | 137.29 | 403.54 | 854.0 |

Integer polynomial coefficients, anchor assignments and selected orders come from the frozen Python input. The 100-position sign run starts at the enclosed integer polynomials. The strip and rectangle capacity rows start at the rounded charges. The axis row independently recomputes those ratios. Type-checking counters include separate profiled runs of the same inputs where the timing run omitted profiling. A dash marks an incomplete profiler series. All times exclude queue wait. Summed process wall includes startup, elaboration and kernel checking. The source-to-polynomial identity and global coverage for the interior remain separate proof obligations.

## Allocation

| Work | Suggested unit | Number of units |
|---|---|---:|
| Ordered degrees 1–35 | one module through m=42, then bands in the outer gap degree | 119 projected |
| Interior box | up to 100 uncovered positions sharing β orders | 163 for 16,272 positions |
| β strips | up to 10 contiguous fixed orders | 47 for 462 rows |
| q strips | up to 10 contiguous fixed orders | 11 for 110 rows |
| Rectangle | one module per small anchor, up to 3,072 terms per part of anchor 8, plus the total | 35 measured |

For a banded implementation, store factor coefficients as univariate packed rows in the inner gap. For each requested output band compute all contributing factor-row convolutions. The width bounds the size of the output object and needs a separate memory measurement for the factor rows. The measured n=14 packed output sets the reference size.

| n | m | maximum v rows per unit | units |
|---:|---:|---:|---:|
| 14 | 42 | 325 | 1 |
| 16 | 48 | 254 | 2 |
| 20 | 60 | 168 | 3 |
| 25 | 75 | 111 | 6 |
| 29 | 87 | 83 | 9 |
| 32 | 96 | 69 | 11 |
| 35 | 105 | 58 | 15 |

### Time projection

Two-point extrapolations of the measured monolithic type-checking counter use T(m)=T(42)·(m/42)^p. The two calibrations show the sensitivity to the measured range. Neither model includes band-boundary work or predicts peak memory.

| Calibration by root degree | exponent p | sum for all 35 degrees (minutes) |
|---|---:|---:|
| 24, 42 | 4.50 | 73.0 |
| 30, 42 | 5.33 | 137.9 |

### Uniform box arithmetic

The 92 contraction modules for (18,13) used 94.93 seconds of type checking. At that fixed cost, replaying each of the 16,272 positions separately would consume 429 serial hours for contraction alone. Higher Taylor orders have different integer sizes. The 163 planned batches cover the final sign checks only.

For a batch with common β order, certify the β-axis jets once. Multiply that packed row by the shared sparse coefficient table once, including the two error bounds. Reuse the output for all q columns in the batch. Certify each q-axis jet once per order. Measure this shared contraction on one full batch before projecting a completion time for the interior.

The finite ordered cases still require the two-variable packed arithmetic to imply the coefficient inequalities of mixedDeriv_of_ordered_gap. For the uniform interior, prove that the sparse table represents uniformInteriorSquare, connect the enclosed coefficients to rounded_jet_pos, and combine the box, both strips, the rectangle and the low-order region into a proof for every Taylor index. The resulting positive-center derivative and the unconditional boundary theorem feed the frozen rectangle implications.

Use independent modules and the shared build queue. Schedule larger ordered degrees alone until their band working set is measured. For the uniform runs, include the imported libraries in each worker’s resident-memory allowance. Keep the combined execution ceiling at six CPUs and 8 GiB.

## Reproduction

- The semantic proof build and axiom audit use `bash Conjectures/RefinedBMV/lean_alln/verify.sh` from the worktree root.
- `benchmark.sh` replays the measured stages and audits their exported theorems. `kernel_samples.py` emits the uniform comparison inputs and the corresponding Lean modules. `box_sample.py` emits the independent (18,13) calculation. Both use python-flint 0.9.0.
- Set P to `Conjectures/RefinedBMV/lean_alln` and set `LEAN_PATH=$PWD/$P/.olean_alln:$PWD/$P/../lean/.olean_ew`. The timing command is `CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1 ./scripts/build_queue.sh /usr/bin/time -f "wall=%e rss_kib=%M exit=%x" lake env lean -o "$P/.olean_alln/M.olean" "$P/.olean_alln/M.lean"`. Substitute the generated module name for M. Supplemental integer checks can use queued `lean` with the full search path printed by queued `lake env printenv LEAN_PATH`.
- `verification.log` includes the successful checks and earlier attempts that hit process limits.
