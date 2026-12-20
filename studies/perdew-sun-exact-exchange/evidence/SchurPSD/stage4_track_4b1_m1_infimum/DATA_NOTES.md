# WP-4B-1

```ini
base_commit = a21378d8
cpu_affinity = 0-2
CRNT_BUILD_SLOTS = 8
PYTHONDONTWRITEBYTECODE = 1
OMP_NUM_THREADS = 2
OPENBLAS_NUM_THREADS = 2
MKL_NUM_THREADS = 2
LP_threads = 1
pricing_limits = eig > -1e-5 | 150 rounds | 1200 s | 7 GiB
compiler = g++ 12.3.0
flags = -std=c++17 -O3 -frounding-math -ffp-contract=off -pthread
reference_source = ../m1_cert_10938/verify_m1_mellin.cpp
reference_threads = 6 (unmodified)
extension_source = verify_extended.cpp
extension_threads = 3
reference_driver = ../m1_cert_10938/certify_m1_mellin.py
extension_driver = certify_extended.py
outputs = compatible.json, extended.json, summary.json
```

## Replay

```bash
# PY = SDP venv python3
export PY
bash replay.sh verify
# Full search and replacement of the two inputs and summary
bash replay.sh regenerate
```

## Dictionary

```ini
seed = ../stage3_track_b2_lean_cert/fine_12_13_trim.json
training = 189 theta x 431 u, active row exchange in both coordinates
knots = 216 dyadic
whitening = normalized radial E Gram at theta=1, u=1e-10, eigenvalue > 1e-6 lambda_max
dimension = 25 radial + 1 contact
archive = 7 nonnegative block weights
1A = real E(0:2), real Y, omega 0:0.5:7, archived Gaussian modulation
1B = complex E(0:2), real Y, omega 0:0.5:7 plus 8,9,10,12
1B_seed = active 1A rays
1B_phase = Re[theta^(i omega) conj(v_i) v_j]
1B_mixed_prototype = Y_(a theta) <= (a theta/k)^2, Y_a <= 1, charge both cross terms to alpha
1B_remainder = degree 16 tensor Lobatto, affine hat subtraction of bidegree <= (7,1)
1B_hat_min = both endpoints + every interior knot after subtraction
repair = 1207 theta x 1721 u
offset_holdout = 883 theta x 1097 u
refined_1B = frozen Gram factors and alpha, one-pass radial lift, 1112 dyadic knots
refined_1B_holdout = 883 theta x 1133 u
prototype_grid = contact 2^-39, hats 2^-48, knots 2^-35, alpha 2^-52
prototype_cost = exact Fraction ceiling (driver), second upward integer check with 2e-12 allowance
prototype_pi = Machin, integer enclosure in C++ and rational enclosure in Python
residual = theta^3 (1-alpha (1+theta) u) + 2 theta^2 u Kreg - h(u) - theta^6 h(theta u)
pricing_scope = finite, separate budgets per dictionary
comparison = additional rounds and frequencies in 1B, no isolated sine attribution
```

## Rejected exports

```text
1A initial, archived Y weight 0
KeyError: 'Y'
1A active rank-one Y, 641 x 1097 holdout, maximum positive deficit 0
positive residual at node t=0.0930725 u=0.55115 lower=1.08774e-07
counterexample
continuum verification failed
1A correction, low-theta mesh refinement, full canonical replay below
1B refined 35-bit knots, initial integer checker on 32-bit grid
fixed point grid
1B correction, integer weights at 35 bits, maximum knot 128
```

## Full-spectrum primal

```ini
source = ../m1_beyond/non_gram_obstruction/witness.json
proof = primal.py module docstring
radial_marks = cubic interpolation, even center, zero outer boundary
summation = degree <= 22, 23 forward-difference samples per segment
normalization = lambda^3 = I/(pi N), c = (1-eps)/(pi lambda^4 I)
density = c R_ij b_i/b_j^3 (f_i*f_j)(u/b_i), i=j half, theta=b_j/b_i
R = rational unit vectors, north pole + five stereographic points
C5_separation = 4 sum_edges R_ij - sum_ij R_ij > 0 on five vectors only
K = c T_omega^* T_omega + 2w exp(-k)
contact = B=K1, BB^* <= M(0) K
A = 1-eps+2w
M_all_r <= 1-eps+2w/pi^2
E = c lambda^6 D(G_t*rho) + 2w/pi
heat_loss <= 4 pi t ||rho||_2^2
weak_duality = E <= alpha A + c0 + 4 pi int u h(u) M(u) du
control = first row, outer_group_cells=0
columns = outer_group_cells E_lower E_upper
```

```text
five zones {'mesh': 16, 'evaluated': 81900, 'cuts': (12, 13, 14, 15), 'permutation': (1, 2, 5, 3, 4), 'ordering': 'maximum before heat, upper for the entire 16-bin search', 'E_lower': '1.091639813170369549914825514', 'E_upper': '1.091639813170369549914825516'}
0 1.091817185786182128324665626 1.091817185786182128324665628
8589934592 1.091312134560316817415648078 1.091312134560316817415648080
4294967296 1.091805343880103412446751443 1.091805343880103412446751445
2147483648 1.091816864281247681257256853 1.091816864281247681257256855
1073741824 1.091817176400951544914866659 1.091817176400951544914866661
536870912 1.091817185502517234709981087 1.091817185502517234709981089
268435456 1.091817185777462536174790929 1.091817185777462536174790931
134217728 1.091817185785911863925836713 1.091817185785911863925836715
67108864 1.091817185786173716970682663 1.091817185786173716970682665
33554432 1.091817185786181866004968389 1.091817185786181866004968391
16777216 1.091817185786182120135516627 1.091817185786182120135516629
8388608 1.091817185786182128068884903 1.091817185786182128068884905
4194304 1.091817185786182128316674511 1.091817185786182128316674513
2097152 1.091817185786182128324415936 1.091817185786182128324415938
1048576 1.091817185786182128324657824 1.091817185786182128324657826
524288 1.091817185786182128324665382 1.091817185786182128324665384
262144 1.091817185786182128324665619 1.091817185786182128324665621
131072 1.091817185786182128324665626 1.091817185786182128324665628
65536 1.091817185786182128324665626 1.091817185786182128324665628
```


## prototype

```text
prototype mixed True
exact c0 17/4096 exact upper objective 1040231627549148191265349/196608000000000000000000
FE_UPWARD/FE_DOWNWARD and gradual underflow PASS
unit self-tests PASS
rational cost PASS contact and hats, C <= 5290891660307/1000000000000
mixed alpha charge <= 0.00026306707342553705
direct Delta tail / exp(-a_min*u) <= -7.771237455658947e-05 for u >= 64
small theta in (0,3.814697265625e-06] h floor 1.52587890625e-05; small-scale large-u tail PASS
finished slab 1/56 panels=121 boxes=121
finished slab 11/56 panels=389 boxes=389
finished slab 21/56 panels=632 boxes=632
finished slab 31/56 panels=768 boxes=768
finished slab 41/56 panels=771 boxes=771
finished slab 51/56 panels=771 boxes=771
PASS covering (0,1] x [0,infinity); theta slabs 56 initial radial panels 35 radial tail slabs 57 greatest cutoff 64 evaluated panels 772 accepted panels 772 polynomial boxes visited 772 accepted polynomial leaves 772 absolute-envelope leaves 1188 final compact-cover leaves 1960 total threads 3 seconds 0.64650433800000007
extended continuum certified C <= 5.290891660305
prototype mixed False
exact c0 17/4096 exact upper objective 1040231627549148191265349/196608000000000000000000
FE_UPWARD/FE_DOWNWARD and gradual underflow PASS
unit self-tests PASS
rational cost PASS contact and hats, C <= 5290891660307/1000000000000
mixed alpha charge <= 0
pure E tail <= -8.7689024475178916e-05 times exp(-p0 u^2)
small theta in (0,3.814697265625e-06] h floor 1.52587890625e-05; small-scale large-u tail PASS
finished slab 1/56 panels=56 boxes=56
finished slab 11/56 panels=393 boxes=393
finished slab 21/56 panels=669 boxes=669
finished slab 31/56 panels=767 boxes=767
finished slab 41/56 panels=770 boxes=770
finished slab 51/56 panels=772 boxes=772
PASS covering (0,1] x [0,infinity); theta slabs 56 initial radial panels 35 radial tail slabs 57 greatest cutoff 64 evaluated panels 772 accepted panels 772 polynomial boxes visited 772 accepted polynomial leaves 772 absolute-envelope leaves 1188 final compact-cover leaves 1960 total threads 3 seconds 0.43408244700000004
extended continuum certified C <= 5.290891660305
```

## compatible_verify

```text
exact c0 108945257455164127516783/302231454903657293676544 exact upper objective 5677678669520254804371704120278692342600957715050949/5192296858534827628530496329220096000000000000000000
objective ceiling 1.093481136424 cube-comparison Fx ceiling 1.175121862523
exact Gram factors 175 blocks 17
3D full regularized Schur Gram PASS: 14 points, seed 10938, D=32, 105 independent entry enclosures, max |offdiag| <= 1/1000, Gershgorin lambda_min >= 1004 > 0
FE_UPWARD/FE_DOWNWARD and gradual underflow PASS
direct Delta tail / exp(-a_min*u) <= -2.3160092400488107e-12 for u >= 64
small theta in (0,1.1641532182693482e-10] h floor 1.3334518674431211e-12; small-scale large-u tail PASS
finished slab 11/103 panels=1372 boxes=1562159
finished slab 21/103 panels=2200 boxes=2171801
finished slab 31/103 panels=3079 boxes=2591069
finished slab 41/103 panels=3657 boxes=2811526
finished slab 51/103 panels=4046 boxes=2968268
finished slab 61/103 panels=4347 boxes=3104985
finished slab 71/103 panels=4635 boxes=3211386
finished slab 81/103 panels=4900 boxes=3334489
finished slab 91/103 panels=5164 boxes=3446548
finished slab 101/103 panels=5272 boxes=3503825
finished slab 1/103 panels=7362 boxes=22316203
PASS covering (0,1] x [0,infinity); theta slabs 103 initial radial panels 59 radial tail slabs 104 greatest cutoff 128 evaluated panels 7362 accepted panels 5729 polynomial boxes visited 22316203 accepted polynomial leaves 8766424 absolute-envelope leaves 2056 final compact-cover leaves 8768480 total threads 6 seconds 120.35320773600001
continuum certified C <= 1.093481136424 Fx <= 1.175121862523
```

## extended_verify

```text
exact c0 109926419658647141998667/302231454903657293676544 exact upper objective 17031552036714621473766404236238092666526061120748199/15576890575604482885591488987660288000000000000000000
FE_UPWARD/FE_DOWNWARD and gradual underflow PASS
unit self-tests PASS
rational cost PASS contact and hats, C <= 1093385868899/1000000000000
mixed alpha charge <= 0
direct Delta tail / exp(-a_min*u) <= -4.3138539669561226e-10 for u >= 64
small theta in (0,2.3283064365386963e-10] h floor 1.3334518674431211e-12; small-scale large-u tail PASS
finished slab 1/100 panels=2010 boxes=517587
finished slab 11/100 panels=2223 boxes=523084
finished slab 21/100 panels=3158 boxes=535755
finished slab 31/100 panels=3773 boxes=536484
finished slab 41/100 panels=4268 boxes=538731
finished slab 51/100 panels=4716 boxes=539193
finished slab 61/100 panels=5018 boxes=539495
finished slab 71/100 panels=5286 boxes=539763
finished slab 81/100 panels=5541 boxes=540018
finished slab 91/100 panels=5766 boxes=540243
PASS covering (0,1] x [0,infinity); theta slabs 100 initial radial panels 80 radial tail slabs 101 greatest cutoff 256 evaluated panels 5874 accepted panels 5208 polynomial boxes visited 540351 accepted polynomial leaves 192304 absolute-envelope leaves 3588 final compact-cover leaves 195892 total threads 3 seconds 74.459408727000011
extended continuum certified C <= 1.093385868897
```

## refined_verify

```text
exact c0 109926419658647141998667/302231454903657293676544 exact upper objective 1089990532194506022268754956572329156481010244242615211/996920996838686904677855295210258432000000000000000000
FE_UPWARD/FE_DOWNWARD and gradual underflow PASS
unit self-tests PASS
rational cost PASS contact and hats, C <= 1093356981800/1000000000000
mixed alpha charge <= 0
direct Delta tail / exp(-a_min*u) <= -4.3138539669561226e-10 for u >= 64
small theta in (0,2.3283064365386963e-10] h floor 1.3334518674431211e-12; small-scale large-u tail PASS
finished slab 1/100 panels=1753 boxes=570837
finished slab 11/100 panels=2419 boxes=652217
finished slab 21/100 panels=3292 boxes=710958
finished slab 31/100 panels=3906 boxes=711688
finished slab 41/100 panels=4437 boxes=713969
finished slab 51/100 panels=4880 boxes=714428
finished slab 61/100 panels=5173 boxes=714721
finished slab 71/100 panels=5470 boxes=715018
finished slab 81/100 panels=5685 boxes=715233
finished slab 91/100 panels=5955 boxes=715503
PASS covering (0,1] x [0,infinity); theta slabs 100 initial radial panels 80 radial tail slabs 101 greatest cutoff 256 evaluated panels 6036 accepted panels 5291 polynomial boxes visited 715584 accepted polynomial leaves 260402 absolute-envelope leaves 3584 final compact-cover leaves 263986 total threads 3 seconds 75.838304643000001
extended continuum certified C <= 1.093356981798
```

## Pricing and independent holdout

```text
track   rounds  stop     sampled objective   min pricing eigenvalue  holdout      max positive deficit   continuum ceiling
1A      150     rounds   1.093456866197549   -0.002029042244685689   883 x 1097   0                     1.093481136424
1B      150     rounds   1.093330538616360   -0.001149956398925692   883 x 1097   0                     1.093385868897
1B refined (same factors and alpha, no further pricing)               883 x 1133   0                     1.093356981798
```

## Resource measurements

```text
entry elapsed_s max_RSS_KiB
ref_build 4.43 195840
ext_build 6.79 203520
prototype 1.16 12800
primal 7.89 14080
compatible 525.27 1220064
compatible_repair 56.62 122936
compatible_verify 133.26 21188
extended 439.44 1365824
extended_repair 64.33 124208
extended_verify 75.24 17920
refine 72.31 118540
refined_verify 76.34 20480
```

## Endpoints

```ini
lower_floor = 1.091817185786182128324665626
upper_ceiling = 1.093356981797905517777606727
width_ceiling = 0.001539796011723389452942
goal_width = 0.0003
width_goal_met = false
target = 1174/1000 * 3/4 * (6/pi)^(1/3)
verdict = UNDECIDED
exact_fractions = summary.json [lower_exact, upper_exact, bracket_width_exact]
```
