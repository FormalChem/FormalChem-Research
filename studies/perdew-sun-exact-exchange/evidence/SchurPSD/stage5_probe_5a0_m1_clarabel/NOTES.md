# Probe 5A-0 · M1

~~~ini
verdict = UNDECIDED
C_PS = 1.0924372144738432
verified_interval = [1.091817185786182128324665626, 1.093356981797905517777606727]
lower_exact_replay = True

[Clarabel primal | sampled caps, all log-k bands, absolute contact-band bound]
grid = 408 r, 937 diagonal k, 521 symbol omega
audit = 3295 r, 6548 diagonal k, 40001 symbol omega, 721 contact omega per shifted grid
columns = shells, train k, raw E, finite feasible E, worst audit H, min audit K, max audit M
coarse = 684, 46, 1.0918725555444424, 1.091871946984998, -0.006433655543859703, -0.0006914670599170249, 1.0000345208107975
fine = 1015, 58, 1.0918655598877227, 1.0918655468818848, -0.005445308693859086, -0.0004690864009761568, 1.0003731931872186
coupled = 583, 97, 1.0912697870208505, 1.0912697840978849, -3.5118837199198976e-05, -2.0434608458900904e-07, 1.0000137542568184
best_grid_K_Rayleigh_mid_high = [-0.0001685244928421215, -0.00015940255135880153]
new_full_spectrum_feasible = false

[HiGHS + Clarabel | 189 x 431, E4 dimension 31, Y dimension 14, omega 0:0.25:20]
pricing = 160 + 37 rounds from Stage 4
projection = round 110, 21 PSD blocks of size 3, 17 row exchanges, 28 HiGHS pricing rounds
columns = training C, training deficit, offset deficit 883x1097, repaired C, repaired deficit 883x1097, repaired deficit 857x1360
dual = 1.0932489709071573, 2.6632912760410113e-08, 0.00017933322731583656, 1.0932869770794584, 0.0, 0.0
continued = 1.0932381172348422, 1.9790143154357074e-08, 0.00022277964742298956, 1.0932678794768182, 0.0, 0.0
projected = 1.0932075308414797, 1.1310689680427838e-06, 0.00015661253387821983, 1.093242998150822, 0.0, 0.0
polished = 1.093200816681803, 6.708069274577232e-09, 0.00014935179157007927, 1.0932351528777398, 0.0, 0.0
min_pricing_eig_E4_Y_polished = [-0.007131581644110077, -1.714077281861493e-05]
best_repair = polished / refined
best_repaired_C = 1.0932224435758622
gap_to_C_PS = 0.0007852291020189472
refined_knots = 1114
refined_deficits_883x1135_857x1183 = [0.0, 0.0]
pricing_converged = false
new_continuum_certificate = not_run

[Track 5A]
architecture = Dual+Primal Squeeze
dual = HiGHS pricing + active Hermitian subspace SDP + hat refinement + uniform Yukawa tail sign + interval panels
primal = adaptive log-k phases and cutoffs + compact Rayleigh cuts + continuum marginal and operator bounds
decision = certified upper < C_PS or full-spectrum lower > C_PS
~~~
