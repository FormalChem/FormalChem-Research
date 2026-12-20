# Be²⁻ · Dirichlet ball \(R=12\)

[results.json](results.json) · [probe_screened_bf.py](probe_screened_bf.py)

$$
\rho_0(r)=\frac{3qb^2}{4\pi(r^2+b^2)^{5/2}},\quad
(a,q,b)=(1.600,5.547,1.671),\qquad
V_{\mathrm{res}}=\tfrac12D(\textstyle\sum_i\chi_i-\rho_0,\sum_i\chi_i-\rho_0)
 +\textstyle\sum_{i<j}(1/r_{ij}-D(\chi_i,\chi_j)).
$$

| Identity diagnostic | Value |
| --- | ---: |
| Random configurations | 3,072 |
| Closest \(r_{ij}/a\) | \(1.0000\times10^{-12}\) |
| Minimum sampled \(V_{\rm res}\) (Ha) | 2.057913 |
| Maximum scaled identity error | \(1.11\times10^{-15}\) |

| Energy or operator quantity | Value |
| --- | ---: |
| Screened base, finite difference (Ha) | −17.543063 |
| Screened base, rational Sturm lower bound (Ha) | −17.689268 |
| Inner projection rank | 210 |
| Gram spectrum, outward enclosure | \([0.002100,\ 73.746]\) |
| Projected block lower bound (Ha) | −17.675708 |
| Infinite complement lower bound (Ha) | −17.655268 |
| Screened Bazley–Fox continuum lower bound (Ha) | −17.675708 |
| Stage 2 bare-core Bazley–Fox lower bound (Ha) | −18.564 |
| Stage 2 bare-core Bazley–Fox ceiling (Ha) | \(-1613/90\) |
| Inherited continuum lower bound at \(R=12\) (Ha) | \(-10451/600\) |
| Neutral Slater upper bound (Ha) | −14.457740 |
| Neutral literature reference (Ha) | −14.667356 |

$$
\Phi_\alpha=V_{\mathrm{res}}^{-1}g_\alpha,\quad
G=\Phi^*V_{\mathrm{res}}\Phi,\quad
g_\alpha\in (1s)^2(2s,3s,2p)^4,\quad
H_{\mathrm{scr}}+P G^{-1}P\le H_{4,6}.
$$

## IMS · \(R_{\mathrm{in}}=6,\ R_{\mathrm{out}}=12\)

$$
(\chi_{\rm in},\chi_{\rm out})=(\cos\theta,\sin\theta),\quad
\theta=\tfrac\pi2\bigl(\operatorname{ramp}_{[6.5,11.5]}*\eta_{[-0.5,0.5]}\bigr),\quad
W_{\rm IMS}=-\tfrac12\textstyle\sum_i\theta'(r_i)^2,\quad
\|W_{\rm IMS}\|_\infty=3\pi^2/100.
$$

$$
E(4,6)\le E(4,5)\le E(4,4)\le U_{\rm Be}.
$$

| Outside \(m\) | Inside \(k\) | Lower bound after IMS (Ha) | Margin against \(U_{\rm Be}\) (Ha) |
| ---: | ---: | ---: | ---: |
| 0 | 6 | −17.714422 | −3.256682 |
| 1 | 5 | −17.646790 | −3.189050 |
| 2 | 4 | −17.489525 | −3.031786 |
| 3 | 3 | −17.256269 | −2.798529 |
| 4 | 2 | −14.904229 | −0.446489 |
| 5 | 1 | −9.532665 | +4.925075 |
| 6 | 0 | −1.977000 | +12.480740 |
