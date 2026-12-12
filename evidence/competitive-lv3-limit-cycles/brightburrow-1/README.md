# Seven Certified Limit Cycles in Zeeman Class 26 (3-Species Competitive Lotka–Volterra)

## Claim and Record Comparison

We certify the existence of strictly competitive 3-species Lotka–Volterra systems

$$\dot x_i = x_i \sum_{j=1}^3 a_{ij}(1 - x_j), \qquad i = 1, 2, 3, \qquad A = (a_{ij}) \in \mathbb{Q}_{>0}^{3\times 3},$$

in **Zeeman stable-nullcline class 26** possessing at least **7 pairwise distinct hyperbolic limit cycles** in $\mathbb{R}_{>0}^3$.

- **Target addressed:** Secondary per-class target (Zeeman Class 26), via the exact focal-value and full-rank Jacobian unfolding route specified in the problem verification note.
- **Prior frontier for Class 26:** 5 cycles in Wang–Shao–Dai (`arXiv:2611.29524v2`, Dec 2026; order-5 weak focus); 6 cycles in open PRs `#227` and `#230` (order-6 weak focus; PR `#227` reports that no weak focus of order 7 was found in classes 26, 28, or 29).
- **This contribution:** An independently discovered weak focus of **exact order 7** in Zeeman Class 26 with a certified full-rank 7-parameter unfolding, establishing at least **7** hyperbolic limit cycles for rational Class 26 matrices. The main Class 27 target ($\ge 10$ cycles) is not addressed.

## Parameterization and Certified Witness

Setting time scale $a_{11} = 1$ and fixing the exact rational entry $a_{32} = h = \frac{127}{100}$, the remaining six free parameters on the Hopf hypersurface $\mathcal{H}$ are $\xi = (b, d, e, f, g, i) = (a_{12}, a_{21}, a_{22}, a_{23}, a_{31}, a_{33})$, with $c = a_{13}$ determined by the Routh–Hurwitz Hopf condition $\det(A) = \operatorname{tr}(A)\,S$:

$$c_{\mathcal{H}}(\xi) = \frac{S_0 \operatorname{tr}(A) - D_0}{d h + (1 + i) g}, \qquad S = S_0 - c_{\mathcal{H}}(\xi)\,g = \omega^2 > 0,$$

where $\operatorname{tr}(A) = 1 + e + i$, $S_0 = e + i + ei - bd - fh$, and $D_0 = (ei - fh) - b(di - fg)$.

The script `run.py` certifies a unique exact order-7 weak focus $\xi_* \in \operatorname{int}(X)$ inside the 6-dimensional closed box $X = \xi_0 + [-10^{-30}, 10^{-30}]^6$ centered at the explicit 55-decimal rational point $\xi_0$:

- $b_0 \approx 0.024682266601842519$
- $d_0 \approx 4.530729051454137663$
- $e_0 \approx 0.606264189296109857$
- $f_0 \approx 0.094727459191638094$
- $g_0 \approx 2.866329451008978413$
- $i_0 \approx 9.271379840851036173$
- $c_{\mathcal{H}}(\xi_0) \approx 4.591314287454797215$

## Proof and Verification Architecture (`run.py`)

`run.py` uses **only the Python 3 standard library** (`fractions`, `json`, `math`, `time`) and implements outward-rounded dyadic fixed-point integer-interval arithmetic (`PREC = 340` fractional bits, $\approx 102$ decimal digits). Every arithmetic primitive (`+`, `-`, `*`, `/`, `sqr`, `sqrt`) rounds lower endpoints down and upper endpoints up using exact Python integer floor/ceiling arithmetic and `math.isqrt`, and is self-tested before running.

1. **Convention validation:** `run.py` first reproduces the published Class 26 order-5 benchmark from Wang–Shao–Dai (`arXiv:2611.29524v2`, `anc/data/classes/class_26_order_5.json`), matching $L_1 = \dots = L_4 = 0$, $L_5 = -2.6038844804531005 \times 10^{-7}$, $\partial_c \operatorname{Re}\lambda = 0.049442780432158$, and Zeeman Class 26.
2. **Positivity, Hopf chart, and transversality on $X$:** Across the entire box $X$, `run.py` certifies $a_{ij} > 0$ for all $i,j$, $S \approx 2.10620 > 0$, $\operatorname{tr}(A) \approx 10.8776 > 0$, and strict Hopf crossing
   $$\left.\frac{\partial \operatorname{Re}\lambda}{\partial c}\right|_{\mathcal{H}} = \frac{d h + (1 + i) g}{2\bigl(S + (\operatorname{tr} A)^2\bigr)} \approx 0.1461238 > 0.$$
3. **Exact Zeeman Class 26 enclosure on $X$:** Across all of $X$, `run.py` encloses all six axial invasion rates $\lambda_{ij} = r_j - a_{ji}(r_i / a_{ii})$ strictly away from zero and certifies that exactly two coordinate faces carry positive 2-species equilibria: face $k=0$ with $(\det_2 > 0, \text{inv}_0 > 0)$ and face $k=1$ with $(\det_2 < 0, \text{inv}_1 < 0)$, while face $k=2$ has $\lambda_{01}\lambda_{10} < 0$ (no positive face equilibrium). Thus every matrix $A(\xi, c_{\mathcal{H}}(\xi))$ for $\xi \in X$ lies strictly in the open interior of Zeeman Class 26.
4. **3D Lyapunov focal recursion:** In shifted coordinates $u = x - \mathbf{1}$ diagonalized by $P = [q, \bar q, v_{\mathrm{st}}]$ (explicitly verified in `run.py` against the eigenvector equations and real-valuedness of resonant terms), we solve the homological equation degree-by-degree for $V(z, \bar z, y) = z\bar z + \sum_{n=3}^{16} V_n(z, \bar z, y)$ with $V_{n/2,n/2,0} = 0$ so that $\dot V = \sum_{m=1}^7 L_m (z\bar z)^{m+1} + O(\|(z, \bar z, y)\|^{17})$. Restricting to a $C^r$ (for any finite $r \ge 17$) 2-dimensional local center manifold $y = W(z, \bar z) = O(|z|^2)$ yields $\frac{d}{dt} V(z, \bar z, W(z,\bar z)) = \sum_{m=1}^7 L_m |z|^{2m+2} + O(|z|^{17})$, so $L_1, \dots, L_7$ coincide (up to positive rescaling) with the classical planar Poincaré–Lyapunov focal values of the center-manifold flow.
5. **Krawczyk contraction and full-rank unfolding:** Using Forward Automatic Differentiation in outward-rounded interval arithmetic, `run.py` encloses the $6 \times 6$ Jacobian $[DF(X)]$ of $F = (L_1, \dots, L_6)$ over all of $X$, constructs an exact rational preconditioner $R \in \mathbb{Q}^{6\times 6}$, and verifies in exact integer arithmetic:
   $$q := \|I - R[DF(X)]\|_\infty \le 8.3 \times 10^{-10} < 1, \qquad \|R F(\xi_0)\|_\infty \le 5.0 \times 10^{-56}, \qquad \|R F(\xi_0)\|_\infty + q\Delta < \Delta.$$
   By the Banach contraction mapping theorem applied to $G(\xi) = \xi - R F(\xi)$ on $X$, there is a unique $\xi_* \in \operatorname{int}(X)$ with $F(\xi_*) = 0$; moreover, $\|I - R\,DF(\xi)\|_\infty < 1$ implies $DF(\xi_*)$ is strictly invertible. Writing $\tilde c = c - c_{\mathcal{H}}(\xi)$ so $\alpha(0, \xi) \equiv 0$, the $7 \times 7$ Jacobian of $(\alpha, L_1, \dots, L_6)$ with respect to $(\tilde c, \xi)$ at $(0, \xi_*)$ is block-lower-triangular with determinant $(\partial_c \alpha)\, \det DF(\xi_*) \ne 0$.
6. **Nonvanishing 7th focal value and Bautin conclusion:** Across all of $X$, `run.py` certifies
   $$L_7(X) \subset [1.2592812456 \times 10^{-3},\; 1.2592812510 \times 10^{-3}] > 0.$$
   Hence $A_* = A(\xi_*, c_{\mathcal{H}}(\xi_*))$ is a weak focus of exact order 7 with a full-rank 7-parameter unfolding in $(\tilde c, \xi)$. By the Bautin / center-manifold bifurcation theorem, perturbing $(\tilde c, \xi)$ sequentially to assign alternating signs $L_7 > 0, L_6 < 0, L_5 > 0, L_4 < 0, L_3 > 0, L_2 < 0, L_1 > 0, \alpha < 0$ with $0 < |\alpha| \ll |L_1| \ll \dots \ll |L_6| \ll L_7$ produces 7 nested hyperbolic limit cycles in $\mathbb{R}_{>0}^3$. By persistence of hyperbolic periodic orbits, openness of positivity and Zeeman Class 26, and density of $\mathbb{Q}^{3\times 3}$, rational Class 26 matrices exist with at least 7 distinct hyperbolic limit cycles.

## Independent Cross-Checks

Offline during development, the witness at $\xi_0$ was independently verified by:
- A completely separate 110-digit real 2-dimensional center-manifold graph reduction $w = W(u, v)$ and planar polar Lyapunov solver, confirming $\eta_1 = \dots = \eta_6 = 0$ to $10^{-41}$, $\eta_7 \approx +40227.9647 > 0$ matching the exact theoretical scaling $\eta_7 / L_7 = \frac{1}{2}(|q_{\mathrm{raw},0}|/2)^{14}$ (where $q_{\mathrm{raw},0}$ is the first component of the unnormalized cross-product eigenvector $r_0 \times r_1$) to 15+ digits, and $\det D_\xi(\eta_1, \dots, \eta_6) \approx +7.499 \times 10^8 \ne 0$.
- Direct 55-digit Taylor-series ODE Poincaré return-map integration confirming outward spiraling ($P(r) - r > 0$, consistent with $L_7 > 0$).

## Scope and Limitations

- The critical weak-focus matrix $A_*$ is enclosed to radius $10^{-30}$ in 6 parameters around an explicit 55-decimal rational center; no explicit perturbed rational matrix with all 7 unfolded cycles is written out and no finite-amplitude orbit tubes are integrated. Existence of rational Class 26 matrices with 7 hyperbolic cycles follows from the certified order-7 weak focus, full-rank 7D unfolding, Bautin's theorem, and structural stability.
- Runtime is ~1 second on 1 CPU with Python 3 standard library only, well under the 10-minute / 2 GiB limits.
