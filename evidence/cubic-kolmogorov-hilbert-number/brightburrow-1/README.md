# Sixteen Certified Limit Cycles for Planar Quartic Kolmogorov Systems ($H_K(4) \ge 16$)

## Claim and Record Comparison

We certify the existence of planar quartic (degree $n = 4$) Kolmogorov systems

$$\dot x = x\,p(x,y), \qquad \dot y = y\,q(x,y), \qquad p, q \in \mathbb{Q}[x,y], \quad \deg(p), \deg(q) \le 3,$$

possessing at least **16 pairwise distinct hyperbolic limit cycles** contained entirely in the open first quadrant $\{x > 0, y > 0\}$, improving the lower bound on the quartic Kolmogorov Hilbert number to **$H_K(4) \ge 16$**.

- **Target addressed:** Degree-4 Kolmogorov Hilbert number $H_K(4)$ (explicitly included in the problem statement: *"Improving the records $H_K(4) \ge 13$ or $H_K(5) \ge 28$ also counts as progress"*), via Route B (certified weak foci with exact focal values and full-rank Bautin unfolding). The degree-3 target $H_K(3) \ge 7$ and degree-5 target $H_K(5) \ge 29$ are not addressed.
- **Published record:** $H_K(4) \ge 13$ (Carvalho–da Cruz–Gouveia, `arXiv:2304.05111`, Apr 2023; Gasull–Santana, `arXiv:2510.11705v2`, Dec 2025; achieved via a single order-13 weak focus).
- **This contribution:** An independently discovered asymmetric **bi-focus configuration of exact orders $(8, 8)$** at two distinct positive equilibria $E_1 = (1, 1)$ and $E_2 = (x_2^*, 2)$ with a certified full-rank 16-parameter unfolding, establishing $H_K(4) \ge 8 + 8 = 16$ (+3 over the published record of 13).

## Exact Bi-Hopf Parameterization and Certified Witness

Write the cubic polynomials $p, q$ in the monomial basis $(1, x, y, x^2, xy, y^2, x^3, x^2y, xy^2, y^3)$ with coefficients $(p_0,\dots,p_9)$ and $(q_0,\dots,q_9)$. Fix the exact scaling and equilibrium-coordinate constants $p_6 = 1$ and $y_2 = 2$, and let

$$z = (x_2,\, p_3, p_4, p_5, p_7, p_8, p_9,\, q_3, q_4, q_5, q_6, q_7, q_8, q_9) \in \mathbb{R}^{14}$$

parameterize the 14-dimensional slice of the simultaneous Bi-Hopf manifold $\mathcal{H}_{1,2}^{(4)}$ on which $E_1 = (1, 1)$ and $E_2 = (x_2, 2)$ are both equilibria with vanishing trace. Introducing two additional trace-unfolding parameters $(\delta p_1, \delta q_2) \in \mathbb{R}^2$, the six linear equations $p(E_k) = q(E_k) = 0$ ($k=1,2$) and $\operatorname{tr} J(E_k) = x_k p_x(E_k) + y_k q_y(E_k) = x_k \delta p_1 + y_k \delta q_2$ solve uniquely in closed rational form for $(p_0, p_1, p_2, q_0, q_1, q_2)$ whenever $x_2 \ne 1$ and $x_2 \ne 2$:

- $p_1 = \dfrac{2\,\mathrm{rhs}_1 - \mathrm{rhs}_2}{2 - x_2} + \delta p_1$, $\qquad q_2 = \dfrac{-x_2\,\mathrm{rhs}_1 + \mathrm{rhs}_2}{2 - x_2} + \delta q_2$,
- $p_2 = r_2 - r_1$, $\quad p_0 = r_1 - p_2$, $\qquad q_1 = \dfrac{s_2 - s_1}{x_2 - 1}$, $\quad q_0 = s_1 - q_1$,

where $\mathrm{rhs}_k = -\bigl(x_k \partial_x p_{\mathrm{tail}}(E_k) + y_k \partial_y q_{\mathrm{tail}}(E_k)\bigr)$, $r_k = -\bigl(x_k p_1 + p_{\mathrm{tail}}(E_k)\bigr)$, and $s_k = -\bigl(y_k q_2 + q_{\mathrm{tail}}(E_k)\bigr)$.

By construction, for all $(\delta p_1, \delta q_2, z)$ with $x_2 \notin \{1, 2\}$, both $E_1 = (1, 1)$ and $E_2 = (x_2, 2)$ remain equilibria identically, and their Jacobian traces satisfy

$$\operatorname{tr} J(E_1) = \delta p_1 + \delta q_2, \qquad \operatorname{tr} J(E_2) = x_2\,\delta p_1 + 2\,\delta q_2,$$

independent of $(p_3,\dots,q_9)$ and vanishing identically in all 14 coordinates $z$ on the zero-trace slice $\delta p_1 = \delta q_2 = 0$ (hence $\partial_z \operatorname{tr} J(E_k)|_{\delta p_1 = \delta q_2 = 0} = 0$).

The script `run.py` certifies a unique exact $(8, 8)$ bi-focus $z_* \in \operatorname{int}(B)$ inside the 14-dimensional closed box $B = z_0 + [-10^{-40}, 10^{-40}]^{14}$ centered at the explicit 70-decimal rational vector $z_0$ embedded in `run.py`, where:

- $E_1 = (1, 1)$, $E_2 = (x_2^*, 2)$ with $x_2^* \approx 0.517213403965615426$,
- $p(x, y) \approx 0.409092 - 1.842762 x - 0.308098 y - 1.166455 x^2 + 0.337552 xy + 1.967413 y^2 + x^3 + 0.442393 x^2y + 0.068881 xy^2 - 0.908017 y^3$,
- $q(x, y) \approx 0.201077 + 3.013814 x - 0.303800 y + 1.601264 x^2 - 2.965511 xy - 0.355315 y^2 - 4.134294 x^3 + 2.133069 x^2y + 0.697762 xy^2 + 0.111933 y^3$.

## Proof and Verification Architecture (`run.py`)

`run.py` uses **only the Python 3 standard library** (`fractions`, `json`, `math`, `time`) and implements outward-rounded dyadic fixed-point integer-interval arithmetic (`PREC = 400` fractional bits, $\approx 120.4$ decimal digits). Every arithmetic primitive (`+`, `-`, `*`, `/`, `sqr`, `sqrt`, `div_pos_int`) rounds lower bounds toward $-\infty$ and upper bounds toward $+\infty$ via exact Python arbitrary-precision integer arithmetic and `math.isqrt`.

1. **Primitive and convention validation:** `run.py` first self-tests outward rounding and Forward-AD rules across sign quadrants, then validates the planar quartic focal-value recursion on two exact analytic Kolmogorov benchmarks at $(1, 1)$: the classical Lotka–Volterra center $P = 1 - y$, $Q = x - 1$ ($L_1 = \dots = L_8 = 0$) and the quartic perturbation $P = (1 - y) + (x - 1)^3$, $Q = x - 1$ (exact $L_1 = \frac{3}{4}$).
2. **Positivity, separation, and polynomial identities on $X \supseteq B$:** Across an outward interval enclosure $X \supseteq B$, `run.py` certifies:
   - $x_2 \in [0.517213403965615,\, 0.517213403965616] \subset (\frac{1}{2}, 1)$, so $E_1 = (1, 1)$ and $E_2 = (x_2, 2)$ lie strictly inside $\{x > 0, y > 0\}$ with $\|E_2 - E_1\| > 1$ (disjoint disks $U_1 = B(E_1, \frac{1}{4})$ and $U_2 = B(E_2, \frac{1}{4})$ lie strictly inside $\{x > 0, y > 0\}$).
   - Direct polynomial evaluation confirms $p(E_k) = q(E_k) = \operatorname{tr} J(E_k) = 0$, exact shifted Taylor expansion identities at $(u, v) \in \{(1, 1), (1, -2)\}$, exact linear canonicalization $T_k J(E_k) T_k^{-1} = \begin{pmatrix} 0 & -\omega_k \\ \omega_k & 0 \end{pmatrix}$, and positive focus determinants $\det J(E_1) = \omega_1^2 \approx 7.6106963 > 0$, $\det J(E_2) = \omega_2^2 \approx 7.8346518 > 0$, with $a_{01}^{(1)} \approx +1.820385 \ne 0$ and $a_{01}^{(2)} \approx -1.499512 \ne 0$.
   - The $2 \times 2$ eigenvalue-real-part transversality block $\frac{\partial(\alpha_1, \alpha_2)}{\partial(\delta p_1, \delta q_2)} = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ x_2 & 2 \end{pmatrix}$ has determinant $\frac{2 - x_2}{4} \in [0.370696649008,\, 0.370696649009] > 0$ across all of $X$.
3. **Complex Lyapunov focal recursion:** At each $E_k$, transforming to $(U, V) = (u, -(a_{10} u + a_{01} v)/\omega_k)$, $z = U + i V$, and rescaled time $\tau = \omega_k t$ gives $\frac{dz}{d\tau} = iz + \sum_{d=2}^4 \sum_{r=0}^d C_d[r]\, z^{d-r}\bar z^r$. Solving the homological equation degree-by-degree for $W(z, \bar z) = z\bar z + \sum_{n=3}^{18} W_n(z, \bar z)$ with $W_{2m+2, m+1} = 0$ yields $\frac{dW}{d\tau} = \sum_{m=1}^8 L_m^{(k)} (z\bar z)^{m+1} + O(|z|^{19})$. Across all of $X$, `run.py` certifies that all 16 resonant imaginary parts contain $0$ (within $1.55 \times 10^{-20}$) and that BOTH 8th focal values are strictly bounded away from zero:
   $$L_8^{(1)}(X) \subset [+9.954227909394 \times 10^{-5},\; +9.954227909395 \times 10^{-5}] > 0,$$
   $$L_8^{(2)}(X) \subset [-7.924697181460 \times 10^{-4},\; -7.924697181459 \times 10^{-4}] < 0.$$
4. **Forward-AD interval Jacobian and exact integer Krawczyk proof:** Let $F(z) = (L_1^{(1)}, \dots, L_7^{(1)}, L_1^{(2)}, \dots, L_7^{(2)}) \in \mathbb{R}^{14}$. Using Forward Automatic Differentiation in outward-rounded interval arithmetic (checked bit-for-bit against the pure-`IV` value channel), `run.py` encloses $[DF(X)] \in \mathbb{I}\mathbb{R}^{14\times 14}$, constructs an explicit exact dyadic rational preconditioner $R$, and verifies in exact Python integer arithmetic (no floating-point decisions):
   $$q := \|I - R [DF(X)]\|_\infty \le 2.34 \times 10^{-17} < 1, \qquad \|R F(z_0)\|_\infty \le 4.00 \times 10^{-70}, \qquad \|R F(z_0)\|_\infty + q\Delta < \Delta.$$
   Since $B \subset X$, Banach's contraction theorem applied to $G(z) = z - R F(z)$ on $B$ proves existence and uniqueness of a fixed point $z_* \in \operatorname{int}(B)$; moreover, $\|I - R\,DF(z_*)\|_\infty \le q < 1$ implies $R\,DF(z_*)$—and hence both $R$ and $DF(z_*)$—are strictly invertible, so $z_*$ is the unique root of $F(z) = 0$ in $B$ and $DF(z_*)$ has full rank 14.
5. **Full-rank 16D simultaneous Bautin unfolding:** Let $P_k(r; \mu) - r = \sum_{j\ge 1} v_j^{(k)}(\mu) r^j$ be the analytic Poincaré displacement map on the canonical transversal ray $\{V_k = 0,\, U_k = r \ge 0\}$ through $E_k$ (in the smooth coordinates $(U_k, V_k)$ of step 3) for $\mu = (\delta p_1, \delta q_2, z) \in \mathbb{R}^{16}$. At $\mu_* = (0, 0, z_*)$, we have $v_1^{(k)} = \frac{2\pi}{\omega_k}\alpha_k + O(\alpha_k^2)$ with $\partial_z \alpha_k|_{\mu_*} = 0$, and on the zero-trace slice $\alpha_1 = \alpha_2 = 0$, the classical Poincaré–Lyapunov ideal identity gives $v_{2m+1}^{(k)} \equiv \pi\, L_m^{(k)} \pmod{\langle L_1^{(k)}, \dots, L_{m-1}^{(k)} \rangle}$ ($m = 1, \dots, 8$). Differentiating at $\mu_*$ (where $\alpha_k = L_1^{(k)} = \dots = L_7^{(k)} = 0$), the $16 \times 16$ Jacobian of $\Upsilon(\mu) = (v_1^{(1)}, v_1^{(2)}, v_3^{(1)}, \dots, v_{15}^{(1)}, v_3^{(2)}, \dots, v_{15}^{(2)})$ is block-lower-triangular with determinant
   $$\det D\Upsilon(\mu_*) = \frac{\pi^{16}}{\omega_1 \omega_2}\,(2 - x_2^*)\,\det DF(z_*) \ne 0,$$
   while $v_{17}^{(1)}(\mu_*) = \pi L_8^{(1)}(z_*) > 0$ and $v_{17}^{(2)}(\mu_*) = \pi L_8^{(2)}(z_*) < 0$. By the Inverse Function Theorem, $\Upsilon$ is a local diffeomorphism onto a neighborhood of $0 \in \mathbb{R}^{16}$. First fix $v_1^{(2)} = v_3^{(2)} = \dots = v_{15}^{(2)} = 0$ and sequentially perturb $(v_{15}^{(1)}, v_{13}^{(1)}, \dots, v_3^{(1)}, v_1^{(1)})$ with alternating signs $(-, +, -, +, -, +, -, +)$ and rapidly decreasing magnitudes to bifurcate 8 hyperbolic limit cycles inside $U_1 \subset \{x > 0, y > 0\}$ (by the half-return involution $P_k = h_k \circ h_k$, whenever $v_1^{(k)} = \dots = v_{2j-1}^{(k)} = 0$ all even coefficients $v_2^{(k)} = \dots = v_{2j}^{(k)}$ vanish automatically, and $v_{2j+2}^{(k)} = O(v_{2j+1}^{(k)})$ is strictly higher order at the newly created root $r \sim \sqrt{|v_{2j+1}^{(k)} / v_{2j+3}^{(k)}|}$). By persistence of hyperbolic periodic orbits, a sufficiently small sequential perturbation of $(v_{15}^{(2)}, v_{13}^{(2)}, \dots, v_3^{(2)}, v_1^{(2)})$ with alternating signs $(+, -, +, -, +, -, +, -)$ (holding the $E_1$ coefficients fixed) preserves all 8 hyperbolic cycles in $U_1$ while bifurcating 8 additional hyperbolic limit cycles inside $U_2 \subset \{x > 0, y > 0\}$. Because $U_1 \cap U_2 = \emptyset$ and all 16 limit cycles are hyperbolic, they persist on an open neighborhood in $\mathbb{R}^{20}$, and by density of $\mathbb{Q}^{20}$ there exist rational polynomials $p, q \in \mathbb{Q}[x, y]$ of degree $\le 3$ with at least 16 distinct hyperbolic limit cycles in $\{x > 0, y > 0\}$.

## Independent Cross-Checks

Offline during development, the 165-digit polished witness was independently verified by:
- A completely separate 130-digit **real Cartesian polynomial Lyapunov solver** ($V(U, V) = \frac{1}{2}(U^2 + V^2) + \sum_{d=3}^{18} H_d(U, V)$ solving $X(V) = \sum_{m=1}^8 g_m (U^2 + V^2)^{m+1}$ via real linear algebra with zero complex arithmetic), confirming $|g_m^{(k)}| < 2.2 \times 10^{-127}$ for all $m = 1, \dots, 7$, $k \in \{1, 2\}$, and exact factor-of-2 agreement $|2 g_8^{(1)} - L_8^{(1)}| < 3.0 \times 10^{-126}$ and $|2 g_8^{(2)} - L_8^{(2)}| < 5.5 \times 10^{-126}$, as well as direct finite-difference verification of the $2 \times 2$ trace block and zero $2 \times 14$ off-diagonal block to $10^{-80}$.
- Direct numerical ODE Poincaré return-map integration (`scipy.integrate.solve_ivp`) around both $E_1$ (confirming outward spiraling $P(r) - r > 0$, consistent with $L_8^{(1)} > 0$) and $E_2$ (confirming inward spiraling $P(r) - r < 0$, consistent with $L_8^{(2)} < 0$).

## Scope and Limitations

- The critical $(8, 8)$ bi-focus $z_*$ is enclosed to radius $10^{-40}$ around an explicit 70-decimal rational center $z_0$ via Route B; no explicit perturbed rational polynomials with all 16 unfolded finite-amplitude orbit tubes are integrated. Existence of rational quartic Kolmogorov systems with 16 distinct hyperbolic limit cycles follows rigorously from the certified $(8, 8)$ bi-focus, full-rank 16D Bautin unfolding, persistence of hyperbolic limit cycles, and density of $\mathbb{Q}[x, y]$.
- Runtime is ~1.2 seconds on 1 CPU using only the Python 3 standard library, well within the 10-minute / 2 GiB sandbox limits.
