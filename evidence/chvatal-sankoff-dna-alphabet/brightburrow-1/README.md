# Certified Upper Bound on the 4-Letter DNA Chvátal–Sankoff Constant ($\gamma_4$)

## 1. Main Result

Let $X_n, Y_n$ be independent uniformly random strings of length $n$ over the 4-letter DNA alphabet $\Sigma = \{A, C, G, T\}$, and let $L_n = \mathrm{LCS}(X_n, Y_n)$ denote the length of their longest common subsequence. By Fekete's superadditivity lemma (Chvátal–Sankoff 1975), the limit
$$\gamma_4 = \lim_{n \to \infty} \frac{\mathbb{E}[L_n]}{n} = \sup_{n \ge 1} \frac{\mathbb{E}[L_n]}{n}$$
exists.

This submission certifies the rigorous rational enclosure
$$\frac{1}{4} \le \gamma_4 \le \frac{33}{49} \approx 0.6734693878,$$
where the upper endpoint $\gamma_4 \le 33/49$ is machine-certified by `run.py` and the trivial lower endpoint $\gamma_4 \ge 1/4$ is proved analytically below (in prose, not computed by `run.py`). The upper bound strictly improves the best previously published/catalogued upper bound $\gamma_4 \le 0.678861544257$ (Kirschenman 2026, $282{,}744{,}268$ states) by **$-0.005392$**, using **$74\times$ fewer states** ($N = 3{,}800{,}000$ canonical states; $E = 29{,}471{,}314$ edges on `x86_64` Linux). The entire upper-bound certificate is constructed and independently verified from scratch in pure Python + `numpy` inside the single-CPU, $2\text{ GiB}$ sandbox with **zero floating-point trust** in the certification pass.

| Source | Method | Canonical States | Certified Upper Bound |
|---|---|---:|---:|
| Chvátal–Sankoff (1975) | Elementary counting | — | $0.77291$ |
| Dančík (1994) | Collatz–Wielandt automaton | — | $0.708236$ |
| Jack (2026, unrefereed) | Lueker macro-step $M_5$ | $290{,}442$ | $0.683622$ |
| Jack (2026, unrefereed) | Lueker macro-step $M_6$ | $8{,}502{,}177$ | $0.679701$ |
| Kirschenman (2026, unrefereed) | Mask-closed `UP > LEFT > DIAG` $S^{**}_{7,6}$ | $282{,}744{,}268$ | $0.678861544257$ |
| **This work** | **3-letter pattern-tilted `UD` + monotone coarsening** | **$3{,}800{,}000$** | **$33/49 \approx 0.673469$** |

### Trivial Lower Bound ($\gamma_4 \ge 1/4$)

Matching all occurrences of the single letter $A$ common to $X_n$ and $Y_n$ yields a common subsequence of length $\min(N_A(X_n), N_A(Y_n))$, where $N_A(X_n), N_A(Y_n) \sim \mathrm{Binomial}(n, 1/4)$ are independent. Using $\min(a, b) = \frac{1}{2}(a + b - |a - b|)$ and Cauchy–Schwarz,
$$\mathbb{E}[L_n] \ge \frac{n}{4} - \frac{1}{2}\sqrt{\mathrm{Var}(N_A(X_n) - N_A(Y_n))} = \frac{n}{4} - \frac{1}{2}\sqrt{\frac{3n}{8}},$$
whence $\gamma_4 = \lim_{n \to \infty} \mathbb{E}[L_n] / n \ge 1/4$.

---

## 2. Canonical `UP > DIAG > LEFT` Backtrack Encoding (Lemma 1)

Fix any finite string pair $(X, Y) \in \Sigma^n \times \Sigma^m$ over $\Sigma = \{0, 1, 2, 3\}$ with $\mathrm{LCS}(X, Y) = k$, and let $L(i, j) = \mathrm{LCS}(X[1..i], Y[1..j])$ for $0 \le i \le n$, $0 \le j \le m$.

Starting from $(i, j) = (n, m)$ and terminating at $(0, 0)$, define the unique canonical backtrack path by repeatedly applying the **first** applicable rule while $(i, j) \neq (0, 0)$:
1. **`UP`** (forward move `DOWN`, $X$-step): if $i > 0$ and $L(i, j) = L(i - 1, j)$, move $(i, j) \to (i - 1, j)$ and record $(\text{DOWN}, X[i])$.
2. **`DIAG`** (forward move `DIAG`, match step): else if $i > 0$, $j > 0$, $X[i] = Y[j]$, and $L(i, j) = L(i - 1, j - 1) + 1$, move $(i, j) \to (i - 1, j - 1)$ and record $(\text{DIAG}, X[i])$.
3. **`LEFT`** (forward move `RIGHT`, $Y$-step): else ($j > 0$ and $L(i, j) = L(i, j - 1)$), move $(i, j) \to (i, j - 1)$ and record $(\text{RIGHT}, Y[j])$.

**Existence and Uniqueness.** By the LCS recurrence, whenever $(i, j) \neq (0, 0)$:
- If $j = 0$, $L(i, 0) = 0 = L(i - 1, 0)$, so Rule 1 applies.
- If $i = 0$, $L(0, j) = 0 = L(0, j - 1)$, so Rule 3 applies.
- If $i, j > 0$ and $X[i] = Y[j]$, then $L(i, j) = L(i - 1, j - 1) + 1$, so Rule 1 or Rule 2 applies.
- If $i, j > 0$ and $X[i] \neq Y[j]$, then $L(i, j) = \max(L(i - 1, j), L(i, j - 1))$, so Rule 1 or Rule 3 applies.

Reversing the recorded moves produces a unique forward word $w(X, Y) = (m_1, c_1)\cdots(m_T, c_T)$ that uniquely reconstructs $(X, Y)$ (`DOWN` appends $c$ to $X$, `RIGHT` appends $c$ to $Y$, `DIAG` appends $c$ to both $X$ and $Y$). Along $w(X, Y)$, $L(i, j)$ increments by $1$ on every `DIAG` move and by $0$ on every `DOWN` or `RIGHT` move, so $w(X, Y)$ has **exact length $T = n + m - k$** with **$k = L(n, m)$ `DIAG` moves**, $n - k$ `DOWN` moves, and $m - k$ `RIGHT` moves.

---

## 3. Exact Forward Transition Guards and Prefix–Tail Decomposition (Lemma 2)

Decompose $w(X, Y) = w'(X, Y) \cdot w_{\text{tail}}(X, Y)$, where $w'(X, Y)$ is the prefix ending immediately after the final ($k$-th) `DIAG` move at grid point $(i^*, j^*) \le (n, m)$ (with $w'(X, Y) = \varepsilon$, $(i^*, j^*) = (0, 0)$ if $k = 0$), and $w_{\text{tail}}(X, Y)$ consists solely of $(n - i^*)$ `DOWN` moves and $(m - j^*)$ `RIGHT` moves with zero `DIAG` moves.

At every intermediate coordinate $(i, j)$ along $w'(X, Y)$, let the exact DP increment bitvectors be
$$A_{\text{true}}[r] = L(r, j) - L(r - 1, j) \in \{0, 1\} \quad (1 \le r \le i),$$
$$B_{\text{true}}[r] = L(i, r) - L(i, r - 1) \in \{0, 1\} \quad (1 \le r \le j),$$
with corresponding relative-height vectors $R_{A_{\text{true}}}[r] = L(r, j) - L(i, j) \le 0$ and $R_{B_{\text{true}}}[r] = L(i, r) - L(i, j) \le 0$. For $c \in \Sigma$, let $\Delta_X^{\text{true}}(c) = L(i + 1, j) - L(i, j)$ and $\Delta_Y^{\text{true}}(c) = L(i, j + 1) - L(i, j)$. Denote by $h_X = (X[i-1], X[i])$ and $h_Y = (Y[j-1], Y[j])$ the exact last two characters of $X[1..i]$ and $Y[1..j]$ (using sentinel `4` for positions $\le 0$).

Every forward move $(m, c)$ along $w'(X, Y)$ satisfies the following exact necessary conditions (we write $v_{\text{eff}} := v_f \cup \mathrm{implied\_forb}(B, v)$ and $u_{\text{eff}} := u_f \cup \mathrm{implied\_forb}(A, u)$ before each move, and let every transition absorb the post-step trailing zero-block letters into $v_f, u_f$ after `strip_lead1`):

1. **No `RIGHT` after `DOWN` (`in_down` invariant):** If move $t$ is `DOWN` from $(i - 1, j)$ to $(i, j)$, then $L(i, j) = L(i - 1, j)$. If move $t + 1$ were `RIGHT` to $(i, j + 1)$, Rule 1 (`UP`) would fail at $(i, j + 1)$, requiring $L(i - 1, j + 1) < L(i, j + 1) = L(i, j)$, contradicting monotonicity $L(i - 1, j + 1) \ge L(i - 1, j) = L(i, j)$. Thus `in_down = 1` blocks `RIGHT` until reset to `0` by a `DIAG`.
2. **Persistence of trailing zero-block exclusions between `DIAG` moves:** Suppose $(i, j)$ and any later $(i', j') \ge (i, j)$ lie between the same two consecutive `DIAG` moves, so $L(i', j') = L(i, j)$.
   - If $Y[r] = d$ ($1 \le r \le j$) lies in the trailing zero-increment block of $B_{\text{true}}$ at $(i, j)$ (meaning $L(i, r - 1) = L(i, j)$), then appending $d$ to $X$ at $(i', j')$ gives $L(i' + 1, j') \ge L(i' + 1, r) \ge L(i', r - 1) + 1 \ge L(i, r - 1) + 1 = L(i', j') + 1$, so $\Delta_X^{\text{true}}(d) \ge 1$; hence `DOWN(d)` remains impossible at every step until the next `DIAG`.
   - Symmetrically, if $X[r] = d$ ($1 \le r \le i$) lies in the trailing zero-increment block of $A_{\text{true}}$ at $(i, j)$ ($L(r - 1, j) = L(i, j)$), then $L(i', j' + 1) \ge L(r, j' + 1) \ge L(r - 1, j') + 1 \ge L(r - 1, j) + 1 = L(i', j') + 1$, so $\Delta_Y^{\text{true}}(d) \ge 1$; hence both `RIGHT(d)` and `DIAG(d)` remain impossible until the next `DIAG`.
   Consequently, absorbing `implied_forb` into $v_f$ and $u_f$ after every step (as implemented in `step_batch_raw`) is exact: along the uncoarsened path, $v_f^{\text{true}} = \mathrm{implied\_forb}(B_{\text{true}}, Y)$ and $u_f^{\text{true}} = \mathrm{implied\_forb}(A_{\text{true}}, X)$ identically at every step.
3. **`DOWN(c)` from $(i, j)$ to $(i + 1, j)$:** Rule 1 fired at $(i + 1, j)$, so $\Delta_X^{\text{true}}(c) = 0$ and $c \notin v_{\text{eff}}$. After `DOWN(c)`, `in_down` becomes $1$, $h_X$ shifts in $c$, $v_f \leftarrow v_{\text{eff}} \cup \mathrm{implied\_forb}(B_{\text{new}}, v)$, and $u_f \leftarrow (u_{\text{eff}} \cup \{c\}) \cup \mathrm{implied\_forb}(A_{\text{new}}, u_{\text{new}})$.
4. **`RIGHT(c)` from $(i, j)$ to $(i, j + 1)$:** Rule 3 fired at $(i, j + 1)$, so:
   - `in_down == 0` (by 1 above);
   - Rule 1 (`UP`) did not fire: whenever $i > 0$, $L(i - 1, j + 1) < L(i, j + 1) = L(i, j)$, so the updated penultimate height satisfies $R_{A_{\text{true}},\text{new}}[i - 1] = -1 < 0$ (`r1_neg`, vacuously true when $\ell_x = 0$);
   - Rule 2 (`DIAG`) did not fire: whenever $i > 0$ and $X[i] = c$, since Rule 1 did not fire we would have $L(i, j + 1) = L(i - 1, j) + 1$, contradicting Rule 3; hence $c \neq X[i]$ (`c != H_LAST[hx]`, vacuously true when $i = 0$ since `H_LAST[24] = 4 != c`);
   - Rule 3 fired: $\Delta_Y^{\text{true}}(c) = 0$, hence $c \notin u_{\text{eff}}$. After `RIGHT(c)`, `in_down = 0`, $h_Y$ shifts in $c$, $v_f \leftarrow (v_{\text{eff}} \cup \{c\}) \cup \mathrm{implied\_forb}(B_{\text{new}}, v_{\text{new}})$, and $u_f \leftarrow u_{\text{eff}} \cup \mathrm{implied\_forb}(A_{\text{new}}, u)$.
5. **`DIAG(c)` from $(i, j)$ to $(i + 1, j + 1)$:** Rule 2 fired while Rule 1 did not, so $L(i + 1, j + 1) = L(i, j) + 1 > L(i, j + 1) \ge L(i, j)$, forcing $\Delta_Y^{\text{true}}(c) = 0$ and $c \notin u_{\text{eff}}$. Meanwhile $\Delta_X^{\text{true}}(c) \in \{0, 1\}$ is unconstrained because `DIAG` has higher priority than `LEFT`. After `DIAG(c)`, the new final bit of $A_{\text{true}}$ is $1$, the new final bit of $B_{\text{true}}$ is $1 - \Delta_X^{\text{true}}(c)$, `in_down = 0`, both $h_X, h_Y$ shift in $c$, $u_f \leftarrow \mathrm{implied\_forb}(A_{\text{new}}, u_{\text{new}}) = \emptyset$ (since the final bit of $A_{\text{new}}$ is $1$), and $v_f \leftarrow \mathrm{implied\_forb}(B_{\text{new}}, v_{\text{new}})$ (which equals $\emptyset$ when $\Delta_X^{\text{true}}(c) = 0$, and contains $c$ together with any trailing zero block of $B_n$ when $\Delta_X^{\text{true}}(c) = 1$, all forbidden for subsequent `DOWN` steps by item 2 above).
6. **Non-saturation of $u_f$ along $w'(X, Y)$:** Because every letter placed into $u_f^{\text{true}}$ between consecutive `DIAG` moves forbids `DIAG` of that letter until the next `DIAG` (by item 2 above), no state strictly prior to the final `DIAG` can have $u_f^{\text{true}} = \Sigma$ (`0xF`). Immediately after the final `DIAG`, the newly appended bit of $A$ is $1$, so $u_f^{\text{true}} = \mathrm{implied\_forb}(A_{\text{new}}, u_{\text{new}}) = \emptyset \neq \Sigma$. Therefore discarding any transition with $u_f = \Sigma$ never rejects any prefix $w'(X, Y)$.

---

## 4. Unified Subsequence Dominance & Monotone Covering Lemma (Lemma 3)

An automaton state $s = (u, A, \ell_x, h_X, v, B, \ell_y, h_Y, \text{in\_down}, v_f, u_f)$ stores finite 0-indexed bit-packed suffixes $(u, A)$ of length $\ell_x \le 11$ and $(v, B)$ of length $\ell_y \le 11$ with $\ell_x + \ell_y \le 12$ (matching the 1-indexed exact vectors via $u[t] = X[t+1], A[t] = A_{\text{true}}[t+1]$ at the uncoarsened state), exact 2-letter histories $h_X, h_Y \in \{0, 1, 2, 3, 4\}^2$ (sentinel `4`), phase bit $\text{in\_down} \in \{0, 1\}$, and forbidden subsets $v_f, u_f \subseteq \Sigma$.

Given any pair $(u, A)$ of length $\ell$, define its relative-height vector $R_A[0..\ell]$ by $R_A[\ell] = 0$ and $R_A[t] = R_A[t + 1] - A[t]$ for $t = \ell - 1, \dots, 0$.

**Definition (Subsequence Dominance $\preceq$).** For two suffix pairs $(u', A')$ of length $\ell'$ and $(u, A)$ of length $\ell$ ($\ell' \le \ell$), we write $(u', A') \preceq (u, A)$ if there exists a strictly increasing injection $\phi: \{0, \dots, \ell'\} \hookrightarrow \{0, \dots, \ell\}$ with $\phi(\ell') = \ell$ such that:
1. $u'[t] = u[\phi(t)]$ for all $0 \le t < \ell'$; and
2. $R_{A'}[t] \le R_A[\phi(t)]$ for all $0 \le t \le \ell'$.

A state $s'$ **covers** a state $s$ (written $s' \preceq s$) if $(u', A') \preceq (u, A)$, $(v', B') \preceq (v, B)$, $h'_X = h_X$, $h'_Y = h_Y$, $\text{in\_down}' = \text{in\_down}$, $v'_f \subseteq v_f$, and $u'_f \subseteq u_f$. Note that $\preceq$ is reflexive and **transitive** (composing $\phi_1 \circ \phi_2$).

**Theorem (Monotone Covering Lemma).**
*(a) Preservation under exact transitions:* If $s' \preceq s$ and move $(m, c)$ is valid from $s$ producing $t$, then $(m, c)$ is also valid from $s'$ (with identical pattern indices $p_X, p_Y$), and the resulting state $t'$ satisfies $t' \preceq t$.

*(b) Soundness of all coarsening primitives:* Every primitive below produces $s' \preceq s$:
1. **`strip_lead1`** (when $A[0] = 1$): $\ell' = \ell - 1$, $\phi(t) = t + 1$; then $u'[t] = u[t+1]$ and $R_{A'}[t] = R_A[t+1] = R_A[\phi(t)]$.
2. **`drop_front`** (when $\ell > 0$, deleting index $0$ followed by `strip_lead1`): for the deletion step prior to `strip_lead1`, $\ell' = \ell - 1$, $\phi(t) = t + 1$, giving $u'[t] = u[t+1]$ and $R_{A'}[t] = R_A[t+1] = R_A[\phi(t)]$; subsequent `strip_lead1` preserves $\preceq$ by item 1 and transitivity.
3. **`del_int_0(pos)`** (when $1 \le p < \ell$ and $A[p] = 0$, deleting index $p$ followed by `strip_lead1`): for the deletion step prior to `strip_lead1`, $\ell' = \ell - 1$, $\phi(t) = t$ for $t < p$ and $\phi(t) = t + 1$ for $t \ge p$. For $t \ge p$, $R_{A'}[t] = R_A[t + 1] = R_A[\phi(t)]$. For $t < p$, because $A[p] = 0$ implies $R_A[p + 1] = R_A[p]$,
   $$R_{A'}[t] = R_{A'}[p] - \sum_{r=t}^{p-1} A'[r] = R_A[p + 1] - \sum_{r=t}^{p-1} A[r] = R_A[p] - \sum_{r=t}^{p-1} A[r] = R_A[t] = R_A[\phi(t)].$$
   Hence $(u', A') \preceq (u, A)$ holds with equality on $R$, and subsequent `strip_lead1` preserves $\preceq$ by item 1 and transitivity.
4. **`base0_relax`** (when $\ell_x = \ell_y = 0$, clearing $(v_f, u_f) \mapsto (\emptyset, \emptyset)$): $\emptyset \subseteq v_f$ and $\emptyset \subseteq u_f$ trivially preserve $s' \preceq s$.

**Proof of (a).** Let $(u', A') \preceq (u, A)$ via $\phi$, and apply one 1D LCS DP step with character $c \in \Sigma$ to both, producing $R'_{\text{new}}[0..\ell']$ and $R_{\text{new}}[0..\ell]$. We prove $R'_{\text{new}}[t] \le R_{\text{new}}[\phi(t)]$ for all $0 \le t \le \ell'$ by induction on $t$:
- *Base ($t = 0$):* $R'_{\text{new}}[0] = R_{A'}[0] \le R_A[\phi(0)] \le R_{\text{new}}[\phi(0)]$, since the 1D DP never decreases any coordinate.
- *Step ($t \to t + 1$):* Assume $R'_{\text{new}}[t] \le R_{\text{new}}[\phi(t)]$. If $u'[t] \neq c$, then
  $$R'_{\text{new}}[t + 1] = \max\bigl(R_{A'}[t + 1],\; R'_{\text{new}}[t]\bigr) \le \max\bigl(R_A[\phi(t + 1)],\; R_{\text{new}}[\phi(t)]\bigr) \le R_{\text{new}}[\phi(t + 1)]$$
  because $R_{\text{new}}$ is non-decreasing and $\phi(t) < \phi(t + 1)$. If $u'[t] = c$, then $u[\phi(t)] = c$, so $R_{\text{new}}[\phi(t) + 1] = R_A[\phi(t)] + 1$; since $\phi(t) + 1 \le \phi(t + 1)$,
  $$R'_{\text{new}}[t + 1] = R_{A'}[t] + 1 \le R_A[\phi(t)] + 1 = R_{\text{new}}[\phi(t) + 1] \le R_{\text{new}}[\phi(t + 1)].$$

Immediate consequences of $R'_{\text{new}}[t] \le R_{\text{new}}[\phi(t)]$:
- *DP increment:* $\Delta' = R'_{\text{new}}[\ell'] \le R_{\text{new}}[\ell] = \Delta$, so $\Delta = 0 \implies \Delta' = 0$.
- *Trailing zero-block forbidden letters:* If $u'[t] = c$ and $R_{A'}[t] = 0$, then $0 = R_{A'}[t] \le R_A[\phi(t)] \le 0 \implies R_A[\phi(t)] = 0$ and $u[\phi(t)] = c$; hence $\mathrm{implied\_forb}(A', u') \subseteq \mathrm{implied\_forb}(A, u)$ and $u'_{\text{eff}} \subseteq u_{\text{eff}}$, $v'_{\text{eff}} \subseteq v_{\text{eff}}$.
- *`RIGHT` penultimate-bit guard (`r1_neg`):* If $\ell'_x = 0$, `r1_neg` is vacuously true; if $\ell'_x \ge 1$, then $\phi(\ell'_x - 1) \le \ell_x - 1$, so $R'_{\text{new}}[\ell'_x - 1] \le R_{\text{new}}[\phi(\ell'_x - 1)] \le R_{\text{new}}[\ell_x - 1]$, hence $R_{\text{new}}[\ell_x - 1] < 0 \implies R'_{\text{new}}[\ell'_x - 1] < 0$.
- *Pushing the new character, re-centering, and post-step forbidden absorption:* On `DOWN(c)` or `RIGHT(c)`, $\Delta' = \Delta = 0$ and appending $(c, 0)$ extends $\phi$ by $\phi(\ell' + 1) = \ell + 1$ with $R'_{\text{after}}[\ell' + 1] = R_{\text{after}}[\ell + 1] = 0$. On `DIAG(c)`, $\Delta'_Y = \Delta_Y = 0$ so appending $(c, 1)$ to $u$ shifts all heights by $-1$, preserving inequality; for $v$, appending $(c, 1 - \Delta'_X)$ sets the old right endpoint to $-(1 - \Delta'_X) = \Delta'_X - 1$, which shifts **every** earlier $R'_{B,\text{new}}[t]$ by $(\Delta'_X - 1) - \Delta'_X = -1$ regardless of whether $\Delta'_X = 0$ or $1$, so $R'_{B,\text{after}}[t] = R'_{B,\text{new}}[t] - 1 \le R_{B,\text{new}}[\phi(t)] - 1 = R_{B,\text{after}}[\phi(t)]$ for all $0 \le t \le \ell'_y$. Applying `strip_lead1` to both states preserves $\preceq$, and therefore the post-step trailing zero-block sets satisfy $\mathrm{implied\_forb}(A'_{\text{after}}, u'_{\text{after}}) \subseteq \mathrm{implied\_forb}(A_{\text{after}}, u_{\text{after}})$ and $\mathrm{implied\_forb}(B'_{\text{after}}, v'_{\text{after}}) \subseteq \mathrm{implied\_forb}(B_{\text{after}}, v_{\text{after}})$. Taking unions with the monotone pre-step effective sets yields $v'_{f,\text{new}} \subseteq v_{f,\text{new}}$ and $u'_{f,\text{new}} \subseteq u_{f,\text{new}}$ (hence $u_{f,\text{new}} \neq \Sigma \implies u'_{f,\text{new}} \neq \Sigma$) in all three move types.
- *Exact history & phase:* $h'_X = h_X$, $h'_Y = h_Y$, and $\text{in\_down}' = \text{in\_down}$ are identical before and after the step, so all history guards (`c != H_LAST[hx]`) and emitted 3-letter patterns $(p_X, p_Y)$ match identically. $\square$

**Consequence for Adaptive Coarsening & Howard Policy Iteration:** By transitivity of $\preceq$, **any** finite composition of `strip_lead1`, `drop_front`, `del_int_0`, and `base0_relax` (in particular every witness tag in `run.py`: `0..41`, `100..141`, `200..241`, and `255`), chosen arbitrarily per transition to map every outgoing edge into a finite canonical state set $S$ containing $s_0$, produces a valid over-approximating automaton covering every canonical prefix $w'(X, Y)$. Furthermore, all guards, DP steps, coarsening primitives, and 3-letter pattern classes are strictly $S_4$-equivariant (dependent only on letter equality and bitmasks). Lifting any canonical certificate $V$ on $S$ to the unquotiented state set $\tilde{S} = S_4 \cdot S$ via $\tilde{V}(s) := V(\mathrm{canon}(s))$ gives an exact Collatz–Wielandt certificate on $\tilde{S}$: for every raw state $s \in \tilde{S}$ with canonicalizing permutation $\sigma_s$ ($\sigma_s \cdot s = \bar{s} \in S$), the bijection $(m, c) \mapsto (m, \sigma_s(c))$ maps valid outgoing edges from $s$ one-to-one onto valid outgoing edges from $\bar{s}$ (preserving exact parallel multiplicities and pattern weights regardless of stabilizer size), and applying the witnessed coarsening of $\bar{s}$ conjugated by $\sigma_s^{-1}$ maps into $\tilde{S}$ with identical $\tilde{V}$-values.

---

## 5. Exact 3-Letter Pattern Jensen Criterion for $\sigma = 4$ (Theorem 1)

Classify every ordered 3-letter tuple $(h_1, h_2, c) \in \Sigma^3$ ($64$ tuples) by its canonical equality pattern $r \in \{0, 1, 2, 3, 4\}$:
- $r = 0$: `(a, a, a)` — $4$ triples ($F_0 = 1$, probability $1/16$);
- $r = 1$: `(a, a, b)` — $12$ triples ($F_1 = 3$, probability $3/16$);
- $r = 2$: `(a, b, a)` — $12$ triples ($F_2 = 3$, probability $3/16$);
- $r = 3$: `(a, b, b)` — $12$ triples ($F_3 = 3$, probability $3/16$);
- $r = 4$: `(a, b, c)` — $24$ triples ($F_4 = 6$, probability $6/16$);
- $r = 5$: sentinel pattern whenever fewer than $2$ preceding letters exist ($t \in \{1, 2\}$).

Fix positive rational step weights $c_X(r) = CX_r / D_C$, $c_Y(r) = CY_r / D_C$ ($r \in \{0,\dots,5\}$) and $y = y_n / y_d > 1$. For any strings $X, Y \in \Sigma^n$, define their exact path weights
$$W_X(X) := \prod_{t=1}^{n} c_X\bigl(p(x_{t-2}, x_{t-1}, x_t)\bigr), \qquad W_Y(Y) := \prod_{t=1}^{n} c_Y\bigl(p(y_{t-2}, y_{t-1}, y_t)\bigr).$$
Define the finite canonical transition matrix $M(y)$ on $S$ ($|S| = N$) by assigning each outgoing edge $(s \to \text{dst}(e))$:
- weight $c_X(p_X)$ if `DOWN`,
- weight $c_Y(p_Y)$ if `RIGHT`,
- weight $c_X(p_X)\, c_Y(p_Y)\, y$ if `DIAG`.

**Tail Contraction Condition.** Define
$$\alpha_X := \max\!\left(\frac{CX_0 + 3 CX_1}{D_C},\; \frac{CX_2 + CX_3 + 2 CX_4}{D_C},\; \frac{4 CX_5}{D_C}\right), \qquad \alpha_Y := \max\!\left(\frac{CY_0 + 3 CY_1}{D_C},\; \frac{CY_2 + CY_3 + 2 CY_4}{D_C},\; \frac{4 CY_5}{D_C}\right).$$
With $D_C = 1000$, $CX = (189, 168, 169, 168, 160, 167)$, and $CY = (189, 168, 169, 168, 160, 166)$, we verify directly:
$$\alpha_X = \max(0.693, 0.657, 0.668) = 0.693 < 1, \qquad \alpha_Y = \max(0.693, 0.657, 0.664) = 0.693 < 1.$$
By immediate induction on suffix length $a \ge 0$, for **every** 2-letter starting history $h_X$, summing $\prod_{t=i^*+1}^{n} c_X(p_X(t))$ over all $X'' \in \Sigma^a$ is at most $\alpha_X^a \le 1$; symmetrically for $Y'' \in \Sigma^b$, at most $\alpha_Y^b \le 1$.

**Collatz–Wielandt Certificate & Jensen Bound.** Suppose $V \in \mathbb{Z}_{>0}^N$ satisfies $M(y) V \le V$ entrywise, with $V_{\min} = \min_s V_s \ge 1$. By non-negativity and induction, $M(y)^T V \le V$ for every $T \ge 0$, whence $(M(y)^T \mathbf{1})_{s_0} \le V_{s_0} / V_{\min}$.

For any $n \ge 2$, decomposing every $(X, Y) \in \Sigma^n \times \Sigma^n$ uniquely at its final `DIAG` coordinate $(i^*, j^*) \le (n, n)$ into $w'(X', Y')$ (of length $T = i^* + j^* - k \in \{0, \dots, 2n\}$, accepted as a walk of weight $W_X(X') W_Y(Y') y^{L(X,Y)}$ from $s_0$ by Lemmas 1–3) and tail $(X'', Y'') \in \Sigma^{n - i^*} \times \Sigma^{n - j^*}$ (whose total tail factor is at most $\alpha_X^{n - i^*} \alpha_Y^{n - j^*} \le 1$), we obtain
$$\sum_{(X, Y) \in \Sigma^n \times \Sigma^n} W_X(X)\, W_Y(Y)\, y^{L(X, Y)} \le \sum_{T=0}^{2n} \bigl(M(y)^T \mathbf{1}\bigr)_{s_0} \le (2n + 1)\,\frac{V_{s_0}}{V_{\min}}.$$
Equivalently, for independent uniform $(X_n, Y_n) \sim \mathrm{Unif}(\Sigma^n \times \Sigma^n)$,
$$\mathbb{E}\!\left[4^{2n} W_X(X_n) W_Y(Y_n) y^{L_n}\right] \le (2n + 1)\,\frac{V_{s_0}}{V_{\min}}.$$
Taking logarithms and applying **Jensen's inequality** ($\mathbb{E}[Z] \le \log \mathbb{E}[e^Z]$):
$$\mathbb{E}[L_n] \log y + \mathbb{E}\!\left[\log\bigl(4^{2n} W_X(X_n) W_Y(Y_n)\bigr)\right] \le \log\!\left((2n + 1)\frac{V_{s_0}}{V_{\min}}\right).$$
By **exact linearity of expectation** (no independence between overlapping 3-tuples is needed), for every $t \in \{3, \dots, n\}$ the triple $(x_{t-2}, x_{t-1}, x_t)$ is uniform on $\Sigma^3$ and realizes pattern $r \in \{0, \dots, 4\}$ with exact probability $F_r / 16$ (and symmetrically for $Y_n$), while $t \in \{1, 2\}$ contributes a fixed $O(1)$ constant $K_0 = 2\log(16 c_X(5) c_Y(5))$. Therefore,
$$\mathbb{E}[L_n] \log y + (n - 2)\sum_{r=0}^{4} \frac{F_r}{16}\log\bigl(16\, c_X(r)\, c_Y(r)\bigr) + K_0 \le \log\!\left((2n + 1)\frac{V_{s_0}}{V_{\min}}\right).$$
Dividing by $n \log y > 0$ and letting $n \to \infty$ gives
$$\gamma_4 = \lim_{n \to \infty} \frac{\mathbb{E}[L_n]}{n} \le \frac{-\frac{1}{16}\sum_{r=0}^{4} F_r \log\bigl(16\, c_X(r)\, c_Y(r)\bigr)}{\log y}.$$

**Exact Float-Free Python-`int` Power Check.** Since $y = y_n / y_d > 1$, $c_X(r) = CX_r / D_C$, $c_Y(r) = CY_r / D_C$, and $\sum_{r=0}^{4} F_r = 16$, for any positive integers $p, q$:
$$\frac{-\frac{1}{16}\sum_{r=0}^{4} F_r \log\bigl(16\, c_X(r)\, c_Y(r)\bigr)}{\log y} \le \frac{p}{q} \iff y_n^{16 p} \prod_{r=0}^{4} (4 CX_r)^{q F_r} (4 CY_r)^{q F_r} \ge y_d^{16 p}\, D_C^{32 q}.$$
`run.py` asserts this exact inequality in Python arbitrary-precision integers with zero floating-point operations.

---

## 6. Algorithm and Independent Zero-Float-Trust Verification in `run.py`

1. **Runtime Self-Audits (~3.0 s):**
   - Exhaustively verifies equivalence of the 4-op bit-parallel 1D LCS DP (`dp_step_vec`) against the textbook recurrence (`_dp_ref`) across all $h \in \{0, \dots, 4\}$, all masks/strings, and all $c \in \{0, 1, 2, 3\}$.
   - Verifies exact $S_4$-invariance of `pack_canon_vec` across $200$ random states $\times$ all $24$ permutations in $S_4$, plus bit-exactness of the canonical identity-permutation fast-skip rules (`df_u`, `df_v`, `df_v^2`).
   - Runs $300$ randomized $(10, 10)$ covering trials tracing the exact canonical `UP > DIAG > LEFT` backtrack path through `step_batch_raw` interleaved with random `drop_front`, `del_int_0`, and `base0_relax` coarsenings, confirming 100% path acceptance.
   - Asserts the exact integer tail-contraction inequalities $\alpha_X, \alpha_Y < 1$.
2. **Untrusted Heuristic Search (State Selection & Howard Policy Iteration):**
   - Builds an unbiased `Plain-BFS` seed ($N = 1{,}600{,}100$, including all $104$ canonical base-0 zero-forbidden states for guaranteed closure) and initializes $v$ via an analytical proxy.
   - Runs $3$ geometric refinement rounds ($1.60\text{M} \to 2.80\text{M} \to 3.80\text{M} \to 3.80\text{M}$) using **unified first-order Perron sensitivity with 1-step Bellman lookahead** (ranking existing states by $u_i \max(0, v_{\text{coarsen}(i)} - v_i)$ and frontier candidates by $u_{\text{in}}(c) \max(0, v_{\text{coarsen}(c)} - v_{\text{est}}(c))$) and **zero-copy chunked `uint32` Top-3 Cached Howard Policy Iteration** rebuilt cleanly on every round.
   - Produces a finite canonical state table $S$ ($N = 3{,}800{,}000$), a 1-byte coarsening witness tag `op_tag[e]` per edge, and an approximate Perron vector $v$ quantized to positive `int64` integers $V \ge 1$.
3. **Independent Zero-Float-Trust Witnessed Exact `int64` Certification (`exact_certify_witnessed`, ~12 s):**
   - Independently asserts exact parameter positivity, tail-contraction inequalities ($\alpha_X, \alpha_Y < 1$), and the exact Python-`int` Jensen power inequality for $p/q = 33/49$.
   - Discards the search graph and hash table, rebuilds the canonical hash table of $S$, asserts $s_0 \in S$, asserts exact bijective lookup `ht_lookup(states) == arange(N)` (verifying all $N$ states are distinct and properly indexed), and asserts that the chunk bounds strictly partition $\{0, \dots, N-1\}$ with `len(v_float) == N`.
   - Clears denominators of $M(y)$ with $D = D_C^2 \cdot y_d = 5{,}000{,}000{,}000$ to form exact `int64` edge weights $W_{\text{int}}[0..47]$. Asserts in Python arbitrary-precision `int` that $12 \cdot \max W_{\text{int}} \cdot \max V < 2^{62}$ and $D \cdot \max V < 2^{62}$ (proving signed 64-bit overflow is impossible).
   - Re-executes `step_batch_raw` from scratch for every state $s \in S$; for every emitted edge $e$, verifies all monotone preconditions of its witness tag `op_tag[e]` (prefix `coarsen_one` steps $\in \{0, 1, 2\}$, length bounds, interior `0`-bit check `A[pos] == 0` / `B[pos] == 0`, or deterministic `coarsen_one` + `base0_relax` chain), applies that single proved coarsening operation, looks up the exact canonical destination in $S$ (asserting every edge lands in $S$), and checks
     $$\sum_{e \in E(i)} W_{\text{int}}[e]\, V[\mathrm{dst}(e)] \le D\, V[i]$$
     for every $i \in \{0, \dots, N - 1\}$ in exact `int64` arithmetic, asserting **`viol == 0`**, and outputs `{"interval": ["1/4", "33/49"]}` on `stdout`.

---

## 7. Exact Certificate Parameters & Reproducibility

- **Claimed interval:** `["1/4", "33/49"]` ($\approx [0.250000,\; 0.6734693878]$), where the upper bound $\gamma_4 \le 33/49$ is machine-certified by `run.py` and the lower bound $\gamma_4 \ge 1/4$ is the analytical prose bound from Section 1.
- **Exact rational weights:** $D_C = 1000$, $CX = (189, 168, 169, 168, 160, 167)$, $CY = (189, 168, 169, 168, 160, 166)$, $y = 16761 / 5000 = 3.3522$, $D = 5{,}000{,}000{,}000$.
- **Verified certificate size & slack (`x86_64` Linux, `numpy 1.26.4` and `2.2.6`):** $N = 3{,}800{,}000$ canonical states, $E = 29{,}471{,}314$ edges, $V_{\max} = 57{,}646{,}075$, **`0 / 3,800,000` violations**, $\max_i (A V)_i / (D V)_i = 0.999973447 < 1$ ($\approx 27\text{ ppm}$ strict margin).
  - *Architecture note:* Because the untrusted heuristic prune/regrow ranking uses floating-point arithmetic, tie-breaking can vary slightly across CPU architectures (for example, an Apple Silicon ARM64 run produces $E = 29{,}501{,}216$ edges and $\max_i (A V)_i / (D V)_i = 0.999943059$, $\approx 57\text{ ppm}$ margin). In all cases, `exact_certify_witnessed` independently verifies `viol == 0` in exact `int64` arithmetic for the exact state set produced, certifying the same upper bound $\gamma_4 \le 33/49$.
- **Single-CPU runtime & memory (comfortably within the $2\text{ GiB}$ container limit):**
  - `x86_64` Linux sandbox (Python 3.12, single core): **`365–397 s`** wall time (`numpy 2.2.6` / `1.26.4`), **`0.93–0.94 GiB`** peak RSS; **`419 s`** in the GitHub Actions Docker sandbox.
  - Apple Silicon ARM64 reference run (Python 3.12 + `numpy==2.2.6`, single core): **`313 s`** wall time, **`1.01 GiB`** peak memory footprint (`1.26 GiB` max RSS).
