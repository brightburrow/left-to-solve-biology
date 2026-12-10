import Mathlib

/-!
Formal statement of the biology problem `oncolytic-virotherapy-abernathy-conjecture`:
Global dynamics conjecture for the Abernathy-Abernathy-Stevens oncolytic virotherapy model.
https://lefttosolve.com/biology/p/oncolytic-virotherapy-abernathy-conjecture

Source: Z. Abernathy, K. Abernathy, and J. Stevens,
"A mathematical model for tumor growth and treatment using virotherapy",
AIMS Mathematics 5(5) (2020), 4136-4150, doi:10.3934/math.2020265.

Nondimensional 4D ODE on R^4_{>= 0} for state x = (U, I, E, V):
  U' = U * (1 - I - U) - U * V - U * E
  I' = U * V - gamma * I * E - delta_I * I
  E' = c * I - delta_E * E
  V' = N + alpha * delta_I * I - delta_V * V

with the Kim et al. / Abernathy-Abernathy-Stevens (2020) parameter values written as
exact rationals:
  gamma = 1, delta_I = 3.22581, c = 13579.6, delta_E = 1.12903,
  alpha = 30.1451, delta_V = 7.41935, and free viral infusion rate N in (0, delta_V).

Per the problem's verification contract (`verify_note`), `statement` formalizes the full
Lean target — Part (a) of the AAS (2020) conjecture: letting N_0 in (0, delta_V) be the
smallest positive root of the Routh-Hurwitz Hopf boundary a_3*a_2*a_1 = a_1^2 + a_3^2*a_0
for the characteristic polynomial lambda^4 + a_3*lambda^3 + a_2*lambda^2 + a_1*lambda + a_0
of the Jacobian at the unique positive equilibrium P*(N), for every N in (N_0, delta_V),
every global nonnegative solution with U(0) > 0 converges to P*(N) as t -> +infty.

Written by @brightburrow.
-/

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

/-- State vector `(U, I, E, V)` represented as `Fin 4 → ℝ`. -/
abbrev State := Fin 4 → ℝ

/-- Uninfected tumor cells `U`. -/
def U (x : State) : ℝ := x 0

/-- Infected tumor cells `I`. -/
def I (x : State) : ℝ := x 1

/-- Immune effector cells `E`. -/
def E (x : State) : ℝ := x 2

/-- Oncolytic virus population `V`. -/
def V (x : State) : ℝ := x 3

/-- Parameter `γ = 1`. -/
def γ : ℝ := 1

/-- Parameter `δ_I = 3.22581`. -/
noncomputable def δ_I : ℝ := 322581 / 100000

/-- Parameter `c = 13579.6`. -/
noncomputable def c : ℝ := 135796 / 10

/-- Parameter `δ_E = 1.12903`. -/
noncomputable def δ_E : ℝ := 112903 / 100000

/-- Parameter `α = 30.1451`. -/
noncomputable def α : ℝ := 301451 / 10000

/-- Parameter `δ_V = 7.41935`. -/
noncomputable def δ_V : ℝ := 741935 / 100000

/-- The nondimensional Abernathy-Abernathy-Stevens (2020) vector field at infusion rate `N`. -/
noncomputable def rhs (N : ℝ) (x : State) : State
  | 0 => U x * (1 - I x - U x) - U x * V x - U x * E x
  | 1 => U x * V x - γ * I x * E x - δ_I * I x
  | 2 => c * I x - δ_E * E x
  | 3 => N + α * δ_I * I x - δ_V * V x

/-- Membership in the nonnegative orthant `ℝ⁴_{≥ 0}`. -/
def InNonnegOrthant (x : State) : Prop :=
  ∀ k : Fin 4, 0 ≤ x k

/-- Membership in the strictly positive orthant `ℝ⁴_{> 0}`. -/
def InPosOrthant (x : State) : Prop :=
  ∀ k : Fin 4, 0 < x k

/-- A strictly positive equilibrium `P*` of the ODE at infusion rate `N`. -/
def IsPosEquilibrium (N : ℝ) (P : State) : Prop :=
  InPosOrthant P ∧ rhs N P = 0

/-- A forward-global nonnegative solution of `x'(t) = rhs N (x(t))` for `t ≥ 0`. -/
def IsSolution (N : ℝ) (x : ℝ → State) : Prop :=
  (∀ t : ℝ, 0 ≤ t → InNonnegOrthant (x t)) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (rhs N (x t)) (Set.Ici 0) t)

/-- The exact Jacobian matrix `D(rhs N)(P)` (independent of `N`). -/
noncomputable def jacobian (P : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - I P - 2 * U P - V P - E P, -U P,               -U P,       -U P;
     V P,                           -γ * E P - δ_I,     -γ * I P,    U P;
     0,                              c,                 -δ_E,        0;
     0,                              α * δ_I,            0,         -δ_V]

/-- Routh-Hurwitz Hopf expression `a_3 * a_2 * a_1 - (a_1^2 + a_3^2 * a_0)` for the monic
characteristic polynomial `det(λ I - J(P)) = λ^4 + a_3 λ^3 + a_2 λ^2 + a_1 λ + a_0`. -/
noncomputable def routhHurwitz (P : State) : ℝ :=
  let p := (jacobian P).charpoly
  let a₀ := p.coeff 0
  let a₁ := p.coeff 1
  let a₂ := p.coeff 2
  let a₃ := p.coeff 3
  a₃ * a₂ * a₁ - (a₁ ^ 2 + a₃ ^ 2 * a₀)

/-- `N₀ ∈ (0, δ_V)` is the smallest positive root of `a_3 a_2 a_1 = a_1^2 + a_3^2 a_0`
evaluated at the positive equilibrium `P*(N₀)`. -/
def IsHopfThreshold (N₀ : ℝ) : Prop :=
  0 < N₀ ∧ N₀ < δ_V ∧
  (∃ P : State, IsPosEquilibrium N₀ P ∧ routhHurwitz P = 0) ∧
  (∀ N' : ℝ, 0 < N' → N' < N₀ → ∀ P : State, IsPosEquilibrium N' P → routhHurwitz P ≠ 0)

/-- Full Lean target (Part (a) of the Abernathy-Abernathy-Stevens 2020 conjecture):
there exists a smallest positive Hopf threshold `N₀ ∈ (0, δ_V)`, and for every `N ∈ (N₀, δ_V)`,
there is a positive equilibrium `P*` (unique for `N < δ_V`) to which every nonnegative solution
with `U(0) > 0` converges as `t → +∞`. -/
theorem statement :
    ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
      ∀ N : ℝ, N₀ < N → N < δ_V →
        ∃ P : State, IsPosEquilibrium N P ∧
          ∀ x : ℝ → State,
            IsSolution N x →
            0 < U (x 0) →
            Filter.Tendsto x Filter.atTop (nhds P) := by
  sorry

end Bio.oncolytic_virotherapy_abernathy_conjecture
