import FormalConjectures.ErdosProblems.«935»

-- Reduction Erdos935.erdos_935.parts.iii.R1 of Erdős Problem 935 (Part iii)
-- Credit: @Oceanswave

/-!
# Primorial Base-Case (`ℓ = 2`) Reduction of Erdős Problem 935 (Part iii)

Reduces Erdős Problem 935(iii) (`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` for all `ℓ ≥ 2`) to the single
base case `ℓ = 2`:
1. `H1`: **Primorial Reduction from Arbitrary `ℓ ≥ 2` to `ℓ = 2`** — any prime `p` dividing both
   `A = n(n+1)(n+2)` and `B = (n+3)⋯(n+ℓ)` satisfies `p ≤ ℓ`, yielding the exact divisibility
   `Q_2(A * B) ∣ (∏_{p ≤ ℓ} p) * Q_2(A) * B` and hence `Q_2(A * B) / n^(ℓ+1) → 0` from `ℓ = 2`.
2. `H2`: **Consecutive-Triple Core (`ℓ = 2`)** — `Q_2(n(n+1)(n+2)) / n^3 → 0` as `n → ∞`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1

open Filter
open scoped Classical

/-- Primorial reduction to `ℓ = 2`: `Q_2(n(n+1)(n+2)) / n^3 → 0` implies
`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` for every `ℓ ≥ 2`. -/
def H1 : Prop :=
  Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
    atTop (nhds 0) →
  ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
    atTop (nhds 0)

/-- Consecutive-triple powerful-part core (`ℓ = 2`): `Q_2(n(n+1)(n+2)) / n^3 → 0` as `n → ∞`. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
    atTop (nhds 0)

theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.iii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos935_erdos_935_parts_iii_R1
