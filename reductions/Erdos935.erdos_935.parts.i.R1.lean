import FormalConjectures.ErdosProblems.«935»

-- Reduction Erdos935.erdos_935.parts.i.R1 of Erdős Problem 935 (Part i)
-- Credit: @Oceanswave

/-!
# Primorial Factor-Splitting Reduction of Erdős Problem 935 (Part i)

Reduces Erdős Problem 935(i) (`Q_2(n(n+1)⋯(n+ℓ)) < n^(2+ε)` eventually for every `ε > 0, ℓ ≥ 1`)
into two exact, lossless components:
1. `H1`: **Primorial Powerful-Part Splitting** — every prime `p > ℓ` divides at most one integer in
   `[n, n+ℓ]`, while primes `p ≤ ℓ` contribute at most a constant factor `(∏_{p ≤ ℓ} p)^(ℓ+1)`
   beyond `∏_{m=n}^{n+ℓ} Q_2(m)`; thus the product-of-powerful-parts bound `∏_{m=n}^{n+ℓ} Q_2(m) < n^(2+ε)`
   implies `Q_2(∏_{m=n}^{n+ℓ} m) < n^(2+ε)`.
2. `H2`: **Individual-Factor Powerful-Part Conjecture (Erdős 367 / 935(i) Core)** — for every
   `ε > 0` and `ℓ ≥ 1`, eventually `∏_{m=n}^{n+ℓ} Q_2(m) < n^(2+ε)`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R1

open Filter
open scoped Classical

/-- Primorial powerful-part splitting: an eventual `n^(2+ε)` upper bound on the product of
individual powerful parts `∏_{m=n}^{n+ℓ} B 2 m` implies the same asymptotic bound on the powerful
part of the product `B 2 (∏_{m=n}^{n+ℓ} m)`. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)) →
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- Individual-factor powerful-part core: for every `ε > 0` and `ℓ ≥ 1`, for all sufficiently large
`n`, the product of the individual 2-full parts `∏_{m=n}^{n+ℓ} B 2 m` is strictly less than
`n ^ (2 + ε)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos935_erdos_935_parts_i_R1
