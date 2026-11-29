import Mathlib

/-!
# Orders of products of two class transpositions

Source: https://mathoverflow.net/questions/129865
Credit: @petepp2

For `0 ≤ r < m` let `r(m) = r + mℤ`. For disjoint residue classes `r₁(m₁)` and `r₂(m₂)`, the class
transposition `τ_{r₁(m₁),r₂(m₂)}` is the permutation of `ℤ` interchanging `r₁ + k m₁` and
`r₂ + k m₂` for every `k ∈ ℤ` and fixing everything else. The question asks which integers occur as
orders of products of two class transpositions; whether only finitely many integers occur is
Problem 18.48 of the Kourovka Notebook (still open according to the source).

We state that only finitely many positive integers occur as finite orders of such products. The
class transposition is given by an explicit formula (`Int.emod` / `Int.ediv`, so `n % m ∈ [0, m)`
and `n = n % m + m * (n / m)` for `m > 0`), and the order of `σ = τ₁ ∘ τ₂` is the least `k > 0`
with `σ^[k] = id`.
-/

namespace OMA.S_mo_129865

/-- The residue classes `r₁(m₁)` and `r₂(m₂)` are proper (`0 ≤ rᵢ < mᵢ`) and disjoint. -/
def Admissible (r₁ m₁ r₂ m₂ : ℤ) : Prop :=
  0 ≤ r₁ ∧ r₁ < m₁ ∧ 0 ≤ r₂ ∧ r₂ < m₂ ∧ ∀ n : ℤ, ¬ (n % m₁ = r₁ ∧ n % m₂ = r₂)

/-- The class transposition `τ_{r₁(m₁),r₂(m₂)}`: it sends `r₁ + k m₁ ↦ r₂ + k m₂`,
`r₂ + k m₂ ↦ r₁ + k m₁` and fixes all other integers. -/
def classTransposition (r₁ m₁ r₂ m₂ : ℤ) (n : ℤ) : ℤ :=
  if n % m₁ = r₁ then r₂ + m₂ * (n / m₁)
  else if n % m₂ = r₂ then r₁ + m₁ * (n / m₂)
  else n

/-- MathOverflow 129865 / Kourovka 18.48: only finitely many positive integers occur as (finite)
orders of products of two class transpositions. -/
theorem main : {k : ℕ | 0 < k ∧ ∃ r₁ m₁ r₂ m₂ r₃ m₃ r₄ m₄ : ℤ,
    Admissible r₁ m₁ r₂ m₂ ∧ Admissible r₃ m₃ r₄ m₄ ∧
    (classTransposition r₁ m₁ r₂ m₂ ∘ classTransposition r₃ m₃ r₄ m₄)^[k] = id ∧
    ∀ j, 0 < j → j < k →
      (classTransposition r₁ m₁ r₂ m₂ ∘ classTransposition r₃ m₃ r₄ m₄)^[j] ≠ id}.Finite := by
  sorry

end OMA.S_mo_129865
