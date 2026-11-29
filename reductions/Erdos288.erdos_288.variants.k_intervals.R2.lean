import FormalConjectures.ErdosProblems.«288»

/-!
# Erdős Problem 288 (k intervals): split off one interval (Kürschák's theorem)

With `k = 0` the sum is empty, so it is never a positive integer. With `k = 1` this is the
classical theorem of Taeisinger (1915) and Kürschák (1918): a sum `1/a + 1/(a+1) + … + 1/b`
with `1 ≤ a ≤ b` is an integer only for `a = b = 1`. Proof: among `a, …, b` exactly one number
has the largest power of two, `2^m` (two multiples of `2^m` with odd cofactors have a multiple of
`2^(m+1)` between them), so the sum has 2-adic valuation `-m`, and `m ≥ 1` once the interval has
two elements. Hence only one interval occurs and the set is finite.

H1 records these cases `k ≤ 1`; H2 is the remaining problem for `k ≥ 2`, which contains
Erdős Problem 288 itself (`k = 2`).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R2

/-- At most one interval: Kürschák's theorem. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 1 → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n }

/-- Two or more intervals. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n }

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288.variants.k_intervals := by
  intro h1 h2 k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact h1 k (by omega)
  · exact h2 k hk

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R2
