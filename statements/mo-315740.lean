import Mathlib

/-!
# Maximal number of `S_n`-conjugates of a vector lying in a hyperplane

Source: https://mathoverflow.net/questions/315740

Question (MathOverflow 315740). Let `v = (a_1, …, a_n) ∈ ℝⁿ` where the `a_i` are distinct and
positive. For `σ ∈ S_n`, let `σ(v) = (a_{σ(1)}, …, a_{σ(n)})`. For any hyperplane `H` through the
origin, let `m_H` be the number of `σ ∈ S_n` such that `σ(v) ∈ H`. What is `max_H m_H`?
The asker suspects that the answer is `(n-1)!`, and notes that `(n-1)!` is attained (the
permutations fixing `n` all land in one hyperplane).

`main` states the suspected answer: since `(n-1)!` is attained, `max_H m_H = (n-1)!` is the claim
that `m_H ≤ (n-1)!` for every such `v` and every hyperplane `H` through the origin.

Translation choices:
* `v : Fin n → ℝ` is injective (distinct entries) with all entries positive.
* A hyperplane through the origin is `{x | ∑ i, w i * x i = 0}` for a nonzero normal vector `w`.
* `σ(v)` is the vector `i ↦ v (σ i)`, and `m_H` is the number of permutations `σ` of `Fin n`
  with `σ(v) ∈ H`.
-/

namespace OMA.S_mo_315740

/-- The number of permutations `σ` with `σ(v)` in the hyperplane with normal vector `w`. -/
noncomputable def m {n : ℕ} (v w : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∑ i, w i * v (σ i) = 0).card

/-- The suspected answer: for distinct positive entries, every hyperplane through the origin
contains at most `(n-1)!` of the vectors `σ(v)`. -/
theorem main : ∀ (n : ℕ) (v : Fin n → ℝ), Function.Injective v → (∀ i, 0 < v i) →
    ∀ w : Fin n → ℝ, w ≠ 0 → m v w ≤ (n - 1).factorial := by
  sorry

end OMA.S_mo_315740
