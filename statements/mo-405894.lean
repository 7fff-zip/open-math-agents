import Mathlib

namespace OMA.S_mo_405894

/-- Complete characterization of fields `K` over which every irreducible polynomial `f ∈ K[X]`
divides a binomial `X ^ n + C a` (`n ≥ 1`, `a ∈ K`): this holds if and only if either `K` is
separably closed or `K` has prime characteristic and every nonzero element of `K` is a root of
unity (i.e., `K` is algebraic over a finite field). In particular, over any other field there
exists an irreducible polynomial dividing no `X ^ n + C a`. -/
theorem main : ∀ (K : Type*) [Field K],
    (∀ f : Polynomial K, Irreducible f → ∃ n : ℕ, 0 < n ∧ ∃ a : K, f ∣ Polynomial.X ^ n + Polynomial.C a) ↔
    (IsSepClosed K ∨ (∃ p : ℕ, Nat.Prime p ∧ CharP K p ∧ ∀ x : K, x ≠ 0 → ∃ m : ℕ, 0 < m ∧ x ^ m = 1)) := by
  sorry

end OMA.S_mo_405894
