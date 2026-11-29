import Mathlib

/-!
# abc triples beating the exponent-weighted radical

Source: https://mathoverflow.net/questions/445553
Credit: @jarrettbranch

For `m = p_1^{n_1} ⋯ p_k^{n_k}` let `F(m) = n_1 ⋯ n_k p_1 ⋯ p_k`. The question considers the coprime
positive triples `a + b = c` with `c > F(abc)` (a subset of the triples with `c > rad(abc)`, which
contains `(1, 239^2, 2·13^4)`), and asks: *Should we expect this subset to be infinite as well?*

Conventions:
* `F m = ∏_{p ∣ m} v_p(m) · p`. Coprime means `gcd(a, b) = 1` (then `a, b, c` are pairwise
  coprime). A triple is recorded as the pair `(a, b)`.
* `main` states that the set is infinite.
-/

namespace OMA.S_mo_445553

/-- `F(p_1^{n_1} ⋯ p_k^{n_k}) = n_1 ⋯ n_k p_1 ⋯ p_k`. -/
def F (m : ℕ) : ℕ := m.factorization.prod fun p e => e * p

/-- The question of mo-445553, in the affirmative. -/
theorem main : {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧ Nat.Coprime t.1 t.2 ∧
    F (t.1 * t.2 * (t.1 + t.2)) < t.1 + t.2}.Infinite := by
  sorry

end OMA.S_mo_445553
