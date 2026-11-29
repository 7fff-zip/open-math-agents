import Mathlib

/-!
# Unbounded orbits of the "strange arithmetic derivative"

Source: https://mathoverflow.net/questions/152946
Credit: @jarrettbranch

For `n = ∏ p_i^{α_i}` let `f(n) = ∏ α_i p_i^{α_i - 1}`. *Suppose we have an unbounded sequence:
`lim_{k→∞} f^{(k)}(n) = ∞`. Is it true that there is a prime, such that its exponent is unbounded
in this sequence?* The askers think that this is true.

Conventions:
* `f n = ∏_{p ∣ n prime} α_p p^{α_p - 1}` with `α_p = n.factorization p` (so `f 1 = 1`, and
  `f 0 = 1` by Mathlib's conventions; this does not matter, since the hypothesis rules it out).
* `main` states the affirmative answer: if `f^[k] n → ∞`, then some prime `p` has
  `(f^[k] n).factorization p` unbounded in `k`.
-/

namespace OMA.S_mo_152946

/-- The map `f`. -/
def f (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p * p ^ (n.factorization p - 1)

/-- The question of mo-152946, in the affirmative. -/
theorem main : ∀ n : ℕ, Filter.Tendsto (fun k => f^[k] n) Filter.atTop Filter.atTop →
    ∃ p, p.Prime ∧ ∀ M : ℕ, ∃ k, M < (f^[k] n).factorization p := by
  sorry

end OMA.S_mo_152946
