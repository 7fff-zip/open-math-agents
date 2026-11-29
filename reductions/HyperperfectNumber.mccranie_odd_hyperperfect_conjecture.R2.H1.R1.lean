import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2
import Mathlib
/-!
# Step `HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R2.H1`: a congruence obstruction for hyperperfect numbers
`n` is `k`-hyperperfect when `n = 1 + k (σ(n) - n - 1)`. Reducing modulo a prime `p ∣ n` gives
`1 + k (σ(n) - 1) ≡ 0 (mod p)`. Writing `n = p^e m` with `p ∤ m`, `σ(n) = σ(p^e) σ(m)` and
`σ(p^e) ≡ 1 (mod p)`, so `p ∣ 1 + k (σ(m) - 1)` for every prime `p ∣ n`.
* `H1`: some prime `p ∣ n` has `p ∤ 1 + k (σ(n / p^{v_p(n)}) - 1)` (then `n` is not `k`-hyperperfect);
* `H2`: every prime `p ∣ n` satisfies the local congruence (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1

open HyperperfectNumber ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime factor fails the local congruence. -/
def H1 : Prop :=
  ∀ k n p : ℕ, Odd k → 1 < k → IsHyperperfect k n → (∀ p : ℕ, p.Prime → p ∣ n → k < p) →
    (∑ d ∈ n.divisors, d) % 4 = 2 →
    (∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      ∀ p : ℕ, p ≠ q → Even (n.factorization p)) →
    (∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, p ≤ r) ∧ (∀ r ∈ n.primeFactors, r ≠ p → q ≤ r) ∧
      p < 3 * k ∧ (p - k - 1) * (q - 1) < 3 * k * p) →
    p.Prime → p ∣ n → ¬ p ∣ 1 + k * (σ 1 (n / p ^ n.factorization p) - 1) →
    n.primeFactors.card ≠ 3

/-- Every prime factor satisfies the local congruence. -/
def H2 : Prop :=
  ∀ k n : ℕ, Odd k → 1 < k → IsHyperperfect k n → (∀ p : ℕ, p.Prime → p ∣ n → k < p) →
    (∑ d ∈ n.divisors, d) % 4 = 2 →
    (∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      ∀ p : ℕ, p ≠ q → Even (n.factorization p)) →
    (∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, p ≤ r) ∧ (∀ r ∈ n.primeFactors, r ≠ p → q ≤ r) ∧
      p < 3 * k ∧ (p - k - 1) * (q - 1) < 3 * k * p) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ 1 + k * (σ 1 (n / p ^ n.factorization p) - 1)) →
    n.primeFactors.card ≠ 3

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2.H1 := by
  intro h1 h2 k n c1 c2 c3 c4 c5 c6 c7
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ 1 + k * (σ 1 (n / p ^ n.factorization p) - 1)
  · obtain ⟨p, hp, hpn, hnd⟩ := h
    exact h1 k n p c1 c2 c3 c4 c5 c6 c7 hp hpn hnd
  · push_neg at h
    exact h2 k n c1 c2 c3 c4 c5 c6 c7 h

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1
