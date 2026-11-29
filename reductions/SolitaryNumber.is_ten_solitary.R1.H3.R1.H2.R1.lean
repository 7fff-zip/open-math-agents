import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1
import Mathlib
/-!
# Step `SolitaryNumber.is_ten_solitary.R1.H3.R1.H2`: a congruence obstruction
An odd square `m` with `σ(m)/m = 9/5` has `10 σ(m) = 18 m`, so every prime `p ∣ m` other than `5`
divides `σ(m)` (`p` is odd). Writing `m = p^e k` with `p ∤ k`, `σ(m) = σ(p^e) σ(k)` and
`σ(p^e) ≡ 1 (mod p)`, so `p ∣ σ(k)`.
* `H1`: some prime `p ∣ m`, `p ≠ 5`, has `p ∤ σ(m / p^{v_p(m)})`;
* `H2`: every such prime divides `σ(m / p^{v_p(m)})` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime factor other than `5` fails the local divisibility. -/
def H1 : Prop :=
  ∀ m p : ℕ, Odd m → IsSquare m → 3 ≤ m.primeFactors.card →
    p.Prime → p ∣ m → p ≠ 5 → ¬ p ∣ σ 1 (m / p ^ m.factorization p) →
    σ 1 m * 10 ≠ 18 * m

/-- Every prime factor other than `5` satisfies the local divisibility. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 3 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 5 → p ∣ σ 1 (m / p ^ m.factorization p)) →
    σ 1 m * 10 ≠ 18 * m

theorem main : H1 → H2 → OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1.H2 := by
  intro h1 h2 m c1 c2 c3
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 5 ∧ ¬ p ∣ σ 1 (m / p ^ m.factorization p)
  · obtain ⟨p, hp, hpm, hp5, hnd⟩ := h
    exact h1 m p c1 c2 c3 hp hpm hp5 hnd
  · push_neg at h
    exact h2 m c1 c2 c3 h

end OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1
