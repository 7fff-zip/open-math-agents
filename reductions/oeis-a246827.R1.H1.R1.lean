import OMAReductions.R_oeis_a246827_R1
import Mathlib

/-!
# Doubling the abundancy of `n ≡ 2 (mod 4)` with a `3`-perfect number

Target: step `oeis-a246827.R1.H1`: for every even `n` some `x` has `σ(x)/x = 2 σ(n)/n`.

Write `n = 2m` with `m` odd, so `σ(n)/n = (3/2) σ(m)/m`, and we need abundancy `3 σ(m)/m`.
A `3`-perfect number `P` (`σ(P) = 3P`) coprime to `m` gives it: `x = P m`. The two smallest,
`120 = 2³·3·5` and `672 = 2⁵·3·7`, are coprime to `m` whenever `m` is prime to `15`, respectively
to `21`. (For `4 ∣ n` the same idea needs a number of abundancy `4 - 2^(1-a)`, not a multiperfect.)

* `H1`: `n ≡ 2 (mod 4)` and `n` is coprime to `15` or to `21`;
* `H2`: every other even `n`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a246827_R1_H1_R1

/-- `n ≡ 2 (mod 4)`, prime to `15` or to `21`: multiply the odd part by `120` or `672`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n % 4 = 2 → (Nat.Coprime n 15 ∨ Nat.Coprime n 21) →
  ∃ x : ℕ, 0 < x ∧
    (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

/-- The remaining even `n`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Even n → ¬ (n % 4 = 2 ∧ (Nat.Coprime n 15 ∨ Nat.Coprime n 21)) →
  ∃ x : ℕ, 0 < x ∧
    (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a246827_R1.H1 := by
  intro h1 h2 n hn he
  by_cases h : n % 4 = 2 ∧ (Nat.Coprime n 15 ∨ Nat.Coprime n 21)
  · exact h1 n hn h.1 h.2
  · exact h2 n hn he h

end OMA.R_oeis_a246827_R1_H1_R1
