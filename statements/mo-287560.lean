import Mathlib

/-!
# A primality test similar to the AKS test

Source: https://mathoverflow.net/questions/287560

Status: open conjecture (Pedja, MathOverflow 287560, December 2017): the claim below is formulated
in the question, which then asks about the test it gives.

Question (Pedja, CC BY-SA 3.0). Define polynomials
`P_n^{(a)}(x) = (1/2)((x - √(x^2+a))^n + (x + √(x^2+a))^n)`, equivalently by the recurrence
`P_0^{(a)}(x) = 1`, `P_1^{(a)}(x) = x`, `P_{n+1}^{(a)}(x) = 2x P_n^{(a)}(x) + a P_{n-1}^{(a)}(x)`.
Claim: let `a ∈ ℤ`, `n ∈ ℕ`, `n ≥ 3` and `gcd(a, n) = 1`. Then `n` is prime if and only if
`P_n^{(a)}(x) ≡ x^n (mod n)`.

Formalization notes:
* `P a n` is `P_n^{(a)}(x)`, defined by the recurrence given in the question; it lies in `ℤ[X]`.
* `P_n^{(a)}(x) ≡ x^n (mod n)` is a congruence of polynomials: every coefficient of
  `P_n^{(a)}(x) - x^n` is divisible by `n`, i.e. the reduction of `P a n` to `(ZMod n)[X]` is `X ^ n`.
* Not formalized: the follow-up questions about the running time of the resulting test.
-/

namespace OMA.S_mo_287560

open Polynomial

/-- The polynomials `P_n^{(a)}(x)` of the question: `P_0 = 1`, `P_1 = x`,
`P_{n+1} = 2x P_n + a P_{n-1}`. -/
noncomputable def P (a : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | (n + 2) => 2 * X * P a (n + 1) + C a * P a n

/-- The claim of MathOverflow 287560. -/
theorem main : ∀ (a : ℤ) (n : ℕ), 3 ≤ n → Int.gcd a n = 1 →
    (Nat.Prime n ↔ (P a n).map (Int.castRingHom (ZMod n)) = X ^ n) := by
  sorry

end OMA.S_mo_287560
