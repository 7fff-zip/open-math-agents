import Mathlib

/-!
# OEIS A387423: zeros of (bit length of n) minus (common binary prefix length of n and sigma(n))

Source: https://oeis.org/A387423
Credit: @max-otc

The claim is the conjunction of two statements about the positions n ≥ 1 where a(n) = 0:
(1) a(n) = 0 iff sigma(n) = 2^k * n + r for some k ≥ 0 and 0 ≤ r < 2^k;
(2) the conjecture that a(n) = 0 iff sigma(n) = 2^k * n for some k, i.e. exactly the numbers of A336702 (abundancy index a power of 2, including n = 1).
Conventions: offset 1; binary expansions are written most significant bit first, and the common prefix is compared digit by digit.
Not stated here: the remark that quasi-perfect numbers and their generalizations would give zeros 'if such numbers exist' (conditional, and subsumed by (1)).
-/

namespace OMA.S_oeis_a387423

/-- Length of the longest common prefix of two lists. -/
def cp : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => if a = b then 1 + cp as bs else 0
  | _, _ => 0

/-- A387423: length of binary expansion of n minus the length of the common prefix of the
binary expansions of n and sigma(n). -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 2 n).length -
    cp (Nat.digits 2 n).reverse (Nat.digits 2 (ArithmeticFunction.sigma 1 n)).reverse

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((a n = 0 ↔ ∃ k r : ℕ, r < 2 ^ k ∧ ArithmeticFunction.sigma 1 n = 2 ^ k * n + r) ∧
     (a n = 0 ↔ ∃ k : ℕ, ArithmeticFunction.sigma 1 n = 2 ^ k * n)) := by
  sorry

end OMA.S_oeis_a387423
