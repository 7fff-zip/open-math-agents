import Mathlib

/-!
# OEIS A332223: a(n) = A005940(1+sigma(A156552(n)))

Source: https://oeis.org/A332223
Credit: Sudharsan Rajendiran

A332223(1) = 1 and, for n > 1, A332223(n) = A005940(1 + sigma(A156552(n))). Antti Karttunen
(Aug 2020) conjectures that no quotient a(n)/n may be an even integer (in particular never a power
of 2 larger than one). We state this as: for every n ≥ 1, 2n does not divide a(n).

Conventions:
* A005940 (Doudna sequence) `D n`: write `m = n - 1` in binary; each `1` bit of `m` at position `i`
  (from the least significant bit, position 0) contributes a factor `prime(z+1)`, where `z` is the
  number of `0` bits of `m` below position `i`; with 0-based `Nat.nth Nat.Prime` this factor is
  `Nat.nth Nat.Prime z`.
* A156552 `U n`: if `n = p_1^e_1 * ... * p_r^e_r` with `p_1 < ... < p_r`, then
  `U n = Sum_i 2^(pi(p_i) - 1 + e_1 + ... + e_(i-1)) * (2^(e_i) - 1)`, matching the PARI program;
  `pi(p) - 1` is `Nat.count Nat.Prime p`, the number of primes below `p`. `U 1 = 0`.
* sigma is the sum of divisors.
-/

namespace OMA.S_oeis_a332223

/-- Number of `0` bits of `m` strictly below bit position `i`. -/
def zerosBelow (m i : ℕ) : ℕ := ((Finset.range i).filter (fun j => m.testBit j = false)).card

/-- A005940, the Doudna sequence (offset 1). -/
noncomputable def D (n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range (Nat.size (n - 1))).filter (fun i => (n - 1).testBit i = true),
    Nat.nth Nat.Prime (zerosBelow (n - 1) i)

/-- A156552: unary-encoded compressed factorization of n. -/
noncomputable def U (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors,
    2 ^ (Nat.count Nat.Prime p + ∑ q ∈ n.primeFactors.filter (· < p), n.factorization q) *
      (2 ^ (n.factorization p) - 1)

/-- A332223 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else D (1 + ∑ d ∈ (U n).divisors, d)

/-- Conjecture: a(n)/n is never an even integer. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ (2 * n ∣ a n) := by
  sorry

end OMA.S_oeis_a332223
