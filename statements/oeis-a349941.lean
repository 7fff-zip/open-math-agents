import Mathlib

/-!
# OEIS A349941: local maxima of A309906 at numbers coprime to 6

Source: https://oeis.org/A349941
Credit: Sudharsan Rajendiran

A349941 lists the numbers k > 1 not divisible by 2 or 3 such that
A309906(k-1) < A309906(k) > A309906(k+1), where A309906(n) is the smallest number of divisors of
p^n - 1 that may occur for arbitrarily large primes p. The OEIS entry states the conjecture that these
are exactly the numbers k > 1 not divisible by 2 or 3 such that
liminf_{i -> oo} d(p(i)^(k-1) - 1) < liminf_{i -> oo} d(p(i)^k - 1) > liminf_{i -> oo} d(p(i)^(k+1) - 1),
where p(i) is the i-th prime and d is the number-of-divisors function.

Conventions: A309906 is defined by its OEIS formula A309906(n) = d(A079612(n)) * 2^d(n), where
A079612(n) is the largest m such that a^n = 1 (mod m) whenever a is coprime to m. The liminf is taken
in `ℕ∞` (so it is always meaningful), along `Nat.nth Nat.Prime i` (the (i+1)-th prime). The
conjecture is stated as the equivalence of the two local-maximum conditions for every k > 1 not
divisible by 2 or 3.
-/

namespace OMA.S_oeis_a349941

/-- A079612(n): the largest `m` such that `a ^ n ≡ 1 (mod m)` for every `a` coprime to `m`. -/
noncomputable def lam (n : ℕ) : ℕ :=
  sSup {m : ℕ | 0 < m ∧ ∀ x : ℕ, Nat.Coprime x m → x ^ n ≡ 1 [MOD m]}

/-- A309906(n) = d(A079612(n)) * 2^d(n), with `d` the number of divisors. -/
noncomputable def b (n : ℕ) : ℕ :=
  (lam n).divisors.card * 2 ^ n.divisors.card

/-- liminf over the primes `p` (in increasing order) of the number of divisors of `p ^ k - 1`. -/
noncomputable def L (k : ℕ) : ℕ∞ :=
  Filter.liminf (fun i : ℕ => ((((Nat.nth Nat.Prime i) ^ k - 1).divisors.card : ℕ) : ℕ∞))
    Filter.atTop

theorem main :
    ∀ k : ℕ, 1 < k → ¬ 2 ∣ k → ¬ 3 ∣ k →
      (b (k - 1) < b k ∧ b (k + 1) < b k ↔ L (k - 1) < L k ∧ L (k + 1) < L k) := by
  sorry

end OMA.S_oeis_a349941
