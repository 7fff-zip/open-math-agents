import Mathlib

/-!
# A377992: Irregular triangle giving on row n all antiderivatives of A024451(n), for n >= 2.

Source: https://oeis.org/A377992
Credit: @luciusacarr

The entry (data 6, 30, 58, 210, 435, 507, ..., offset 2) records the claims: Because A024451 is
a subsequence of A048103, this is also. And if all terms of A024451 are squarefree as is
conjectured, then all terms of this sequence are cubefree (A004709).

Reading of the source:
* D is the arithmetic derivative (A003415): D(n) = Sum over primes p | n of (n/p) * v_p(n), so
  D(p) = 1 for primes, D(ab) = D(a) b + a D(b), D(0) = D(1) = 0.
* A024451(n) is the numerator of Sum_{i=1..n} 1/prime(i) (prime(1) = 2), n >= 1.
* Row n (n >= 2) consists of all x with D(x) = A024451(n); the terms of the sequence are these x.
* A048103 = numbers not divisible by p^p for any prime p; cubefree = not divisible by p^3 for
  any prime p.
* The claims, as a conjunction: every A024451(n) (n >= 1) lies in A048103; every term lies in
  A048103; and if every A024451(n) (n >= 1) is squarefree, then every term is cubefree.
-/

namespace OMA.S_oeis_a377992

/-- The arithmetic derivative: `D(n) = Σ_{p | n prime} (n / p) * v_p(n)` (so `D(p) = 1` for primes
and `D(a b) = D(a) b + a D(b)`; `D(0) = D(1) = 0`). -/
def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- The k-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A024451: numerator of `Σ_{i=1..n} 1/prime(i)`. -/
noncomputable def A024451 (n : ℕ) : ℕ := (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / prime i).num.natAbs

theorem main :
    (∀ n, 1 ≤ n → ∀ p, p.Prime → ¬ p ^ p ∣ A024451 n) ∧
    (∀ n, 2 ≤ n → ∀ x, D x = A024451 n → ∀ p, p.Prime → ¬ p ^ p ∣ x) ∧
    ((∀ n, 1 ≤ n → Squarefree (A024451 n)) →
      ∀ n, 2 ≤ n → ∀ x, D x = A024451 n → ∀ p, p.Prime → ¬ p ^ 3 ∣ x) := by
  sorry

end OMA.S_oeis_a377992
