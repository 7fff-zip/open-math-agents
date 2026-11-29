import Mathlib

/-!
# OEIS A235354: least base k > 1 in which prime(n), read in decimal, is prime

Source: https://oeis.org/A235354
Credit: Sudharsan Rajendiran

A235354(n) is the minimal `k > 1` such that the base-`k` representation of the `n`-th prime, read
in decimal, is also prime (offset 1). Vladimir Shevelev (Jan 2014) conjectured that every number
`2, ..., 10` occurs infinitely many times (Conjecture 1) and that the average
`(a(1) + ... + a(n))/n` has a limit (Conjecture 2); Charles R Greathouse IV (Jan 2014) conjectured
that this limit exists and equals 10. We state Conjecture 1 together with Greathouse's form of
Conjecture 2 (which implies Conjecture 2), as a conjunction.

Conventions: the `n`-th prime is `Nat.nth Nat.Prime (n - 1)`; the base-`k` representation of `m`
read in decimal is `Nat.ofDigits 10 (Nat.digits k m)`. Base 10 always works, so the infimum is
attained and `a(n) ≤ 10`.
-/

namespace OMA.S_oeis_a235354

/-- The base-`k` digits of `m`, reread as a decimal numeral. -/
def reread (k m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits k m)

/-- A235354(n): the least `k ≥ 2` such that `reread k (prime(n))` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ (reread k (Nat.nth Nat.Prime (n - 1))).Prime}

theorem main :
    (∀ b : ℕ, 2 ≤ b → b ≤ 10 → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = b}) ∧
      Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / (n : ℝ)) Filter.atTop
        (nhds 10) := by
  sorry

end OMA.S_oeis_a235354
