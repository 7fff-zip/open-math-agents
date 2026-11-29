import Mathlib

/-!
# OEIS A092291: conjectured formula for a(n) via A035112

Source: https://oeis.org/A092291
Credit: @max-otc

Claim: for every n ≥ 1, a(n) = (1 + p * (k - 1)) / 2, where p is the n-th irregular prime
(A000928) and k = A035112(n) is the least even index j with 0 < j ≤ p-3 and p dividing the
numerator of B_j. This was the old conjecture; the site notes it fails first at p = 6449,
so the statement is expected to be false.
Conventions: offset 1, so the n-th irregular prime is Nat.nth irregularPrime (n-1);
m ranges over m ≥ 1 in the definition of a; the quotient of numerators is integer division in ℤ.
-/

namespace OMA.S_oeis_a092291

/-- Irregular primes: p prime and p divides the numerator of some B_{2k}, 1 ≤ k, 2k ≤ p-3. -/
def irregularPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ 2 * k + 3 ≤ p ∧ (p : ℤ) ∣ (bernoulli (2 * k)).num

/-- The n-th irregular prime (A000928), offset 1. -/
noncomputable def irrPrime (n : ℕ) : ℕ := Nat.nth irregularPrime (n - 1)

/-- A092291: least m ≥ 1 with num(B_{2m}/(2m)) / num(B_{2m}/(2m(2m-1))) equal to the n-th
irregular prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧
    (bernoulli (2 * m) / ((2 * m : ℕ) : ℚ)).num /
      (bernoulli (2 * m) / ((2 * m : ℕ) : ℚ) / (((2 * m - 1 : ℕ)) : ℚ)).num
      = (irrPrime n : ℤ)}

/-- A035112: smallest even j with 0 < j ≤ p-3 such that p divides the numerator of B_j,
where p is the n-th irregular prime. -/
noncomputable def A035112 (n : ℕ) : ℕ :=
  sInf {j : ℕ | Even j ∧ 0 < j ∧ j + 3 ≤ irrPrime n ∧
    ((irrPrime n : ℕ) : ℤ) ∣ (bernoulli j).num}

/-- The old conjecture: a(n) = (1 + p*(A035112(n) - 1))/2 for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = (1 + irrPrime n * (A035112 n - 1)) / 2 := by
  sorry

end OMA.S_oeis_a092291
