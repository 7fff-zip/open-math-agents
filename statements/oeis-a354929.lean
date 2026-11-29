import Mathlib

/-!
# OEIS A354929: numbers of the form 2*p^e, with p an odd prime and e >= 2

Source: https://oeis.org/A354929
Credit: Sudharsan Rajendiran

A354929 lists the numbers `2 * p ^ e` with `p` an odd prime and `e ≥ 2`. The entry (Antti
Karttunen, 2022) conjectures that these are exactly the numbers `k > 1` such that
A047994(k) = A344005(k) and `k` is in A265128.

Conventions: A047994 is the unitary totient, multiplicative with `uphi(p^e) = p^e - 1`, written as
`k.factorization.prod fun p e => p ^ e - 1`. A344005(k) is the least positive `m` with
`k ∣ m * (m + 1)`. A265128 is the set of nonprimes excluding numbers of the form `2 * p` and
`p ^ i` (`p` prime, `i ≥ 1`); for `k > 1` this is: `k` is not prime, not a prime power, and not
twice a prime. The conjecture is stated as an equivalence for every `k > 1`.
-/

namespace OMA.S_oeis_a354929

/-- A047994: the unitary totient function. -/
def uphi (k : ℕ) : ℕ := k.factorization.prod fun p e => p ^ e - 1

/-- A344005(k): the smallest positive `m` such that `k` divides `m * (m + 1)`. -/
noncomputable def oblongMin (k : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ k ∣ m * (m + 1)}

/-- Membership in A265128 for `k > 1`: nonprime, not a prime power, and not twice a prime. -/
def InA265128 (k : ℕ) : Prop :=
  ¬ k.Prime ∧ ¬ IsPrimePow k ∧ ¬ ∃ p : ℕ, p.Prime ∧ k = 2 * p

theorem main :
    ∀ k : ℕ, 1 < k →
      ((uphi k = oblongMin k ∧ InA265128 k) ↔
        ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ e ∧ k = 2 * p ^ e) := by
  sorry

end OMA.S_oeis_a354929
