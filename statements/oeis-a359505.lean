import Mathlib

/-!
# OEIS A359505: at most one new prime factor in P - 1

Source: https://oeis.org/A359505

Credit: @max-otc

Claim: in the construction of A359505, for every n ≥ 3, the first product P (in ascending order) of distinct earlier terms with P-1 having a prime factor outside a(1..n-1) has at most one such prime factor. So 'the smallest such' is unnecessary.
Conventions: `A k` is the set of the first k+2 terms, so `A 0 = {2,3}` and a(n) is `next (A (n-3))` for n ≥ 3. Products range over nonempty subsets, including single terms.
Not stated here: the verification up to n = 10000.
-/

namespace OMA.S_oeis_a359505

/-- The least product P of a nonempty subset of S such that P-1 has a prime factor not in S. -/
noncomputable def chosenP (S : Finset ℕ) : ℕ :=
  sInf {P : ℕ | (∃ T ∈ S.powerset, T.Nonempty ∧ ∏ x ∈ T, x = P) ∧
    ∃ p, p.Prime ∧ p ∣ P - 1 ∧ p ∉ S}

/-- The next term: the smallest prime factor of chosenP S - 1 not in S. -/
noncomputable def next (S : Finset ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ∣ chosenP S - 1 ∧ p ∉ S}

/-- `A k` is the set of the first k+2 terms of the sequence. -/
noncomputable def A : ℕ → Finset ℕ
  | 0 => {2, 3}
  | k + 1 => insert (next (A k)) (A k)

theorem main : ∀ k : ℕ,
    (((chosenP (A k) - 1).primeFactors).filter (fun p => p ∉ A k)).card ≤ 1 := by
  sorry

end OMA.S_oeis_a359505
