import Mathlib

/-!
# OEIS A257904: conjecture on the (a, d) algorithm

Source: https://oeis.org/A257904
Credit: @max-otc

Claim: for every integer a(1) ≥ 0 and every integer d(1), the sequence a is a permutation of the nonnegative integers (a(1) = 0) or of the positive integers (a(1) > 0). The sequence d is a permutation of the integers (d(1) = 0) or of the nonzero integers (d(1) > 0).
Conventions: the sequences are 0-indexed in Lean, so `aSeq a1 d1 n` is a(n+1) and `dSeq a1 d1 n` is d(n+1). The step picks the least integer h > -a(k) with h not in D(k) and a(k)+h not in A(k). The conjecture is stated for all starting values a1 ≥ 0 and d1 ∈ ℤ, as in the site's text, not only the case a(1) = 0, d(1) = 2.
-/

namespace OMA.S_oeis_a257904

/-- History of pairs (a(k), d(k)), newest first, after n steps of the algorithm. -/
noncomputable def hist (a1 d1 : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(a1, d1)]
  | n + 1 =>
    let l := hist a1 d1 n
    let a := (l.headD (a1, d1)).1
    let m := sInf {m : ℕ | (-a + 1 + (m : ℤ)) ∉ l.map Prod.snd ∧
      (a + (-a + 1 + (m : ℤ))) ∉ l.map Prod.fst}
    let h : ℤ := -a + 1 + (m : ℤ)
    (a + h, h) :: l

/-- a(n+1). -/
noncomputable def aSeq (a1 d1 : ℤ) (n : ℕ) : ℤ := ((hist a1 d1 n).headD (a1, d1)).1

/-- d(n+1). -/
noncomputable def dSeq (a1 d1 : ℤ) (n : ℕ) : ℤ := ((hist a1 d1 n).headD (a1, d1)).2

theorem main : ∀ a1 d1 : ℤ, 0 ≤ a1 →
    Function.Injective (aSeq a1 d1) ∧ Function.Injective (dSeq a1 d1) ∧
    (a1 = 0 → Set.range (aSeq a1 d1) = {x : ℤ | 0 ≤ x}) ∧
    (0 < a1 → Set.range (aSeq a1 d1) = {x : ℤ | 0 < x}) ∧
    (d1 = 0 → Set.range (dSeq a1 d1) = Set.univ) ∧
    (0 < d1 → Set.range (dSeq a1 d1) = {x : ℤ | x ≠ 0}) := by
  sorry

end OMA.S_oeis_a257904
