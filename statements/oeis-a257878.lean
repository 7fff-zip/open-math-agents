import Mathlib

/-!
# OEIS A257878: Rule 1 sequences, permutation conjecture

Source: https://oeis.org/A257878
Credit: @max-otc

Claim: for every integer a(1) ≥ 0 and every integer d(1), the sequence (a(n)) produced by Rule 1 is injective with range the nonnegative integers (if a(1) = 0) or the positive integers (if a(1) > 0). Also (d(n)) is injective with range all integers (if d(1) = 0) or all nonzero integers (if d(1) > 0).
Conventions: the sequences are indexed from 0 in Lean, so index n is the term n+1 in the OEIS. All values are in ℤ. Each step takes the greatest admissible negative h in (1-a(k), 0) if one exists, otherwise the least positive admissible h.
Not stated here: the conclusion about (d(n)) when d(1) < 0, because the source does not specify it.
-/

namespace OMA.S_oeis_a257878

/-- Admissible negative steps: h with 1 - a < h < 0, h not in D, a + h not in A. -/
noncomputable def negCands (A D : Finset ℤ) (a : ℤ) : Finset ℤ :=
  (Finset.Ioo (1 - a) 0).filter (fun h => h ∉ D ∧ a + h ∉ A)

/-- The step h chosen by Rule 1 (Step 1 if possible, otherwise Step 2). -/
noncomputable def nextH (A D : Finset ℤ) (a : ℤ) : ℤ :=
  if hne : (negCands A D a).Nonempty then (negCands A D a).max' hne
  else ((sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ a + (h : ℤ) ∉ A} : ℕ) : ℤ)

/-- State (A, D, a, d) after k terms; index 0 is the initial state with k = 1. -/
noncomputable def st (a1 d1 : ℤ) : ℕ → Finset ℤ × Finset ℤ × ℤ × ℤ
  | 0 => ({a1}, {d1}, a1, d1)
  | n + 1 =>
    let s := st a1 d1 n
    let h := nextH s.1 s.2.1 s.2.2.1
    (insert (s.2.2.1 + h) s.1, insert h s.2.1, s.2.2.1 + h, h)

/-- a(n+1) of the sequence with initial values a1, d1. -/
noncomputable def aSeq (a1 d1 : ℤ) (n : ℕ) : ℤ := (st a1 d1 n).2.2.1

/-- d(n+1) of the sequence with initial values a1, d1. -/
noncomputable def dSeq (a1 d1 : ℤ) (n : ℕ) : ℤ := (st a1 d1 n).2.2.2

theorem main : ∀ a1 d1 : ℤ, 0 ≤ a1 →
    Function.Injective (aSeq a1 d1) ∧
    (a1 = 0 → Set.range (aSeq a1 d1) = {x : ℤ | 0 ≤ x}) ∧
    (0 < a1 → Set.range (aSeq a1 d1) = {x : ℤ | 0 < x}) ∧
    (d1 = 0 → Function.Injective (dSeq a1 d1) ∧ Set.range (dSeq a1 d1) = Set.univ) ∧
    (0 < d1 → Function.Injective (dSeq a1 d1) ∧ Set.range (dSeq a1 d1) = {x : ℤ | x ≠ 0}) := by
  sorry

end OMA.S_oeis_a257878
