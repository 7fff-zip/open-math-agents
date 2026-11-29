import Mathlib

/-!
# OEIS A257877 (general Rule 1 conjecture)

Source: https://oeis.org/A257877
Credit: @max-otc

Rule 1 is started from a(1) ≥ 0 and an integer d(1). Conjecture: (a(n)) is a permutation of the nonnegative integers if a(1) = 0, and of the positive integers if a(1) > 0. Also (d(n)) is a permutation of the integers if d(1) = 0, and of the nonzero integers if d(1) > 0.
Conventions: terms are 0-indexed in Lean, so `aSeq a1 d1 n` is a(n+1). The state is the list of pairs (a, d) so far, newest first. Each new term tries Step 1 (greatest admissible negative h), else Step 2 (least admissible positive h).
Not stated here: any claim about (d(n)) when d(1) < 0, since the source does not say. The a-part is stated for all integers d(1).
-/

namespace OMA.S_oeis_a257877

/-- Next pair (a, d) given the history, newest first. -/
noncomputable def next (L : List (ℤ × ℤ)) : ℤ × ℤ :=
  let ak : ℤ := (L.headD (0, 0)).1
  let S : Finset ℤ := (Finset.Ioo (1 - ak) 0).filter
    (fun h => h ∉ L.map Prod.snd ∧ ak + h ∉ L.map Prod.fst)
  if hS : S.Nonempty then (ak + S.max' hS, S.max' hS)
  else
    let m : ℤ := ((sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ L.map Prod.snd ∧
      ak + (h : ℤ) ∉ L.map Prod.fst} : ℕ) : ℤ)
    (ak + m, m)

/-- History of states, newest first. -/
noncomputable def states (a1 : ℕ) (d1 : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [((a1 : ℤ), d1)]
  | n + 1 => next (states a1 d1 n) :: states a1 d1 n

/-- a(n+1). -/
noncomputable def aSeq (a1 : ℕ) (d1 : ℤ) (n : ℕ) : ℤ :=
  ((states a1 d1 n).headD (0, 0)).1

/-- d(n+1). -/
noncomputable def dSeq (a1 : ℕ) (d1 : ℤ) (n : ℕ) : ℤ :=
  ((states a1 d1 n).headD (0, 0)).2

theorem main : ∀ (a1 : ℕ) (d1 : ℤ),
    (Function.Injective (aSeq a1 d1) ∧
      Set.range (aSeq a1 d1) = (if a1 = 0 then Set.Ici (0 : ℤ) else Set.Ici (1 : ℤ))) ∧
    (0 ≤ d1 → Function.Injective (dSeq a1 d1) ∧
      Set.range (dSeq a1 d1) = (if d1 = 0 then Set.univ else {x : ℤ | x ≠ 0})) := by
  sorry

end OMA.S_oeis_a257877
