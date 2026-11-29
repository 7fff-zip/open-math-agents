import Mathlib

/-!
# OEIS A257705 general conjecture (Rule 1)

Source: https://oeis.org/A257705
Credit: @max-otc

Rule 1 is run from a(1) = a1 ≥ 0 and d(1) = d1 ∈ ℤ. The conjecture says that (a(n)) is a permutation of the
nonnegative integers if a1 = 0 and of the positive integers if a1 > 0. It also says that (d(n)) is a permutation of
ℤ if d1 = 0 and of the nonzero integers if d1 > 0.
Convention: the code indexes from 0, so `A a1 d1 n` is a(n+1). The history is stored newest first.
Each new term tries Step 1 first and falls back to Step 2, which matches the rule's loop.
-/

namespace OMA.S_oeis_a257705

/-- One application of Rule 1 to a history (newest first) of pairs (a, d). -/
noncomputable def step (L : List (ℤ × ℤ)) : ℤ × ℤ :=
  let a : ℤ := L.headI.1
  let S : Finset ℤ := (Finset.Ioo (1 - a) 0).filter
    (fun h => h ∉ L.map Prod.snd ∧ a + h ∉ L.map Prod.fst)
  if hS : S.Nonempty then (a + S.max' hS, S.max' hS)
  else
    let h : ℤ := ((sInf {m : ℕ | 0 < m ∧ (m : ℤ) ∉ L.map Prod.snd ∧
      a + (m : ℤ) ∉ L.map Prod.fst} : ℕ) : ℤ)
    (a + h, h)

/-- History after n steps, newest first, starting from (a1, d1). -/
noncomputable def hist (a1 : ℕ) (d1 : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [((a1 : ℤ), d1)]
  | n + 1 => step (hist a1 d1 n) :: hist a1 d1 n

/-- The sequence a (index 0 is a(1)). -/
noncomputable def A (a1 : ℕ) (d1 : ℤ) (n : ℕ) : ℤ := (hist a1 d1 n).headI.1

/-- The sequence d (index 0 is d(1)). -/
noncomputable def D (a1 : ℕ) (d1 : ℤ) (n : ℕ) : ℤ := (hist a1 d1 n).headI.2

theorem main : ∀ (a1 : ℕ) (d1 : ℤ),
    (a1 = 0 → Function.Injective (A a1 d1) ∧ Set.range (A a1 d1) = {x : ℤ | 0 ≤ x}) ∧
    (0 < a1 → Function.Injective (A a1 d1) ∧ Set.range (A a1 d1) = {x : ℤ | 0 < x}) ∧
    (d1 = 0 → Function.Injective (D a1 d1) ∧ Set.range (D a1 d1) = Set.univ) ∧
    (0 < d1 → Function.Injective (D a1 d1) ∧ Set.range (D a1 d1) = {x : ℤ | x ≠ 0}) := by
  sorry

end OMA.S_oeis_a257705
