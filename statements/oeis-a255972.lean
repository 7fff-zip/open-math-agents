import Mathlib

/-!
# A255972: Least preimages of the greedy sequence A251604

Source: https://oeis.org/A255972
Credit: @Aryan-Poonacha

Both sequences are indexed by positive integers. Index zero below is
unused. The recursion is the least-unused rule of https://oeis.org/A251604.
-/

namespace OMA.S_oeis_a255972

noncomputable def a251604 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | n + 4 => sInf {m : ℕ | 0 < m ∧
      (∀ j : Fin (n + 4), 0 < j.val → a251604 j.val ≠ m) ∧
      ¬ Nat.Coprime m (a251604 (n + 2) + a251604 (n + 3)) ∧
      Nat.Coprime m (a251604 (n + 3))}
termination_by n => n
decreasing_by all_goals omega

noncomputable def a255972 (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ a251604 m = n}

theorem main :
    Set.BijOn a251604 (Set.Ioi 0) (Set.Ioi 0) →
    ∀ n : ℕ, 0 < n → 0 < a255972 n ∧
      a251604 (a255972 n) = n ∧ a255972 (a251604 n) = n := by
  sorry

end OMA.S_oeis_a255972
