import OMAStatements.S_mo_463695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463695.main := by
  intro X d hdiag _ _
  classical
  constructor
  · rintro ⟨m, hm⟩
    cases isEmpty_or_nonempty X with
    | inl he =>
      exact ⟨fun _ => ∅, monotone_const, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
    | inr hn =>
      obtain ⟨o⟩ := hn
      refine ⟨fun n => {x | dist o x ≤ (n : ℝ)}, ?_, ?_, ?_⟩
      · intro i j hij x hx
        change dist o x ≤ (i : ℝ) at hx
        change dist o x ≤ (j : ℝ)
        exact le_trans hx (Nat.cast_le.mpr hij)
      · intro x
        exact exists_nat_ge (dist o x)
      · intro n x hx y hy
        change dist o x ≤ (n : ℝ) at hx
        change dist o y ≤ (n : ℝ) at hy
        have h := dist_triangle_left x y o
        exact (hm x y).trans (by change dist x y ≤ _; linarith)
  · rintro ⟨S, hs, hex, hd⟩
    choose f hf using hex
    let D (x y : X) : ℝ := if x = y then 0 else 2 * ((f x : ℝ) + f y + 1)
    have hnn (x y : X) : 0 ≤ D x y := by dsimp [D]; split <;> positivity
    let m : MetricSpace X := {
      dist := D
      dist_self := fun x => by simp [D]
      dist_comm := fun x y => by simp [D, eq_comm, add_comm]
      dist_triangle := by
        intro x y z
        by_cases hxy : x = y
        · subst y; simp [D]
        by_cases hyz : y = z
        · subst z; simp [D]
        by_cases hxz : x = z
        · subst z; simpa [D, hxy, Ne.symm hxy] using add_nonneg (hnn x y) (hnn y x)
        simp [D, hxy, hyz, hxz]
        linarith [show 0 ≤ (f y : ℝ) by positivity]
      eq_of_dist_eq_zero := by
        intro x y h
        by_contra hn
        have : 0 < D x y := by simp [D, hn]; positivity
        linarith }
    refine ⟨m, fun x y => ?_⟩
    change d x y ≤ D x y
    by_cases h : x = y
    · subst y; simp [hdiag, D]
    have hx := hs (Nat.le_add_right (f x) (f y)) (hf x)
    have hy := hs (Nat.le_add_left (f y) (f x)) (hf y)
    have H := hd (f x + f y) x hx y hy
    push_cast at H
    simp [D, h]
    linarith
