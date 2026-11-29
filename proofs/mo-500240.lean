import OMAStatements.S_mo_500240
import Mathlib

/-!
Disproof. Take the four points `A = (5, 0)`, `B = (-3, 4)`, `C = (-3, -4)` and `D = (-4, 0)`.

* All four lie in the closed disk of radius `5` about the origin, and `A, B, C` lie on its
  boundary. No circle of radius `< 5` encloses `A, B, C`: with the weights `6, 5, 5`,
  `6|A - c|² + 5|B - c|² + 5|C - c|² = 400 + 16|c|² ≥ 400`. So the circle of radius `5` about
  the origin is a smallest enclosing circle.
* The squared distances are `|AB|² = |AC|² = 80`, `|BC|² = 64`, `|AD|² = 81`,
  `|BD|² = |CD|² = 17`. So the only pair at maximal distance is `{A, D}`, but `D` is at
  distance `4` from the center, not on the circle.
-/

open OMA.S_mo_500240

namespace OMA.MO500240Disproof

theorem sqrt_le_of {x r : ℝ} (hr : 0 ≤ r) (h : x ≤ r ^ 2) : Real.sqrt x ≤ r :=
  calc Real.sqrt x ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h
    _ = r := Real.sqrt_sq hr

theorem le_sqrt_of {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x :=
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h

theorem sq_le_of {x r : ℝ} (hx : 0 ≤ x) (h : Real.sqrt x ≤ r) : x ≤ r ^ 2 := by
  nlinarith [Real.mul_self_sqrt hx, Real.sqrt_nonneg x]

theorem sq_eq_of {x r : ℝ} (hx : 0 ≤ x) (h : Real.sqrt x = r) : x = r ^ 2 := by
  rw [← h, Real.sq_sqrt hx]

theorem ge_of_le_sqrt {x a : ℝ} (hx : 0 ≤ x) (h : a ≤ Real.sqrt x) (ha : 0 ≤ a) :
    a ^ 2 ≤ x := by
  nlinarith [Real.mul_self_sqrt hx, Real.sqrt_nonneg x]

end OMA.MO500240Disproof

open OMA.MO500240Disproof in
/-- The four points `(5, 0), (-3, 4), (-3, -4), (-4, 0)` contradict the conjecture. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) := by
  intro h
  have hne : ({(5, 0), (-3, 4), (-3, -4), (-4, 0)} : Finset (ℝ × ℝ)).Nonempty :=
    ⟨(5, 0), by simp⟩
  have henc : Encloses ({(5, 0), (-3, 4), (-3, -4), (-4, 0)} : Finset (ℝ × ℝ)) (0, 0) 5 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      (unfold edist2; apply sqrt_le_of (by norm_num); norm_num)
  have hsmall : IsSmallestEnclosing
      ({(5, 0), (-3, 4), (-3, -4), (-4, 0)} : Finset (ℝ × ℝ)) (0, 0) 5 := by
    refine ⟨henc, ?_⟩
    intro c r hc
    have hA := hc (5, 0) (by simp)
    have hB := hc (-3, 4) (by simp)
    have hC := hc (-3, -4) (by simp)
    unfold edist2 at hA hB hC
    have hr : 0 ≤ r := le_trans (Real.sqrt_nonneg _) hA
    have hA2 := sq_le_of (by positivity) hA
    have hB2 := sq_le_of (by positivity) hB
    have hC2 := sq_le_of (by positivity) hC
    nlinarith [sq_nonneg c.1, sq_nonneg c.2]
  obtain ⟨p, hp, q, hq, hmax, hpc, hqc⟩ := h _ hne (0, 0) 5 hsmall
  have hAD := hmax (5, 0) (by simp) (-4, 0) (by simp)
  have h9 : (9 : ℝ) ≤ edist2 (5, 0) (-4, 0) := by
    unfold edist2
    apply le_sqrt_of (by norm_num)
    norm_num
  have hpq : (9 : ℝ) ≤ edist2 p q := le_trans h9 hAD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  unfold edist2 at hpc hqc hpq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | (have h' := sq_eq_of (by positivity) hpc; norm_num at h'; done)
    | (have h' := sq_eq_of (by positivity) hqc; norm_num at h'; done)
    | (have h' := ge_of_le_sqrt (by positivity) hpq (by norm_num); norm_num at h'; done)
