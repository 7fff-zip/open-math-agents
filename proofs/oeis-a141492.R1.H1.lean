import OMAReductions.R_oeis_a141492_R1
import Mathlib

/-!
Bounds 0 <= 1/(e^x - 1) - 1/x + 1/2 < x/12 for x > 0.
Clearing denominators, they are g(x) = (x - 2) e^x + x + 2 >= 0 and
h(x) = e^x (x^2 - 6x + 12) - (x^2 + 6x + 12) > 0. Both vanish at 0 with their
lower derivatives, and g'' = x e^x > 0, h''' = x^2 e^x > 0 on (0, oo), so both are
strictly positive there by repeated strict monotonicity.
-/

namespace OMA.A141492H1

/-- A function vanishing at 0 with positive derivative on (0, oo) is positive there. -/
theorem pos_of_deriv_pos (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < x → 0 < f' x) : ∀ x, 0 < x → 0 < f x := by
  intro x hx
  have hmono : StrictMonoOn f (Set.Ici (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hpos y hy
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rwa [h0] at this

theorem g_pos : ∀ x : ℝ, 0 < x → 0 < (x - 2) * Real.exp x + x + 2 := by
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => (x - 1) * Real.exp x + 1) (x * Real.exp x) x := by
    intro x
    have := (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1
    exact this.congr_deriv (by simp only [id]; ring)
  have d1 : ∀ x : ℝ, HasDerivAt (fun x => (x - 2) * Real.exp x + x + 2)
      ((x - 1) * Real.exp x + 1) x := by
    intro x
    have := ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2
    exact this.congr_deriv (by simp only [id]; ring)
  have p1 := pos_of_deriv_pos _ _ d2 (by simp) (fun x hx => mul_pos hx (Real.exp_pos x))
  exact pos_of_deriv_pos _ _ d1 (by norm_num) p1

theorem h_pos : ∀ x : ℝ, 0 < x →
    0 < Real.exp x * (x ^ 2 - 6 * x + 12) - (x ^ 2 + 6 * x + 12) := by
  have d3 : ∀ x : ℝ, HasDerivAt (fun x => Real.exp x * (x ^ 2 - 2 * x + 2) - 2)
      (Real.exp x * x ^ 2) x := by
    intro x
    have := ((Real.hasDerivAt_exp x).mul ((((hasDerivAt_id x).pow 2).sub
      ((hasDerivAt_id x).const_mul 2)).add_const 2)).sub_const 2
    exact this.congr_deriv (by simp only [id, Pi.sub_apply, Pi.pow_apply]; ring)
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => Real.exp x * (x ^ 2 - 4 * x + 6) - (2 * x + 6))
      (Real.exp x * (x ^ 2 - 2 * x + 2) - 2) x := by
    intro x
    have := ((Real.hasDerivAt_exp x).mul ((((hasDerivAt_id x).pow 2).sub
      ((hasDerivAt_id x).const_mul 4)).add_const 6)).sub
        (((hasDerivAt_id x).const_mul 2).add_const 6)
    exact this.congr_deriv (by simp only [id, Pi.sub_apply, Pi.pow_apply]; ring)
  have d1 : ∀ x : ℝ, HasDerivAt (fun x => Real.exp x * (x ^ 2 - 6 * x + 12) - (x ^ 2 + 6 * x + 12))
      (Real.exp x * (x ^ 2 - 4 * x + 6) - (2 * x + 6)) x := by
    intro x
    have := ((Real.hasDerivAt_exp x).mul ((((hasDerivAt_id x).pow 2).sub
      ((hasDerivAt_id x).const_mul 6)).add_const 12)).sub
        ((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 6)).add_const 12)
    exact this.congr_deriv (by simp only [id, Pi.sub_apply, Pi.pow_apply]; ring)
  have p3 := pos_of_deriv_pos _ _ d3 (by norm_num)
    (fun x hx => mul_pos (Real.exp_pos x) (by positivity))
  have p2 := pos_of_deriv_pos _ _ d2 (by simp) p3
  exact pos_of_deriv_pos _ _ d1 (by simp) p2

end OMA.A141492H1

theorem OMA.solution : OMA.R_oeis_a141492_R1.H1 := by
  intro x hx
  have hE : 1 < Real.exp x := by
    have := Real.add_one_lt_exp hx.ne'
    linarith
  have hE1 : 0 < Real.exp x - 1 := by linarith
  have hg := OMA.A141492H1.g_pos x hx
  have hh := OMA.A141492H1.h_pos x hx
  have key1 : 1 / (Real.exp x - 1) - 1 / x + 1 / 2 =
      ((x - 2) * Real.exp x + x + 2) / (2 * x * (Real.exp x - 1)) := by
    field_simp
    ring
  have key2 : x / 12 - (1 / (Real.exp x - 1) - 1 / x + 1 / 2) =
      (Real.exp x * (x ^ 2 - 6 * x + 12) - (x ^ 2 + 6 * x + 12)) /
        (12 * x * (Real.exp x - 1)) := by
    field_simp
    ring
  constructor
  · rw [key1]
    exact div_nonneg hg.le (by positivity)
  · have : 0 < x / 12 - (1 / (Real.exp x - 1) - 1 / x + 1 / 2) := by
      rw [key2]
      exact div_pos hh (by positivity)
    linarith
