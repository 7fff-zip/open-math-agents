import OMAStatements.S_mo_69411
import Mathlib

open OMA.S_mo_69411

theorem OMA.solution : type_of% @OMA.S_mo_69411.main := by
  constructor
  · intro p hp z hz
    have h := hz.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp)
    exact (Complex.re_le_norm z).trans (by exact_mod_cast h.le)
  · let p : Polynomial ℝ := Polynomial.X ^ 8 - Polynomial.C 16
    have he (x : ℝ) : p.eval x = x ^ 8 - 16 := by simp [p]
    have hmono : StrictMonoOn p.eval (Set.Ioi 0) := by
      intro x hx y _ hxy
      simp only [he]
      exact sub_lt_sub_right (pow_lt_pow_left₀ hxy (le_of_lt hx) (by decide : 8 ≠ 0)) _
    refine ⟨p, ?_, hmono, ?_, 1 + Complex.I, ?_, by norm_num, by norm_num⟩
    · simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Pi.sub_def, p] using!
        (((convexOn_pow (𝕜 := ℝ) 8).subset Set.Ioi_subset_Ici_self (convex_Ioi _)).sub
          (concaveOn_const (c := (16 : ℝ)) (convex_Ioi _)))
    · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hr : p.IsRoot (Real.sqrt 2) := by
        change p.eval _ = 0
        rw [he, show (Real.sqrt 2) ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 by ring, hs]
        norm_num
      refine ⟨Real.sqrt 2, ⟨by positivity, hr⟩, ?_⟩
      intro y hy
      exact hmono.injOn hy.1 (by exact Real.sqrt_pos.2 (by norm_num)) (hy.2.trans hr.symm)
    · simp [p, Polynomial.IsRoot]
      norm_num [Complex.ext_iff, pow_succ]
