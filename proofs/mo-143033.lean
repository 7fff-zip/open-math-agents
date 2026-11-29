import OMAStatements.S_mo_143033

open OMA.S_mo_143033 Filter Topology

private noncomputable def spike (t : ℝ) : S :=
  ⟨fun y => if y=t then 1 else 0, |t|, by
    intro x hx
    have hxt : x ≠ t := fun h => (lt_irrefl _ (h ▸ hx))
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hxt] with y hy
    simp [hy]⟩

private theorem mul_spike_zero (f : S) (t : ℝ) :
    f * spike t = 0 ↔ f.val t = 0 := by
  constructor
  · intro h
    have ht := congrArg (fun g : S => g.val t) h
    simpa [spike, Subring.coe_mul] using ht
  · intro ht
    apply Subtype.ext
    funext y
    change f.val y * (if y = t then 1 else 0) = 0
    by_cases h : y=t <;> simp [h,ht]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143033.main) := by
  rintro ⟨X, top, _, ⟨e⟩⟩
  let E := fun t : ℝ => e (spike t)
  have idemp (t : ℝ) (y : X) : E t y = 0 ∨ E t y = 1 := by
    have h : spike t * spike t = spike t := by
      apply Subtype.ext
      funext z
      change (if z=t then (1:ℝ) else 0) * (if z=t then 1 else 0) = _
      by_cases hz : z=t <;> simp [spike,hz]
    have hh := congrArg (fun f : S => e f y) h
    change e (spike t * spike t) y = E t y at hh
    rw [map_mul] at hh
    change E t y * E t y = E t y at hh
    have := mul_eq_zero.mp (show E t y * (E t y - 1) = 0 by nlinarith only [hh])
    exact this.imp_right sub_eq_zero.mp
  have orth {s t : ℝ} (hst : s ≠ t) (y : X) : E s y * E t y = 0 := by
    have hh : spike s * spike t = 0 := (mul_spike_zero _ _).2 (by simp [spike,hst.symm])
    have h := congrArg (fun f : S => e f y) hh
    simpa [map_mul, E] using h
  let w := fun n : ℕ => (1/2 : ℝ)^n
  let g : C(X, ℝ) :=
    ⟨fun y => ∑' n : ℕ, w n * E n y,
      continuous_tsum (fun n => continuous_const.mul (E n).continuous)
        summable_geometric_two (by
          intro n y
          rcases idemp n y with h | h <;> simp [h,w,Real.norm_eq_abs,abs_of_nonneg])⟩
  let f := e.symm g
  have prod (t : ℝ) : f.val t = 0 ↔ g * E t = 0 := by
    rw [← mul_spike_zero]
    constructor
    · intro h
      simpa [f,E] using congrArg e h
    · intro h
      apply e.injective
      simpa [f,E] using h
  have away (t : ℝ) (ht : t ∉ Set.range (Nat.cast : ℕ → ℝ)) : f.val t = 0 := by
    apply (prod t).2
    ext y
    change (∑' n : ℕ, w n * E n y) * E t y = 0
    rw [← tsum_mul_right]
    have hzero (n : ℕ) : w n * E n y * E t y = 0 := by
      rw [mul_assoc, orth (fun h => ht ⟨n,h⟩), mul_zero]
    simp_rw [hzero, tsum_zero]
  have onNat (n : ℕ) : f.val n ≠ 0 := by
    intro hn
    have hz := (prod n).1 hn
    have he : E n ≠ 0 := by
      intro h
      have he' : spike n = 0 := e.injective (by simpa [E] using h)
      have h1 := congrArg (fun g : S => g.val n) he'
      simpa [spike] using h1
    obtain ⟨y,hy⟩ : ∃ y : X, E n y ≠ 0 := by
      by_contra! h
      exact he (ContinuousMap.ext h)
    have hy1 := (idemp n y).resolve_left hy
    have hv := congrArg (fun q : C(X,ℝ) => q y) hz
    change (∑' j : ℕ, w j * E j y) * E n y = 0 at hv
    rw [tsum_eq_single n, hy1, mul_one, mul_one] at hv
    · exact (show 0 < w n by dsimp [w]; positivity).ne' hv
    · intro j hj
      have hjn : (j:ℝ) ≠ n := by exact_mod_cast hj
      have hj0 := orth hjn y
      simp [hy1] at hj0
      simp [hj0]
  obtain ⟨r,hr⟩ := f.property
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have hc := hr (n:ℝ) (by simpa using hn)
  have hd := (Set.countable_range (Nat.cast : ℕ → ℝ)).dense_compl ℝ
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff_nhds.mp (hd (n:ℝ)) _ (hc.eventually_ne (onNat n))
  exact ht (away t ht')
