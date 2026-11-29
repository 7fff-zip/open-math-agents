import OMAStatements.S_mo_104224
import Mathlib

open Set OMA.S_mo_104224

private theorem R (x : Circle) : ∃ u : Circle, u ^ 2 = x := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  exact ⟨Circle.exp (t / 2), by rw [pow_two, ← Circle.exp_add]; ring_nf⟩

private theorem N (u : Circle) : (-u) ^ 2 = u ^ 2 := Circle.ext (by simp)

private theorem S (u v : Circle) : v ^ 2 = u ^ 2 ↔ v = u ∨ v = -u := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl); exacts [rfl, N _]⟩
  have := congrArg ((↑) : Circle → ℂ) h
  simp only [Circle.coe_pow] at this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
  exacts [.inl (Circle.ext h), .inr (Circle.ext (by simpa using h))]

private theorem C (u v : Circle) :
    dist u v ≤ dist (u ^ 2) (v ^ 2) / √2 ∨ dist u (-v) ≤ dist (u ^ 2) (v ^ 2) / √2 := by
  have hd (p q : Circle) : dist p q = ‖(p : ℂ) - q‖ := dist_eq_norm (p : ℂ) q
  have hab : ‖(u : ℂ) + v‖ ^ 2 + ‖(u : ℂ) - v‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℂ (u : ℂ) v
    rw [Circle.norm_coe, Circle.norm_coe] at h
    convert h using 1 <;> norm_num
  rw [hd u v, hd u (-v), hd (u ^ 2) (v ^ 2), Circle.coe_pow, Circle.coe_pow, Circle.coe_neg, sub_neg_eq_add,
    show (u : ℂ) ^ 2 - (v : ℂ) ^ 2 = (u - v) * (u + v) by ring, norm_mul]
  have hs : 0 < √2 := by positivity
  have ha := norm_nonneg ((u : ℂ) - v)
  have hb := norm_nonneg ((u : ℂ) + v)
  generalize ‖(u : ℂ) - v‖ = a at *
  generalize ‖(u : ℂ) + v‖ = b at *
  rcases le_total a b with h | h
  · exact .inl ((le_div_iff₀ hs).2 (by nlinarith [Real.sqrt_le_iff.2 ⟨hb, show 2 ≤ b ^ 2 by nlinarith⟩]))
  · exact .inr ((le_div_iff₀ hs).2 (by nlinarith [Real.sqrt_le_iff.2 ⟨ha, show 2 ≤ a ^ 2 by nlinarith⟩]))

private theorem D (x y u : Circle) (hu : u ∈ roots x) :
    ∃ v ∈ roots y, dist u v ≤ dist x y / √2 := by
  obtain ⟨v, hv⟩ := R y
  obtain ⟨v, rfl⟩ := R y
  obtain rfl : u ^ 2 = x := hu
  rcases C u v with h | h
  exacts [⟨v, rfl, h⟩, ⟨-v, N v, h⟩]

theorem OMA.solution : type_of% @OMA.S_mo_104224.main :=
  ⟨fun x => by
    obtain ⟨u, hu⟩ := R x
    exact ⟨u, ext fun v => by simpa [roots, ← hu] using S u v, (Circle.neg_ne_self u).symm⟩,
    isClosedMap_iff_upperHemicontinuous.mp (continuous_id.pow 2).isClosedMap, by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨u, hux, huU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds huU)
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun y hy => ?_⟩
    obtain ⟨v, hv, hd⟩ := D x y u hux
    refine ⟨v, hv, hball ?_⟩
    rw [Metric.mem_ball, dist_comm v u]
    exact (hd.trans (div_le_self dist_nonneg Real.one_lt_sqrt_two.le)).trans_lt (by simpa [dist_comm y x] using hy),
    fun x y => by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (D x y) ?_
    simpa only [dist_comm y x] using D y x, by
    rintro ⟨g, hg, hs⟩
    let f : Circle → Circle := fun u => g (u ^ 2) / u
    have hf : Continuous f := (hg.comp (continuous_id.pow 2)).div' continuous_id
    have hsign (u : Circle) : f u ∈ ({1, -1} : Set Circle) := by
      rcases (S u _).1 (hs (u ^ 2)) with h | h <;> simp [f, h, Circle.ext_iff]
    have heq : f (-1) = f 1 := by
      by_contra hne
      exact (isPreconnected_range hf).infinite_of_nontrivial
        ⟨_, ⟨-1, rfl⟩, _, ⟨1, rfl⟩, hne⟩ ((toFinite {(1 : Circle), -1}).subset (range_subset_iff.2 hsign))
    have hopp : f (-1) = -f 1 := Circle.ext (by simp [f, div_neg])
    exact Circle.neg_ne_self (f 1) (hopp.symm.trans heq)⟩
