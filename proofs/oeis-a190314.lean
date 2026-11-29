import OMAStatements.S_oeis_a190314
import Mathlib

open Finset Function

private lemma cyc {n : ℕ} (f : Fin n → Fin n) : (OMA.S_oeis_a190314.cycles f : ℝ) =
    ∑ m ∈ range n, ((univ.filter (fun x => minimalPeriod f x = m+1)).card : ℝ) / (m+1) := by
  classical
  let O : Fin n → Finset (Fin n) := fun x => univ.filter (fun y => ∃ k : ℕ, f^[k] x = y)
  let P := univ.filter (fun x => ∃ k : ℕ, 0 < k ∧ f^[k] x = x)
  have hc : OMA.S_oeis_a190314.cycles f = (P.image O).card := by
    unfold OMA.S_oeis_a190314.cycles; congr!
  have hP : ∀ x ∈ P, x ∈ periodicPts f := fun x hx => (mem_filter.1 hx).2
  have hcard : ∀ x ∈ periodicPts f, (O x).card = minimalPeriod f x := by
    intro x hx
    have : O x = (range (minimalPeriod f x)).image (fun i => f^[i] x) := by
      ext y
      simp only [O, mem_filter, mem_univ, true_and, mem_image, mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k % minimalPeriod f x, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx),
          iterate_mod_minimalPeriod_eq⟩
      · rintro ⟨i, _, h⟩; exact ⟨i, h⟩
    rw [this, card_image_of_injOn, card_range]
    rw [coe_range]; exact iterate_injOn_Iio_minimalPeriod
  have hle : ∀ x, minimalPeriod f x ≤ n := fun x => by
    have := card_le_card_of_injOn (fun i => f^[i] x) (s := range (minimalPeriod f x))
      (t := univ) (fun _ _ => mem_univ _) (by rw [coe_range]; exact iterate_injOn_Iio_minimalPeriod)
    simpa using this
  have key : ∑ x ∈ P, (1:ℝ) / minimalPeriod f x = ((P.image O).card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem O hx), card_eq_sum_ones,
      Nat.cast_sum]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    have hx' := hP x hx
    have hpos := minimalPeriod_pos_of_mem_periodicPts hx'
    have hmem : ∀ y ∈ O x, y ∈ P ∧ O y = O x ∧ minimalPeriod f y = minimalPeriod f x := by
      intro y hy
      obtain ⟨j, rfl⟩ := (mem_filter.1 hy).2
      refine ⟨mem_filter.2 ⟨mem_univ _, _, hpos,
        (isPeriodicPt_minimalPeriod f x).apply_iterate j⟩, ?_, minimalPeriod_apply_iterate hx' j⟩
      have e : (minimalPeriod f x - 1) * j + j = minimalPeriod f x * j := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      have hb : f^[(minimalPeriod f x - 1) * j] (f^[j] x) = x := by
        rw [← iterate_add_apply, e]; exact (isPeriodicPt_minimalPeriod f x).mul_const j
      ext z
      simp only [O, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k + j, iterate_add_apply f k j x⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k + (minimalPeriod f x - 1) * j, by rw [iterate_add_apply, hb]⟩
    have hfib : P.filter (fun y => O y = O x) = O x := by
      ext y
      rw [mem_filter]
      refine ⟨fun h => ?_, fun hy => ⟨(hmem y hy).1, (hmem y hy).2.1⟩⟩
      rw [← h.2]; exact mem_filter.2 ⟨mem_univ _, 0, rfl⟩
    have hs : ∑ y ∈ O x, (1:ℝ) / minimalPeriod f y = ∑ y ∈ O x, (1:ℝ) / minimalPeriod f x :=
      sum_congr rfl (fun y hy => by rw [(hmem y hy).2.2])
    rw [hfib, hs, sum_const, hcard x hx', nsmul_eq_mul, Nat.cast_one]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 hpos.ne')
  rw [hc, ← key]
  trans ∑ x, (1:ℝ) / minimalPeriod f x
  · refine sum_subset (subset_univ _) fun x _ hx => ?_
    have h0 : minimalPeriod f x = 0 := by
      by_contra h
      exact hx (mem_filter.2 ⟨mem_univ _, _, Nat.pos_of_ne_zero h, isPeriodicPt_minimalPeriod f x⟩)
    simp [h0]
  · have : ∀ x, (1:ℝ) / minimalPeriod f x =
        ∑ m ∈ range n, if minimalPeriod f x = m+1 then 1 / ((m:ℝ)+1) else 0 := by
      intro x
      rcases h : minimalPeriod f x with _ | q
      · simp
      · rw [sum_eq_single q, if_pos rfl, Nat.cast_add_one]
        · intro b _ hb; exact if_neg (by omega)
        · intro hq; exact absurd (mem_range.2 (by have := hle x; omega)) hq
    rw [sum_congr rfl (fun x _ => this x), sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]

private lemma cnt (n m : ℕ) :
    ∑ f : Fin n → Fin n, (univ.filter (fun x => minimalPeriod f x = m+1)).card
      = n.descFactorial (m+1) * n^(n-(m+1)) := by
  let T : Finset ((Fin n → Fin n) × (Fin (m+1) ↪ Fin n)) :=
    univ.filter (fun q => ∀ i, q.1 (q.2 i) = q.2 (i+1))
  let U : Finset ((Fin n → Fin n) × Fin n) := univ.filter (fun q => minimalPeriod q.1 q.2 = m+1)
  have h1 : U.card = ∑ f : Fin n → Fin n,
      (univ.filter (fun x => minimalPeriod f x = m+1)).card := by
    simp only [U, card_filter]; rw [Fintype.sum_prod_type]
  have h2 : T.card = ∑ e : Fin (m+1) ↪ Fin n, n^(n-(m+1)) := by
    have : T.card = ∑ e : Fin (m+1) ↪ Fin n, (Fintype.piFinset fun y =>
        univ.filter fun z => ∀ i, e i = y → z = e (i+1)).card := by
      simp only [T, card_filter]
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun e _ => ?_
      rw [← card_filter]
      congr 1; ext f
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h y i hi => hi ▸ h i, fun h i => h _ i rfl⟩
    rw [this]
    refine sum_congr rfl fun e _ => ?_
    have hy : ∀ y, (univ.filter fun z => ∀ i, e i = y → z = e (i+1)).card
        = if y ∈ univ.map e then 1 else n := by
      intro y
      split_ifs with h
      · obtain ⟨j, _, rfl⟩ := mem_map.1 h
        rw [card_eq_one]
        refine ⟨e (j+1), ?_⟩
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_singleton, e.injective.eq_iff]
        exact ⟨fun h => h j rfl, fun h i hi => by rw [hi]; exact h⟩
      · rw [filter_true_of_mem, card_univ, Fintype.card_fin]
        exact fun z _ i hi => absurd (mem_map.2 ⟨i, mem_univ _, hi⟩) h
    rw [Fintype.card_piFinset, prod_congr rfl (fun y _ => hy y), prod_ite, prod_const_one,
      one_mul, prod_const, filter_not, filter_mem_eq_inter, univ_inter, card_univ_diff, card_map,
      card_univ, Fintype.card_fin, Fintype.card_fin]
  have h3 : T.card = U.card := by
    have itr : ∀ q ∈ T, ∀ j : ℕ, q.1^[j] (q.2 0) = q.2 ⟨j % (m+1), Nat.mod_lt _ m.succ_pos⟩ := by
      intro q hq j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hs : (⟨j % (m+1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m+1)) + 1
            = ⟨(j+1) % (m+1), Nat.mod_lt _ m.succ_pos⟩ :=
          Fin.ext (by rw [Fin.val_add]; exact (Nat.add_mod j 1 (m+1)).symm)
        rw [iterate_succ_apply', ih, (mem_filter.1 hq).2, hs]
    refine card_bij (fun q _ => (q.1, q.2 0)) (fun q hq => ?_) (fun q hq r hr h => ?_) ?_
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show minimalPeriod q.1 (q.2 0) = m+1
      have hp : IsPeriodicPt q.1 (m+1) (q.2 0) :=
        (itr q hq (m+1)).trans (congrArg q.2 (Fin.ext (Nat.mod_self _)))
      refine Nat.dvd_antisymm hp.minimalPeriod_dvd ?_
      have h := (itr q hq (minimalPeriod q.1 (q.2 0))).symm.trans
        (isPeriodicPt_minimalPeriod q.1 (q.2 0))
      exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val (q.2.injective h))
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      refine Prod.ext e1 (DFunLike.ext _ _ fun i => ?_)
      have hi : (⟨i.val % (m+1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m+1)) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [← hi]
      exact (itr q hq i.val).symm.trans (by rw [e1, e2]; exact itr r hr i.val)
    · rintro ⟨f, x⟩ h
      have hp : minimalPeriod f x = m+1 := (mem_filter.1 h).2
      let e : Fin (m+1) ↪ Fin n := ⟨fun i => f^[i.val] x, fun i j hij =>
        Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
          (by rw [hp]; exact i.isLt) (by rw [hp]; exact j.isLt) hij)⟩
      refine ⟨(f, e), mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, rfl⟩
      show f (f^[i.val] x) = f^[(i+1).val] x
      have hv : (i+1).val = (i.val + 1) % (m+1) := by
        rw [Fin.val_add]; exact Nat.add_mod_mod _ _ _
      have := iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := i.val+1)
      rw [hp] at this
      rw [hv, this, iterate_succ_apply']
  rw [← h1, ← h3, h2, sum_const, card_univ, Fintype.card_embedding_eq, smul_eq_mul,
    Fintype.card_fin, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_oeis_a190314.main := by
  intro n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hI : ∀ m : ℕ, ∫ t in Set.Ioi (0:ℝ), t^m * Real.exp (-((n:ℝ)*t))
      = (1/(n:ℝ))^(m+1) * m.factorial := fun m => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m:ℝ)+1) (by positivity) hn'
    rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast] at h
    simpa only [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast] using h
  have e : Set.EqOn (fun t : ℝ => ((t+1)^n - 1) / (t * Real.exp ((n:ℝ)*t)))
      (fun t : ℝ => ∑ m ∈ range n, (n.choose (m+1) : ℝ) * (t^m * Real.exp (-((n:ℝ)*t))))
      (Set.Ioi 0) := by
    intro t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    have h : (t+1)^n - 1 = ∑ m ∈ range n, t^(m+1) * (n.choose (m+1) : ℝ) := by
      rw [add_pow, sum_range_succ']; simp
    simp only [h, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [Real.exp_neg, pow_succ, div_eq_mul_inv, mul_inv]
    linear_combination (t^m * (n.choose (m+1) : ℝ) * (Real.exp ((n:ℝ)*t))⁻¹) * (mul_inv_cancel₀ ht')
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, MeasureTheory.integral_finset_sum]
  swap
  · intro m _
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.of_integral_ne_zero
    rw [hI]; positivity
  simp only [MeasureTheory.integral_const_mul, hI]
  unfold OMA.S_oeis_a190314.a
  rw [Nat.cast_sum]
  simp only [cyc]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_div, ← Nat.cast_sum, cnt, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorial_succ]
  have hmn : n - (m+1) + (m+1) = n := by have := mem_range.1 hm; omega
  have hpow : (n:ℝ)^n = (n:ℝ)^(n-(m+1)) * (n:ℝ)^(m+1) := by rw [← pow_add, hmn]
  have hinv : (n:ℝ)^(m+1) * ((n:ℝ)^(m+1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [hpow, one_div, inv_pow]
  push_cast
  rw [div_eq_iff (by positivity : (m:ℝ)+1 ≠ 0)]
  linear_combination (-(((m:ℝ)+1) * (m.factorial : ℝ) * (n.choose (m+1) : ℝ)
    * (n:ℝ)^(n-(m+1)))) * hinv
