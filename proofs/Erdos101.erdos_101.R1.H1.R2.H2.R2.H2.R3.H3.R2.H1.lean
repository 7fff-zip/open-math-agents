import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H3.R2
-- Credit: @joffewilliam
-- A singular sample has a row in the span of earlier rows; average over the other coordinates.

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2.H1 := by
  intro ι _ _ _ W v δ hδ hcount
  rcases Nat.eq_zero_or_pos W.card with hn0 | hn
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h (Classical.arbitrary ι))
    · rw [hn0]
      simp
  set m := Fintype.card ι with hm
  have hm0 : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  let e : ι ≃ Fin m := Fintype.equivFin ι
  have dep : ∀ x : ι → ℝ², ¬ LinearIndependent ℝ (fun i => v (x i)) →
      ∃ k, v (x k) ∈ Submodule.span ℝ ((fun j => v (x j)) '' {j | e j < e k}) := by
    intro x hx
    by_contra hcon
    apply hx
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    obtain ⟨i0, hi0⟩ := not_forall.1 hne
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i => g i ≠ 0) e ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩⟩
    have hgk : g k ≠ 0 := (Finset.mem_filter.1 hk).2
    apply hcon
    refine ⟨k, ?_⟩
    have hsum : g k • v (x k) = - ∑ j ∈ Finset.univ.erase k, g j • v (x j) := by
      rw [eq_neg_iff_add_eq_zero,
        Finset.add_sum_erase _ (fun j => g j • v (x j)) (Finset.mem_univ k)]
      exact hg
    have hmem : g k • v (x k)
        ∈ Submodule.span ℝ ((fun j => v (x j)) '' {j | e j < e k}) := by
      rw [hsum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      by_cases h0 : g j = 0
      · rw [h0, zero_smul]
        exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
      have hle := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
      exact lt_of_le_of_ne hle (fun h => (Finset.mem_erase.1 hj).1 (e.injective h))
    have h2 := Submodule.smul_mem _ (g k)⁻¹ hmem
    rwa [inv_smul_smul₀ hgk] at h2
  set T := Finset.univ.filter (fun x : ι → ↥W =>
    Function.Injective x ∧ (Matrix.of (fun i j => v (x i) j)).det = 0) with hT
  set Bk : ι → Finset (ι → ↥W) := fun k => Finset.univ.filter (fun x : ι → ↥W =>
    v (x k).1 ∈ Submodule.span ℝ ((fun j => v (x j).1) '' {j | e j < e k})) with hBk
  have hcover : T ⊆ Finset.univ.biUnion Bk := by
    intro x hx
    have hdet := (Finset.mem_filter.1 hx).2.2
    have hli : ¬ LinearIndependent ℝ (fun i => v (x i).1) := by
      intro h
      have hu : IsUnit (Matrix.of (fun i j => v (x i).1 j)) :=
        Matrix.linearIndependent_rows_iff_isUnit.1 h
      have := (Matrix.isUnit_iff_isUnit_det _).1 hu
      exact this.ne_zero hdet
    obtain ⟨k, hk⟩ := dep (fun i => (x i).1) hli
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  have hsumB : δ * (W.card : ℝ) ^ m ≤ ∑ k : ι, ((Bk k).card : ℝ) := by
    have h1 : T.card ≤ ∑ k : ι, (Bk k).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact hcount.trans (by exact_mod_cast h1)
  obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset ι),
      δ * (W.card : ℝ) ^ m / m ≤ ((Bk k).card : ℝ) := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_const, Finset.card_univ, ← hm, nsmul_eq_mul, mul_div_cancel₀ _ hmR.ne']
    exact hsumB
  let P : ({j : ι // j ≠ k} → ↥W) → Submodule ℝ (ι → ℝ) := fun y =>
    Submodule.span ℝ (Set.range (fun j : {j : {j : ι // j ≠ k} // e j.1 < e k} => v (y j.1).1))
  let F : ({j : ι // j ≠ k} → ↥W) → Finset ↥W := fun y =>
    Finset.univ.filter (fun p : ↥W => v p.1 ∈ P y)
  have hBF : (Bk k).card ≤ ∑ y, (F y).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x => (⟨fun j => x j.1, x k⟩ : Σ _ : ({j : ι // j ≠ k} → ↥W), ↥W)) ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      refine Submodule.span_mono ?_ hx'
      rintro _ ⟨j, hj, rfl⟩
      have hjk : j ≠ k := by
        intro h
        rw [h] at hj
        exact lt_irrefl (e k) hj
      exact ⟨⟨⟨j, hjk⟩, hj⟩, rfl⟩
    · intro x _ x' _ h
      funext j
      by_cases hj : j = k
      · subst hj
        exact congrArg Sigma.snd h
      · exact congrFun (congrArg Sigma.fst h) ⟨j, hj⟩
  have hcardy : Fintype.card ({j : ι // j ≠ k} → ↥W) = W.card ^ (m - 1) := by
    have h1 : Fintype.card {j : ι // j ≠ k} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [Fintype.card_fun, h1, Fintype.card_coe]
  have hne : Nonempty ({j : ι // j ≠ k} → ↥W) := by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 hn
    exact ⟨fun _ => ⟨p, hp⟩⟩
  obtain ⟨y, _, hy⟩ : ∃ y ∈ (Finset.univ : Finset ({j : ι // j ≠ k} → ↥W)),
      δ / m * (W.card : ℝ) ≤ ((F y).card : ℝ) := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_const, Finset.card_univ, hcardy, nsmul_eq_mul]
    have hpow : (W.card : ℝ) ^ m = (W.card : ℝ) ^ (m - 1) * (W.card : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm0]
    have e1 : ((W.card ^ (m - 1) : ℕ) : ℝ) * (δ / m * (W.card : ℝ))
        = δ * (W.card : ℝ) ^ m / m := by
      rw [hpow]
      push_cast
      ring
    rw [e1]
    exact hk.trans (by exact_mod_cast hBF)
  have hfr : Module.finrank ℝ (P y) < m := by
    have h1 : Module.finrank ℝ (P y)
        ≤ Fintype.card {j : {j : ι // j ≠ k} // e j.1 < e k} :=
      finrank_range_le_card _
    have h2 : Fintype.card {j : {j : ι // j ≠ k} // e j.1 < e k} < Fintype.card ι := by
      refine Fintype.card_lt_of_injective_of_notMem (fun j => j.1.1) ?_ (b := k) ?_
      · intro a b h
        exact Subtype.ext (Subtype.ext h)
      · rintro ⟨j, hj⟩
        exact j.1.2 hj
    omega
  have htop : P y < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at hfr
    omega
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top (P y) htop
  set a : ι → ℝ := fun i => φ (fun j => if i = j then 1 else 0) with ha
  have happ : ∀ w : ι → ℝ, φ w = ∑ j, a j * w j := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ φ w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨a, ?_, ?_⟩
  · intro h
    apply hφ
    refine LinearMap.ext fun w => ?_
    rw [happ w, h]
    simp
  · refine hy.trans ?_
    have hsub : (F y).map (Function.Embedding.subtype _)
        ⊆ W.filter (fun p => ∑ j, a j * v p j = 0) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      refine Finset.mem_filter.2 ⟨q.2, ?_⟩
      have h0 : φ (v q.1) = 0 := hker (Finset.mem_filter.1 hq).2
      rw [happ] at h0
      exact h0
    have := Finset.card_le_card hsub
    rw [Finset.card_map] at this
    exact_mod_cast this
