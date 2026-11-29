import OMAStatements.S_mo_441501
import Mathlib

namespace OMA.P_mo_441501

open Set.powersetCard exteriorPower

/-- The standard basis vector. -/
noncomputable abbrev ee (n : ℕ) (t : Fin n) : Fin n → ℤ := Pi.basisFun ℤ (Fin n) t

/-- The transvection `x ↦ x + x_k e_j`. -/
noncomputable abbrev E {n : ℕ} (j k : Fin n) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  Matrix.toLin' (Matrix.transvection j k (1 : ℤ))

theorem E_apply {n : ℕ} (j k : Fin n) (x : Fin n → ℤ) : E j k x = x + Pi.single j (x k) := by
  funext t
  simp only [E, Matrix.toLin'_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases h : t = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem E_ee_ne {n : ℕ} (j k t : Fin n) (h : t ≠ k) : E j k (ee n t) = ee n t := by
  rw [E_apply]
  simp [ee, Pi.basisFun_apply, h]

theorem E_ee_k {n : ℕ} (j k : Fin n) : E j k (ee n k) = ee n k + ee n j := by
  rw [E_apply]
  simp [ee, Pi.basisFun_apply]

/-- The basis of `⋀^i ℤ^n`. -/
noncomputable abbrev B (n i : ℕ) : Module.Basis (Set.powersetCard (Fin n) i) ℤ (⋀[ℤ]^i (Fin n → ℤ)) :=
  (Pi.basisFun ℤ (Fin n)).exteriorPower i

theorem keyA {n i : ℕ} (j k : Fin n) (hjk : j ≠ k) (I J : Set.powersetCard (Fin n) i)
    (hkI : k ∈ I.val) (hjI : j ∉ I.val) (hJ : J.val = insert j (I.val.erase k))
    (H : ∀ t ∈ I.val, t ≠ k → (t < k ↔ t < j)) (x : ⋀[ℤ]^i (Fin n → ℤ)) :
    (B n i).repr (exteriorPower.map i (E j k) x - x) J = (B n i).repr x I := by
  have key : ((B n i).coord J) ∘ₗ (exteriorPower.map i (E j k) - LinearMap.id) =
      (B n i).coord I := by
    apply (B n i).ext
    intro K
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Module.Basis.coord_apply]
    rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
    have hR : (B n i).repr (ιMulti_family ℤ i (Pi.basisFun ℤ (Fin n)) K) I =
        if K = I then 1 else 0 := by
      split_ifs with h
      · subst h; exact exteriorPower.basis_repr_self ℤ i _ K
      · exact exteriorPower.basis_repr_ne ℤ i _ h
    rw [hR]
    by_cases hkK : k ∈ K.val
    · obtain ⟨p, hp⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem K k).mpr hkK
      have hcomp : (⇑(E j k) ∘ ⇑(Pi.basisFun ℤ (Fin n))) ∘ ⇑(ofFinEmbEquiv.symm K) =
          Function.update (⇑(Pi.basisFun ℤ (Fin n)) ∘ ⇑(ofFinEmbEquiv.symm K)) p
            (ee n k + ee n j) := by
        funext a
        by_cases ha : a = p
        · subst ha
          rw [Function.update_self]
          simp only [Function.comp_apply, hp]
          exact E_ee_k j k
        · rw [Function.update_of_ne ha]
          simp only [Function.comp_apply]
          apply E_ee_ne
          intro h
          apply ha
          exact (ofFinEmbEquiv.symm K).injective (h.trans hp.symm)
      have hsplit : ιMulti_family ℤ i (⇑(E j k) ∘ ⇑(Pi.basisFun ℤ (Fin n))) K -
          ιMulti_family ℤ i (⇑(Pi.basisFun ℤ (Fin n))) K =
          ιMulti ℤ i (Function.update (⇑(Pi.basisFun ℤ (Fin n)) ∘ ⇑(ofFinEmbEquiv.symm K)) p
            (ee n j)) := by
        simp only [exteriorPower.ιMulti_family]
        rw [hcomp, AlternatingMap.map_update_add]
        have : Function.update (⇑(Pi.basisFun ℤ (Fin n)) ∘ ⇑(ofFinEmbEquiv.symm K)) p (ee n k) =
            ⇑(Pi.basisFun ℤ (Fin n)) ∘ ⇑(ofFinEmbEquiv.symm K) := by
          rw [← hp]
          exact Function.update_eq_self _ _
        rw [this, add_sub_cancel_left]
      rw [hsplit]
      by_cases hjK : j ∈ K.val
      · obtain ⟨q, hq⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem K j).mpr hjK
        have hqp : q ≠ p := by
          intro h
          apply hjk
          rw [← hq, ← hp, h]
        rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := p) (j := q) ?_ hqp.symm]
        · have : K ≠ I := by
            intro h
            apply hjI
            rw [← h]
            exact hjK
          simp [this]
        · rw [Function.update_self, Function.update_of_ne hqp]
          simp [hq]
      · have hupd : Function.update (⇑(Pi.basisFun ℤ (Fin n)) ∘ ⇑(ofFinEmbEquiv.symm K)) p
            (ee n j) = ⇑(Pi.basisFun ℤ (Fin n)) ∘ Function.update (⇑(ofFinEmbEquiv.symm K)) p j := by
          rw [Function.comp_update]
        rw [hupd]
        by_cases hKI : K = I
        · subst hKI
          have hτ : Function.update (⇑(ofFinEmbEquiv.symm K)) p j = ⇑(ofFinEmbEquiv.symm J) := by
            rw [ofFinEmbEquiv_symm_apply J]
            apply Finset.orderEmbOfFin_unique
            · intro a
              rw [hJ]
              by_cases ha : a = p
              · subst ha
                rw [Function.update_self]
                exact Finset.mem_insert_self _ _
              · rw [Function.update_of_ne ha]
                apply Finset.mem_insert_of_mem
                rw [Finset.mem_erase]
                refine ⟨?_, ?_⟩
                · intro h
                  apply ha
                  exact (ofFinEmbEquiv.symm K).injective (h.trans hp.symm)
                · exact (mem_range_ofFinEmbEquiv_symm_iff_mem K _).mp ⟨a, rfl⟩
            · intro a b hab
              have hmem : ∀ c, (ofFinEmbEquiv.symm K) c ∈ K.val := fun c =>
                (mem_range_ofFinEmbEquiv_symm_iff_mem K _).mp ⟨c, rfl⟩
              have hnek : ∀ c, c ≠ p → (ofFinEmbEquiv.symm K) c ≠ k := fun c hc h =>
                hc ((ofFinEmbEquiv.symm K).injective (h.trans hp.symm))
              by_cases ha : a = p
              · subst ha
                have hb : b ≠ a := ne_of_gt hab
                rw [Function.update_self, Function.update_of_ne hb]
                have hkb : k < (ofFinEmbEquiv.symm K) b := by
                  rw [← hp]
                  exact (ofFinEmbEquiv.symm K).strictMono hab
                have hiff := H _ (hmem b) (hnek b hb)
                have h1 : ¬ (ofFinEmbEquiv.symm K) b < j := fun h =>
                  absurd (hiff.mpr h) (not_lt.mpr hkb.le)
                have hne : (ofFinEmbEquiv.symm K) b ≠ j := fun h => hjI (h ▸ hmem b)
                exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hne)
              · by_cases hb : b = p
                · subst hb
                  rw [Function.update_of_ne ha, Function.update_self]
                  have hak : (ofFinEmbEquiv.symm K) a < k := by
                    rw [← hp]
                    exact (ofFinEmbEquiv.symm K).strictMono hab
                  exact (H _ (hmem a) (hnek a ha)).mp hak
                · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                  exact (ofFinEmbEquiv.symm K).strictMono hab
          rw [hτ, if_pos rfl]
          exact exteriorPower.basis_repr_self ℤ i _ J
        · rw [if_neg hKI, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
          obtain ⟨u, huI, huK⟩ := (exists_mem_notMem_iff_ne I K).mp (Ne.symm hKI)
          have huk : u ≠ k := by
            rintro rfl
            exact huK hkK
          have huj : u ≠ j := by
            rintro rfl
            exact hjI huI
          have huJ : u ∈ J.val := by
            rw [hJ]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huk, huI⟩)
          obtain ⟨c0, hc0⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J u).mpr huJ
          apply Matrix.det_eq_zero_of_column_eq_zero c0
          intro a
          rw [Matrix.of_apply, hc0]
          by_cases ha : a = p
          · subst ha
            simp [Function.update_self, huj]
          · rw [Function.comp_apply, Function.update_of_ne ha]
            have hmem : (ofFinEmbEquiv.symm K) a ∈ K.val :=
              (mem_range_ofFinEmbEquiv_symm_iff_mem K _).mp ⟨a, rfl⟩
            have hne : (ofFinEmbEquiv.symm K) a ≠ u := by
              intro h
              rw [h] at hmem
              exact huK hmem
            simp [Ne.symm hne]
    · have hsame : ιMulti_family ℤ i (⇑(E j k) ∘ ⇑(Pi.basisFun ℤ (Fin n))) K =
          ιMulti_family ℤ i (⇑(Pi.basisFun ℤ (Fin n))) K := by
        simp only [exteriorPower.ιMulti_family]
        congr 1
        funext a
        simp only [Function.comp_apply]
        apply E_ee_ne
        intro h
        apply hkK
        rw [← h]
        exact (mem_range_ofFinEmbEquiv_symm_iff_mem K _).mp ⟨a, rfl⟩
      have : K ≠ I := by
        intro h
        apply hkK
        rw [h]
        exact hkI
      rw [hsame, sub_self, map_zero, Finsupp.zero_apply, if_neg this]
  exact LinearMap.congr_fun key x

theorem exists_pair {n i : ℕ} (I : Set.powersetCard (Fin n) i) (hi : 0 < i) (hin : i < n) :
    ∃ j k : Fin n, j ≠ k ∧ k ∈ I.val ∧ j ∉ I.val ∧ ∀ t ∈ I.val, t ≠ k → (t < k ↔ t < j) := by
  have hcard : I.val.card = i := I.prop
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I.val := by
    by_contra h
    push Not at h
    have h1 : I.val = Finset.univ := Finset.eq_univ_of_forall h
    have h2 := congrArg Finset.card h1
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hne : I.val.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hU : (I.val.filter (fun t => j < t)).Nonempty
  · have hkmem := Finset.min'_mem _ hU
    rw [Finset.mem_filter] at hkmem
    refine ⟨j, (I.val.filter (fun t => j < t)).min' hU, ne_of_lt hkmem.2, hkmem.1, hj, ?_⟩
    intro t ht _
    constructor
    · intro htk'
      by_contra hjt
      push Not at hjt
      have hjt' : j < t := lt_of_le_of_ne hjt (fun h => hj (h ▸ ht))
      have := Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, hjt'⟩)
      exact absurd htk' (not_lt.mpr this)
    · intro htj
      exact lt_trans htj hkmem.2
  · refine ⟨j, I.val.max' hne, ?_, Finset.max'_mem _ _, hj, ?_⟩
    · intro h
      exact hj (h ▸ Finset.max'_mem _ _)
    · intro t ht htk
      have h1 : t < I.val.max' hne := lt_of_le_of_ne (Finset.le_max' _ t ht) htk
      have h2 : t < j := by
        by_contra h
        push Not at h
        have : j < t := lt_of_le_of_ne h (fun e => hj (e ▸ ht))
        exact hU ⟨t, Finset.mem_filter.mpr ⟨ht, this⟩⟩
      exact ⟨fun _ => h2, fun _ => h1⟩

open scoped TensorProduct in
/-- Coordinates on `⋀^i ℤ^n ⊗ ℤ/m`. -/
noncomputable def Φ (n i m : ℕ) :=
  (TensorProduct.congr (B n i).repr (LinearEquiv.refl ℤ (ZMod m))).trans
    (TensorProduct.finsuppScalarLeft ℤ (ZMod m) _)

open scoped TensorProduct in
theorem Φ_tmul {n i m : ℕ} (x : ⋀[ℤ]^i (Fin n → ℤ)) (t : ZMod m)
    (I : Set.powersetCard (Fin n) i) : Φ n i m (x ⊗ₜ t) I = (B n i).repr x I • t := by
  rw [Φ, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.finsuppScalarLeft_apply_tmul_apply]

open scoped TensorProduct in
theorem keyB {n i m : ℕ} (j k : Fin n) (hjk : j ≠ k) (I J : Set.powersetCard (Fin n) i)
    (hkI : k ∈ I.val) (hjI : j ∉ I.val) (hJ : J.val = insert j (I.val.erase k))
    (H : ∀ t ∈ I.val, t ≠ k → (t < k ↔ t < j)) (v : ⋀[ℤ]^i (Fin n → ℤ) ⊗[ℤ] ZMod m) :
    Φ n i m (TensorProduct.map (exteriorPower.map i (E j k)) LinearMap.id v - v) J =
      Φ n i m v I := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x t =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.sub_tmul, Φ_tmul, Φ_tmul,
      keyA j k hjk I J hkI hjI hJ H]
  | add x y hx hy =>
    simp only [map_add, map_sub, Finsupp.add_apply, Finsupp.coe_sub, Pi.sub_apply] at hx hy ⊢
    rw [← hx, ← hy]
    abel

end OMA.P_mo_441501

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441501.main) := by
  rintro ⟨n, i, m, _, hi0, hin, _, v, hv, hinv⟩
  apply hv
  have h0 : OMA.P_mo_441501.Φ n i m v = 0 := by
    ext I
    obtain ⟨j, k, hjk, hkI, hjI, H⟩ := OMA.P_mo_441501.exists_pair I hi0 hin
    have hJcard : (insert j (I.val.erase k)).card = i := by
      have hj' : j ∉ I.val.erase k := fun h => hjI (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hkI]
      have : I.val.card = i := I.prop
      omega
    let J : Set.powersetCard (Fin n) i := ⟨insert j (I.val.erase k), hJcard⟩
    have hg := hinv ⟨Matrix.transvection j k 1, Matrix.det_transvection_of_ne j k hjk 1⟩
    have key := OMA.P_mo_441501.keyB (m := m) j k hjk I J hkI hjI rfl H v
    rw [Finsupp.zero_apply, ← key]
    have hact : TensorProduct.map (exteriorPower.map i (OMA.P_mo_441501.E j k)) LinearMap.id v
        = v := hg
    rw [hact, sub_self, map_zero, Finsupp.zero_apply]
  exact (OMA.P_mo_441501.Φ n i m).map_eq_zero_iff.mp h0
