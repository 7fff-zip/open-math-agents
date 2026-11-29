import OMAStatements.S_mo_8184


namespace OMA.P_mo_8184

open Polynomial OMA.S_mo_8184

theorem core (α β : ℂ) (hα : IsAlgebraic ℚ α) (N : IntermediateField ℚ ℂ)
    (hNα : ∀ z : ℂ, aeval z (minpoly ℚ α) = 0 → z ∈ N)
    (hNβ : ∀ z : ℂ, aeval z (minpoly ℚ β) = 0 → z ∈ N)
    (K : Subfield ℂ) (hβ : β ∈ Subring.closure ((K : Set ℂ) ∪ {α})) :
    β ∈ Subring.closure (((K ⊓ N.toSubfield : Subfield ℂ) : Set ℂ) ∪ {α}) := by
  classical
  have hαK : IsIntegral K α := hα.isIntegral.tower_top
  set f := minpoly K α with hf
  have hfm : f.Monic := minpoly.monic hαK
  have hβ' : β ∈ Algebra.adjoin K ({α} : Set ℂ) := by
    have h := Algebra.adjoin_eq_ring_closure (R := K) ({α} : Set ℂ)
    have hr : Set.range (algebraMap K ℂ) = (K : Set ℂ) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hr] at h
    rw [← Subalgebra.mem_toSubring, h]
    exact hβ
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ'
  obtain ⟨g0, hg0⟩ := hβ'
  set g := g0 %ₘ f with hg
  have hgβ : aeval α g = β := by
    rw [hg, aeval_modByMonic_eq_self_of_root (minpoly.aeval K α)]
    exact hg0
  have hgdeg : g.degree < f.degree := degree_modByMonic_lt _ hfm
  set S : Finset ℂ := (f.map (algebraMap K ℂ)).roots.toFinset with hS
  have hsep : (f.map (algebraMap K ℂ)).Separable := (minpoly.irreducible hαK).separable.map
  have hScard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hSroot : ∀ z ∈ S, aeval z f = 0 := by
    intro z hz
    have h := Multiset.mem_toFinset.mp hz
    rw [mem_roots (Polynomial.map_ne_zero hfm.ne_zero), IsRoot, eval_map_algebraMap] at h
    exact h
  have hSN : ∀ z ∈ S, z ∈ N := by
    intro z hz
    apply hNα
    obtain ⟨q, hq⟩ := minpoly.dvd_map_of_isScalarTower ℚ K α
    have h : aeval z ((minpoly ℚ α).map (algebraMap ℚ K)) = 0 := by
      rw [hq, map_mul, hSroot z hz, zero_mul]
    rwa [aeval_map_algebraMap] at h
  have hgN : ∀ z ∈ S, aeval z g ∈ N := by
    intro z hz
    apply hNβ
    have hq0 : aeval α (((minpoly ℚ β).map (algebraMap ℚ K)).comp g) = 0 := by
      rw [aeval_comp, hgβ, aeval_map_algebraMap, minpoly.aeval]
    obtain ⟨c, hc⟩ := minpoly.dvd K α hq0
    have h : aeval z (((minpoly ℚ β).map (algebraMap ℚ K)).comp g) = 0 := by
      rw [hc, map_mul, hSroot z hz, zero_mul]
    rwa [aeval_comp, aeval_map_algebraMap] at h
  let SN : Finset N := S.subtype (· ∈ N)
  have hSNcard : SN.card = S.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hSN]
  let r : N → N := fun z => if h : aeval (z : ℂ) g ∈ N then ⟨_, h⟩ else 0
  let hN : N[X] := Lagrange.interpolate SN (fun z => z) r
  have hinj : Set.InjOn (fun z : N => z) ↑SN := fun a _ b _ h => h
  have hGP : g.map (algebraMap K ℂ) = hN.map (algebraMap N ℂ) := by
    apply eq_of_degree_sub_lt_of_eval_finset_eq S
    · calc (g.map (algebraMap K ℂ) - hN.map (algebraMap N ℂ)).degree
          ≤ max (g.map (algebraMap K ℂ)).degree (hN.map (algebraMap N ℂ)).degree :=
            degree_sub_le _ _
        _ < S.card := by
          rw [max_lt_iff]
          constructor
          · rw [degree_map]
            calc g.degree < f.degree := hgdeg
              _ = f.natDegree := degree_eq_natDegree hfm.ne_zero
              _ = S.card := by rw [hScard]
          · rw [degree_map, ← hSNcard]
            exact Lagrange.degree_interpolate_lt r hinj
    · intro z hz
      have hzN := hSN z hz
      have hmem : (⟨z, hzN⟩ : N) ∈ SN := Finset.mem_subtype.mpr hz
      have hev := Lagrange.eval_interpolate_at_node r hinj hmem
      rw [eval_map_algebraMap]
      conv_rhs => rw [show z = algebraMap N ℂ ⟨z, hzN⟩ from rfl, eval_map, eval₂_at_apply]
      rw [hev]
      simp only [r, dif_pos (hgN z hz)]
      rfl
  have hcoeff : ∀ n, ((g.coeff n : K) : ℂ) ∈ (K ⊓ N.toSubfield) := by
    intro n
    rw [Subfield.mem_inf]
    refine ⟨(g.coeff n).2, ?_⟩
    have h := congrArg (fun p => p.coeff n) hGP
    simp only [coeff_map] at h
    rw [IntermediateField.mem_toSubfield,
      show ((g.coeff n : K) : ℂ) = algebraMap K ℂ (g.coeff n) from rfl, h]
    exact (hN.coeff n).2
  rw [← hgβ, aeval_eq_sum_range]
  apply Subring.sum_mem
  intro n _
  rw [Algebra.smul_def]
  have hαm : α ∈ Subring.closure (((K ⊓ N.toSubfield : Subfield ℂ) : Set ℂ) ∪ {α}) :=
    Subring.subset_closure (Set.mem_union_right _ rfl)
  have hcm : algebraMap K ℂ (g.coeff n) ∈
      Subring.closure (((K ⊓ N.toSubfield : Subfield ℂ) : Set ℂ) ∪ {α}) :=
    Subring.subset_closure (Set.mem_union_left _ (hcoeff n))
  exact mul_mem hcm (pow_mem hαm n)

theorem le_normalClos (α β : ℂ) (hα : IsAlgebraic ℚ α) (K : Subfield ℂ)
    (hK : IsMinJoin α β K) : K ≤ (normalClos α β).toSubfield := by
  have hNα : ∀ z : ℂ, aeval z (minpoly ℚ α) = 0 → z ∈ normalClos α β :=
    fun z hz => IntermediateField.subset_adjoin _ _ (Or.inl hz)
  have hNβ : ∀ z : ℂ, aeval z (minpoly ℚ β) = 0 → z ∈ normalClos α β :=
    fun z hz => IntermediateField.subset_adjoin _ _ (Or.inr hz)
  have hL : IsJoin α β (K ⊓ (normalClos α β).toSubfield) :=
    ⟨core α β hα _ hNα hNβ K hK.1.1, fun h => hK.1.2 (Subfield.mem_inf.mp h).1⟩
  have h := hK.2 _ hL inf_le_left
  rw [← h]
  exact inf_le_right

theorem key (α β : ℂ) (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    (∀ K : Subfield ℂ, IsMinJoin α β K → (K : Set ℂ) ⊆ (normalClos α β : Set ℂ)) ∧
    {K : Subfield ℂ | IsMinJoin α β K}.Finite := by
  refine ⟨fun K hK x hx => le_normalClos α β hα K hK hx, ?_⟩
  set N := normalClos α β with hNdef
  have hαi := hα.isIntegral
  have hβi := hβ.isIntegral
  have hfinS : {z : ℂ | aeval z (minpoly ℚ α) = 0 ∨ aeval z (minpoly ℚ β) = 0}.Finite := by
    refine ((rootSet_finite (minpoly ℚ α) ℂ).union (rootSet_finite (minpoly ℚ β) ℂ)).subset ?_
    rintro z (hz | hz)
    · exact Or.inl ((mem_rootSet).mpr ⟨minpoly.ne_zero hαi, hz⟩)
    · exact Or.inr ((mem_rootSet).mpr ⟨minpoly.ne_zero hβi, hz⟩)
  haveI := hfinS.to_subtype
  have hfd : FiniteDimensional ℚ N := by
    rw [hNdef]
    apply IntermediateField.finiteDimensional_adjoin
    rintro x (hx | hx)
    · exact (show IsAlgebraic ℚ x from ⟨minpoly ℚ α, minpoly.ne_zero hαi, hx⟩).isIntegral
    · exact (show IsAlgebraic ℚ x from ⟨minpoly ℚ β, minpoly.ne_zero hβi, hx⟩).isIntegral
  haveI : Finite (IntermediateField ℚ N) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ N
      (Field.exists_primitive_element ℚ N)
  refine (Set.finite_range
    (fun E : IntermediateField ℚ N => (IntermediateField.lift E).toSubfield)).subset ?_
  intro K hK
  have hle := le_normalClos α β hα K hK
  let K' : IntermediateField ℚ ℂ := K.toIntermediateField (fun x => by
    rw [eq_ratCast (algebraMap ℚ ℂ) x]
    exact SubfieldClass.ratCast_mem K x)
  have hK'N : K' ≤ N := fun x hx => hle hx
  refine ⟨IntermediateField.restrict hK'N, ?_⟩
  simp only [IntermediateField.lift_restrict]
  rfl

end OMA.P_mo_8184

theorem OMA.solution : type_of% @OMA.S_mo_8184.main := by
  intro α β hα hβ
  exact OMA.P_mo_8184.key α β hα hβ
