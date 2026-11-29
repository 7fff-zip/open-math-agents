
import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1



open Set Topology Filter TopologicalSpace

open scoped Manifold Classical



noncomputable section



private theorem basedBall {G : Type} [Group G] [TopologicalSpace G]

    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] :

    ∃ B : Set G, IsOpen B ∧ (1 : G) ∈ B ∧ ContractibleSpace B := by

  let e := chartAt (EuclideanSpace ℝ (Fin d)) (1 : G)

  have h1 : (1 : G) ∈ e.source := mem_chart_source _ _

  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp e.open_target (e 1) (e.map_source h1)

  let D := Metric.ball (e 1) r

  have hd : e 1 ∈ D := Metric.mem_ball_self hr

  let i : D ≃ₜ (e.symm '' D) := e.symm.homeomorphOfImageSubsetSource hsub rfl

  exact ⟨_, e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub,

    ⟨e 1, hd, e.left_inv h1⟩, i.contractibleSpace_iff.mp

      ((convex_ball _ _).contractibleSpace ⟨_, hd⟩)⟩



private theorem stageCover {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

    (K : Subgroup H) [K.Normal] (M : OpenNormalSubgroup K)

    (N : Subgroup H) [N.Normal] (hN : N = M.toOpenSubgroup.toSubgroup.map K.subtype) :

    ∃ p : (H ⧸ N) →* (H ⧸ K), IsCoveringMap p ∧

      ∀ x : H, p (QuotientGroup.mk x) = QuotientGroup.mk x := by

  have hle : N ≤ K := hN ▸ Subgroup.map_subtype_le _

  let p := QuotientGroup.lift N (QuotientGroup.mk' K) (by simpa using hle)

  have hp (x : H) : p (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

  have hquot : Topology.IsQuotientMap p :=

    (QuotientGroup.isQuotientMap_mk N).of_comp_isQuotientMap (QuotientGroup.isQuotientMap_mk K)

  obtain ⟨T, hT, hTM⟩ := isOpen_induced_iff.mp M.isOpen

  let q : H → H ⧸ N := QuotientGroup.mk

  have hset : (fun z : p.ker => (z : H ⧸ N)) ⁻¹' (q '' T) = {1} := by

    ext z

    constructor

    · rintro ⟨x, hx, he⟩

      have hxK : x ∈ K := (QuotientGroup.eq_one_iff x).mp (by

        rw [← hp]

        exact (congrArg p he).trans z.property)

      have hxM : (⟨x, hxK⟩ : K) ∈ M := by

        change (⟨x, hxK⟩ : K) ∈ (M.toOpenSubgroup : Set K)

        rw [← hTM]

        exact hx

      have hxN : x ∈ N := hN ▸ ⟨⟨x, hxK⟩, hxM, rfl⟩

      exact Subtype.ext (he.symm.trans ((QuotientGroup.eq_one_iff x).mpr hxN))

    · rintro rfl

      exact ⟨1, show (1 : K) ∈ ((↑) : K → H) ⁻¹' T by rw [hTM]; exact M.one_mem, rfl⟩

  have hopen : IsOpen ({1} : Set p.ker) := hset ▸

    (QuotientGroup.isOpenMap_coe (N := N) T hT).preimage continuous_subtype_val

  letI : DiscreteTopology p.ker := discreteTopology_of_isOpen_singleton_one hopen

  exact ⟨p, (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom

    (isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap, hp⟩



theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1.H3 := by

  intro n d H _ _ _ _ _ _ K _ hcomp htd hpres

  obtain ⟨P⟩ := hpres

  letI := P.topologicalSpace

  letI := P.group

  letI := P.chartedSpace

  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) (H ⧸ K) :=

    P.equiv.toHomeomorph.symm.chartedSpace

  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcomp

  letI : TotallyDisconnectedSpace K := htd

  letI : LocallyPathConnectedSpace H := ChartedSpace.locallyPathConnectedSpace

    (EuclideanSpace ℝ (Fin n)) H

  have hconj (k : K) (g : H) : g * (k : H) * g⁻¹ = k := by

    let f (x : H) : K := ⟨x * k * x⁻¹, Subgroup.Normal.conj_mem inferInstance _ k.property _⟩

    have hf : Continuous f := by unfold f; fun_prop

    simpa [f] using congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous f hf g 1)

  obtain ⟨B, hoB, h1B, hctr⟩ := basedBall (G := H ⧸ K) d

  letI : ContractibleSpace B := hctr

  letI : LocallyPathConnectedSpace (H ⧸ K) := ChartedSpace.locallyPathConnectedSpace

    (EuclideanSpace ℝ (Fin d)) (H ⧸ K)

  letI : LocallyPathConnectedSpace B := hoB.locallyPathConnectedSpace

  let π : H → H ⧸ K := QuotientGroup.mk

  obtain ⟨V, hVB, hoV, h1V, hcV⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp

    (inferInstance : LocallyConnectedSpace H) 1 (π ⁻¹' B)

    ((hoB.preimage QuotientGroup.continuous_mk).mem_nhds h1B)

  letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hcV.isPreconnected

  let j (v : V) : B := ⟨π v, hVB v.property⟩

  have hj : Continuous j := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

  have hiso : ((↑) : K → H) ⁻¹' V = {1} := by

    ext k

    constructor

    · intro hk

      by_contra hne

      obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one

        (isClosed_singleton : IsClosed ({k} : Set K)).isOpen_compl (by simpa [eq_comm] using hne)

      let N := M.toOpenSubgroup.toSubgroup.map K.subtype

      letI : N.Normal := ⟨fun x hx g => by

        obtain ⟨t, ht, rfl⟩ := hx

        change g * (t : H) * g⁻¹ ∈ N

        rw [hconj]

        exact ⟨t, ht, rfl⟩⟩

      obtain ⟨p, cov, hp⟩ := stageCover K M N rfl

      obtain ⟨s, ⟨hs1, hs⟩, _⟩ := cov.existsUnique_continuousMap_lifts

        (⟨Subtype.val, continuous_subtype_val⟩ : C(B, H ⧸ K)) ⟨1, h1B⟩ 1 (map_one p)

      let q (v : V) : H ⧸ N := QuotientGroup.mk (v : H)

      have eq := cov.eq_of_comp_eq (g₁ := q) (g₂ := s ∘ j)

        (QuotientGroup.continuous_mk.comp continuous_subtype_val) (s.continuous.comp hj)

        (funext fun v => (hp v).trans (congrFun hs (j v)).symm)

        (⟨1, h1V⟩ : V) hs1.symm

      have hjk : j (⟨k, hk⟩ : V) = ⟨1, h1B⟩ :=

        Subtype.ext ((QuotientGroup.eq_one_iff (k : H)).mpr k.property)

      have hq : q ⟨k, hk⟩ = 1 := (congrFun eq ⟨k, hk⟩).trans ((congrArg s hjk).trans hs1)

      obtain ⟨t, ht, he⟩ := (show (k : H) ∈ N from (QuotientGroup.eq_one_iff _).mp hq)

      exact hM (show k ∈ M from (Subtype.ext he : t = k) ▸ ht) rfl

    · rintro rfl

      exact h1V

  letI : DiscreteTopology K := discreteTopology_of_isOpen_singleton_one

    (hiso ▸ hoV.preimage continuous_subtype_val)

  exact finite_of_compact_of_discrete

