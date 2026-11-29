-- Port: perfect-matching transport, adapted from scratch work for the even-order Alspach variant
import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1

/-! Any two perfect matchings of the complete graph are conjugate by a vertex permutation; the
induced isomorphism of the complements transports cycle decompositions, keeping lengths. -/

namespace OMA.AlspachPMTransport

open SimpleGraph AlspachConjecture

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Transport of a cycle along a graph isomorphism. -/
def moveC {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom,
    (Walk.isCycle_map_iff_of_injective f.injective).mpr c.isCycle⟩

lemma moveC_length {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (c : Cycle G) :
    (moveC f c).length = c.length := by
  show (c.walk.map f.toHom).length = c.walk.length
  simp

lemma moveC_mem {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (c : Cycle G)
    (e : Sym2 V) : Sym2.map f e ∈ (moveC f c).edges ↔ e ∈ c.edges := by
  simp only [moveC, SimpleGraph.Cycle.edges, Walk.edges_map]
  exact List.mem_map_of_injective (Sym2.map.injective f.injective)

lemma decomp_map {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G ≃g H) (C : Multiset (Cycle G))
    (hC : IsCycleDecomposition G C) : IsCycleDecomposition H (C.map (moveC f)) := by
  classical
  unfold IsCycleDecomposition at hC ⊢
  intro e he
  set e0 : Sym2 V := Sym2.map f.symm e with he0
  have hee : Sym2.map f e0 = e := by
    rw [he0, Sym2.map_map]
    have : (⇑f ∘ ⇑f.symm) = id := by ext x; simp
    rw [this, Sym2.map_id, id]
  have he0m : e0 ∈ G.edgeFinset := by
    rw [mem_edgeFinset] at he ⊢
    rw [← hee] at he
    exact (Iso.map_mem_edgeSet_iff f).mp he
  have h1 := hC e0 he0m
  rw [Multiset.filter_map]
  simp only [Function.comp_def]
  rw [Multiset.card_map]
  convert h1 using 2
  apply Multiset.filter_congr
  intro c _
  rw [← hee]
  exact moveC_mem f c e0

/-- The partner map of a perfect matching. -/
noncomputable def partner {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) (v : Fin n) : Fin n :=
  ((Subgraph.isPerfectMatching_iff.mp hI) v).choose

lemma partner_adj {n : ℕ} (I : (completeGraph (Fin n)).Subgraph) (hI : I.IsPerfectMatching)
    (v : Fin n) : I.Adj v (partner I hI v) :=
  ((Subgraph.isPerfectMatching_iff.mp hI) v).choose_spec.1

lemma adj_iff_partner {n : ℕ} (I : (completeGraph (Fin n)).Subgraph) (hI : I.IsPerfectMatching)
    (v w : Fin n) : I.Adj v w ↔ w = partner I hI v :=
  ⟨fun h => ((Subgraph.isPerfectMatching_iff.mp hI) v).choose_spec.2 w h,
    fun h => h ▸ partner_adj I hI v⟩

lemma partner_invol {n : ℕ} (I : (completeGraph (Fin n)).Subgraph) (hI : I.IsPerfectMatching) :
    Function.Involutive (partner I hI) := by
  intro v
  exact ((adj_iff_partner I hI _ v).mp (partner_adj I hI v).symm).symm

lemma partner_ne {n : ℕ} (I : (completeGraph (Fin n)).Subgraph) (hI : I.IsPerfectMatching)
    (v : Fin n) : partner I hI v ≠ v := by
  intro h
  have := I.adj_sub (partner_adj I hI v)
  rw [h] at this
  exact this rfl

noncomputable def partnerPerm {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) : Equiv.Perm (Fin n) :=
  (partner_invol I hI).toPerm _

lemma cycleType_partner {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    (partnerPerm I hI).cycleType = Multiset.replicate (n / 2) 2 := by
  set p := partnerPerm I hI
  have hsq : p ^ 2 = 1 := by
    ext v
    simp [p, partnerPerm, sq, partner_invol I hI v]
  have hall : ∀ k ∈ p.cycleType, k = 2 := by
    intro k hk
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hk
    have hd : k ∣ 2 := (Equiv.Perm.dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one hsq)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsupp : p.support = Finset.univ := by
    ext v
    simp [Equiv.Perm.mem_support, p, partnerPerm, partner_ne I hI v]
  have hsum : p.cycleType.sum = n := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, Fintype.card_fin]
  rw [Multiset.eq_replicate_of_mem hall] at hsum ⊢
  rw [Multiset.sum_replicate, smul_eq_mul] at hsum
  congr 1
  omega

/-- Any two perfect matchings of `K_n` are related by a vertex permutation. -/
lemma conj_partner {n : ℕ} (I J : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) (hJ : J.IsPerfectMatching) :
    ∃ c : Equiv.Perm (Fin n), ∀ v, c (partner J hJ v) = partner I hI (c v) := by
  have h : IsConj (partnerPerm J hJ) (partnerPerm I hI) := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, cycleType_partner, cycleType_partner]
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  refine ⟨c, fun v => ?_⟩
  have := congrArg (fun g : Equiv.Perm (Fin n) => g (c v)) hc
  have h2 : partner I hI (c v) = c (partner J hJ v) := by
    simpa [partnerPerm, Equiv.Perm.mul_apply] using this.symm
  exact h2.symm

noncomputable def conjPerm {n : ℕ} (I J : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) (hJ : J.IsPerfectMatching) : Equiv.Perm (Fin n) :=
  (conj_partner I J hI hJ).choose

lemma conjPerm_spec {n : ℕ} (I J : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) (hJ : J.IsPerfectMatching) (v : Fin n) :
    conjPerm I J hI hJ (partner J hJ v) = partner I hI (conjPerm I J hI hJ v) :=
  (conj_partner I J hI hJ).choose_spec v

/-- The graph isomorphism between the two complements. -/
noncomputable def isoMinus {n : ℕ} (I J : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) (hJ : J.IsPerfectMatching) :
    (completeGraph (Fin n) \ J.spanningCoe) ≃g (completeGraph (Fin n) \ I.spanningCoe) :=
  { toEquiv := conjPerm I J hI hJ
    map_rel_iff' := by
      intro u v
      simp only [sdiff_adj, completeGraph_eq_top, top_adj, Subgraph.spanningCoe_adj,
        ne_eq, EmbeddingLike.apply_eq_iff_eq]
      rw [adj_iff_partner I hI, adj_iff_partner J hJ, ← conjPerm_spec I J hI hJ u,
        EmbeddingLike.apply_eq_iff_eq] }

end OMA.AlspachPMTransport

open scoped Classical in
open OMA.AlspachPMTransport AlspachConjecture in
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n a J I hJ hI R hR
  obtain ⟨C, hC, hl⟩ := hR
  refine ⟨C.map (moveC (isoMinus I J hI hJ)), ?_, ?_⟩
  · convert decomp_map (isoMinus I J hI hJ) C (by convert hC)
  · rw [← hl]
    unfold lengths
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c _
    exact moveC_length _ c
