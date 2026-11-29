import OMAReductions.R_Erdos599_erdos_599_R2

-- Reduction Erdos599.erdos_599.R2.H1.R1 of step Erdos599.erdos_599.R2.H1
-- Credit: @Narden91

/-!
# Strict-Path Trimming, Component Gluing, and Countable/Uncountable Reduction for Erdős 599 (`R2.H1`)

Reduces `OMA.R_Erdos599_erdos_599_R2.H1` (existence of a strongly maximal `A`-`B` path packing in
any graph with unbounded finite packings, Aharoni-Berger 2009, Section 4) to two canonical
connected-graph milestones for strict `A`-`B` paths (paths meeting `A` and `B` only at their
respective endpoints):

* `H1` (Aharoni 1987): Existence of a strongly maximal packing of strict `A`-`B` paths in every
  countable connected graph with unbounded finite packings of strict `A`-`B` paths.
* `H2` (Aharoni-Berger 2009): Existence of a strongly maximal packing of strict `A`-`B` paths in
  every uncountable connected graph with unbounded finite packings of strict `A`-`B` paths.

Inside `main`, we prove completely unconditionally:
1. Strict `A`-`B` subpath trimming (`strict_start`, `strict_subpath`): every `A`-`B` path contains
   a strict `A`-`B` subpath whose internal vertices are disjoint from `A ∪ B`.
2. Strict-to-general strong maximality upgrade (`strongly_maximal_of_strict`): any strongly maximal
   packing of strict `A`-`B` paths automatically forbids improving finite exchanges by arbitrary
   `A`-`B` paths.
3. Walk-component invariance (`walk_component_eq`), connectedness of every induced component
   `G.induce C.supp` (`connected_induce_component`), and exact transport of strict `A`-`B` paths
   and strong maximality between `G.induce C.supp` and the component family `P_C` in `G`.
4. Unconditional strong maximality on every bounded-packing connected component via
   `OMA.R_Erdos599_erdos_599_R2.bounded_packing`, and global fiberwise strong-maximality gluing
   (`M = ⋃ C, M_C`) across all connected components of `G`.
-/

namespace OMA.R_Erdos599_erdos_599_R2_H1_R1

open SimpleGraph

private lemma strict_start {V : Type} {G : SimpleGraph V} {A : Set V} :
    ∀ {u b : V} (p : G.Walk u b), p.IsPath → (∃ x ∈ p.support, x ∈ A) →
      ∃ a' ∈ A, ∃ q : G.Walk a' b, q.IsPath ∧
        (∀ v ∈ q.support, v ∈ p.support) ∧ ∀ v ∈ q.support.tail, v ∉ A
  | _, _, .nil, _, ⟨x, hx, hxA⟩ => by
      simp only [Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨x, hxA, .nil, Walk.IsPath.nil, fun _ h => h, by simp⟩
  | u, _, .cons h p', hp, hex => by
      have hp' : p'.IsPath := (Walk.isPath_def p').2 (List.nodup_cons.1 hp.support_nodup).2
      by_cases htail : ∃ x ∈ p'.support, x ∈ A
      · obtain ⟨a', ha', q, hq, hsub, hno⟩ := strict_start p' hp' htail
        exact ⟨a', ha', q, hq, fun v hv => List.mem_cons_of_mem u (hsub v hv), hno⟩
      · push Not at htail
        obtain ⟨x, hx, hxA⟩ := hex
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact ⟨x, hxA, .cons h p', hp, fun _ hv => hv,
            fun v hv => htail v (by simpa [Walk.support_cons] using hv)⟩
        · exact absurd hxA (htail x hmem)

private lemma strict_subpath {V : Type} {G : SimpleGraph V} {A B : Set V}
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (p : G.Walk a b) (hp : p.IsPath) :
    ∃ a' ∈ A, ∃ b' ∈ B, ∃ q : G.Walk a' b', q.IsPath ∧
      (∀ v ∈ q.support, (v ∈ A → v = a') ∧ (v ∈ B → v = b')) ∧
      ∀ v ∈ q.support, v ∈ p.support := by
  obtain ⟨a', ha', q₁, hq₁, hsub₁, hnoA⟩ :=
    strict_start (A := A) p hp ⟨a, p.start_mem_support, ha⟩
  obtain ⟨b', hb', r, hr, hsub₂, hnoB⟩ :=
    strict_start (A := B) q₁.reverse hq₁.reverse ⟨b, q₁.reverse.start_mem_support, hb⟩
  refine ⟨a', ha', b', hb', r.reverse, hr.reverse, ?_, ?_⟩
  · intro v hv
    have hvr : v ∈ r.support := by simpa [Walk.support_reverse] using hv
    have hvq₁ : v ∈ q₁.support := by
      have := hsub₂ v hvr
      simpa [Walk.support_reverse] using this
    constructor
    · intro hvA
      by_contra hne
      have hv_tail : v ∈ q₁.support.tail := by
        rw [← Walk.cons_tail_support q₁, List.mem_cons] at hvq₁
        exact hvq₁.resolve_left hne
      exact hnoA v hv_tail hvA
    · intro hvB
      by_contra hne
      have hv_tail : v ∈ r.support.tail := by
        rw [← Walk.cons_tail_support r, List.mem_cons] at hvr
        exact hvr.resolve_left hne
      exact hnoB v hv_tail hvB
  · intro v hv
    have hvr : v ∈ r.support := by simpa [Walk.support_reverse] using hv
    have hvq₁ : v ∈ q₁.support := by
      have := hsub₂ v hvr
      simpa [Walk.support_reverse] using this
    exact hsub₁ v hvq₁

private lemma strongly_maximal_of_strict {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (A B : Set V) (M : Set (Finset V))
    (hsub : M ⊆ {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
      p.support.toFinset = s})
    (hmax : ∀ D F : Finset (Finset V), ↑D ⊆ M →
      ↑F ⊆ {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
        p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
        p.support.toFinset = s} →
      (F : Set (Finset V)).Pairwise Disjoint →
      (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card) :
    M ⊆ {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ p.support.toFinset = s} ∧
      ∀ D F : Finset (Finset V), ↑D ⊆ M →
        ↑F ⊆ {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ p.support.toFinset = s} →
        (F : Set (Finset V)).Pairwise Disjoint →
        (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card := by
  classical
  let strictP : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
    p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
    p.support.toFinset = s}
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, p, hp, _, rfl⟩ := hsub hs
    exact ⟨a, ha, b, hb, p, hp, rfl⟩
  · intro D F hDM hFP hFdisj hcross
    have htrim_ex : ∀ s : Finset V, s ∈ F → ∃ s' ∈ strictP, s' ⊆ s ∧ s'.Nonempty := by
      intro s hs
      obtain ⟨a, ha, b, hb, p, hp, rfl⟩ := hFP hs
      obtain ⟨a', ha', b', hb', q, hq, hstrict, hqsub⟩ := strict_subpath ha hb p hp
      refine ⟨q.support.toFinset, ⟨a', ha', b', hb', q, hq, hstrict, rfl⟩, ?_,
        ⟨a', List.mem_toFinset.2 q.start_mem_support⟩⟩
      intro v hv
      exact List.mem_toFinset.2 (hqsub v (List.mem_toFinset.1 hv))
    let trim (s : F) : Finset V := (htrim_ex s.1 s.2).choose
    have htrim_mem (s : F) : trim s ∈ strictP := (htrim_ex s.1 s.2).choose_spec.1
    have htrim_sub (s : F) : trim s ⊆ s.1 := (htrim_ex s.1 s.2).choose_spec.2.1
    have htrim_non (s : F) : (trim s).Nonempty := (htrim_ex s.1 s.2).choose_spec.2.2
    let F' : Finset (Finset V) := F.attach.image trim
    have htrim_inj : Function.Injective trim := by
      intro s₁ s₂ heq
      obtain ⟨v, hv⟩ := htrim_non s₁
      have hv₁ : v ∈ s₁.1 := htrim_sub s₁ hv
      have hv₂ : v ∈ s₂.1 := htrim_sub s₂ (heq ▸ hv)
      by_contra hne
      have hne' : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.1 (hFdisj s₁.2 s₂.2 hne') hv₁ hv₂
    have hF'_card : F'.card = F.card := by
      rw [Finset.card_image_of_injective _ htrim_inj, Finset.card_attach]
    have hF'_sub : (F' : Set (Finset V)) ⊆ strictP := by
      intro s' hs'
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs')
      exact htrim_mem s
    have hF'_disj : (F' : Set (Finset V)).Pairwise Disjoint := by
      intro s' hs' t' ht' hne
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs')
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht')
      have hst : s.1 ≠ t.1 := fun h => hne (congrArg trim (Subtype.ext h))
      exact (hFdisj s.2 t.2 hst).mono (htrim_sub s) (htrim_sub t)
    have hcross' : ∀ d ∈ M, d ∉ D → ∀ s' ∈ F', Disjoint d s' := by
      intro d hdM hdnot s' hs'
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hs'
      exact (hcross d hdM hdnot s.1 s.2).mono_right (htrim_sub s)
    rw [← hF'_card]
    exact hmax D F' hDM hF'_sub hF'_disj hcross'

private lemma walk_component_eq {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    ∀ v ∈ p.support, G.connectedComponentMk v = G.connectedComponentMk a := by
  induction p with
  | nil =>
    intro v hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    rw [hv]
  | @cons u w z h p ih =>
    intro v hv
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hmem
    · rfl
    · exact (ih v hmem).trans (ConnectedComponent.eq.2 h.reachable.symm)

private lemma connected_induce_component {V : Type} (G : SimpleGraph V)
    (C : G.ConnectedComponent) : (G.induce C.supp).Connected := by
  have hnon : Nonempty C.supp := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun u v => ?_⟩
  have hreach : G.Reachable u.1 v.1 := by
    rw [← ConnectedComponent.eq]
    exact (ConnectedComponent.mem_supp_iff C u.1).1 u.2 |>.trans
      ((ConnectedComponent.mem_supp_iff C v.1).1 v.2).symm
  obtain ⟨p⟩ := hreach
  have hw : ∀ x ∈ p.support, x ∈ C.supp := by
    intro x hx
    rw [ConnectedComponent.mem_supp_iff]
    exact (walk_component_eq p x hx).trans ((ConnectedComponent.mem_supp_iff C u.1).1 u.2)
  exact ⟨p.induce C.supp hw⟩

private lemma transport_strongly_maximal {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (A B : Set V) (C : G.ConnectedComponent)
    (M₀ : Set (Finset C.supp))
    (hsub : M₀ ⊆ {s | ∃ a ∈ (Subtype.val ⁻¹' A : Set C.supp),
        ∃ b ∈ (Subtype.val ⁻¹' B : Set C.supp),
        ∃ p : (G.induce C.supp).Walk a b, p.IsPath ∧
          (∀ v ∈ p.support, (v ∈ (Subtype.val ⁻¹' A : Set C.supp) → v = a) ∧
            (v ∈ (Subtype.val ⁻¹' B : Set C.supp) → v = b)) ∧
          p.support.toFinset = s})
    (hdisj : M₀.Pairwise Disjoint)
    (hmax : ∀ D₀ F₀ : Finset (Finset C.supp), ↑D₀ ⊆ M₀ →
        ↑F₀ ⊆ {s | ∃ a ∈ (Subtype.val ⁻¹' A : Set C.supp),
          ∃ b ∈ (Subtype.val ⁻¹' B : Set C.supp),
          ∃ p : (G.induce C.supp).Walk a b, p.IsPath ∧
            (∀ v ∈ p.support, (v ∈ (Subtype.val ⁻¹' A : Set C.supp) → v = a) ∧
              (v ∈ (Subtype.val ⁻¹' B : Set C.supp) → v = b)) ∧
            p.support.toFinset = s} →
        (F₀ : Set (Finset C.supp)).Pairwise Disjoint →
        (∀ d ∈ M₀, d ∉ D₀ → ∀ s ∈ F₀, Disjoint d s) → F₀.card ≤ D₀.card) :
    let strictP : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
      p.support.toFinset = s}
    let P_C : Set (Finset V) := {s ∈ strictP | ∀ v ∈ s, G.connectedComponentMk v = C}
    ∃ M_C : Set (Finset V), M_C ⊆ P_C ∧ M_C.Pairwise Disjoint ∧
      ∀ D F : Finset (Finset V), ↑D ⊆ M_C → ↑F ⊆ P_C →
        (F : Set (Finset V)).Pairwise Disjoint →
        (∀ d ∈ M_C, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card := by
  classical
  intro strictP P_C
  let incl : G.induce C.supp ↪g G := Embedding.induce C.supp
  let e : C.supp ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let lift : Finset C.supp ↪ Finset V := ⟨Finset.map e, Finset.map_injective e⟩
  let P₀ : Set (Finset C.supp) := {s | ∃ a ∈ (Subtype.val ⁻¹' A : Set C.supp),
    ∃ b ∈ (Subtype.val ⁻¹' B : Set C.supp),
    ∃ p : (G.induce C.supp).Walk a b, p.IsPath ∧
      (∀ v ∈ p.support, (v ∈ (Subtype.val ⁻¹' A : Set C.supp) → v = a) ∧
        (v ∈ (Subtype.val ⁻¹' B : Set C.supp) → v = b)) ∧
      p.support.toFinset = s}
  have hsupport : ∀ {a b : C.supp} (p : (G.induce C.supp).Walk a b),
      (p.map incl.toHom).support.toFinset = lift p.support.toFinset := by
    intro a b p
    ext v
    simp only [Walk.support_map, List.mem_toFinset, List.mem_map, lift,
      Function.Embedding.coeFn_mk, Finset.mem_map, e]
    rfl
  have hlift_mem : ∀ s ∈ P₀, lift s ∈ P_C := by
    rintro s ⟨a, ha, b, hb, p, hp, hstrict, rfl⟩
    refine ⟨⟨a.1, ha, b.1, hb, p.map incl.toHom, hp.map incl.injective, ?_, hsupport p⟩, ?_⟩
    · intro v hv
      have hv' : v ∈ lift p.support.toFinset := by
        rw [← hsupport p, List.mem_toFinset]
        exact hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv'
      have hu' : u ∈ p.support := List.mem_toFinset.1 hu
      exact ⟨fun huA => congrArg Subtype.val ((hstrict u hu').1 huA),
        fun huB => congrArg Subtype.val ((hstrict u hu').2 huB)⟩
    · intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
      exact (ConnectedComponent.mem_supp_iff C u.1).1 u.2
  have hpull_mem : ∀ s ∈ P_C, ∃ s₀ ∈ P₀, lift s₀ = s := by
    rintro s ⟨⟨a, ha, b, hb, p, hp, hstrict, rfl⟩, hcomp⟩
    have hw : ∀ v ∈ p.support, v ∈ C.supp := fun v hv =>
      (ConnectedComponent.mem_supp_iff C v).2 (hcomp v (List.mem_toFinset.2 hv))
    let q := p.induce C.supp hw
    have hq : q.map incl.toHom = p := p.map_induce hw
    have hq_path : q.IsPath := (Walk.isPath_map_iff_of_injective incl.injective).1 (hq.symm ▸ hp)
    have hq_strict : ∀ u ∈ q.support,
        (u ∈ (Subtype.val ⁻¹' A : Set C.supp) → u = ⟨a, hw a p.start_mem_support⟩) ∧
        (u ∈ (Subtype.val ⁻¹' B : Set C.supp) → u = ⟨b, hw b p.end_mem_support⟩) := by
      intro u hu
      have hu_p : u.1 ∈ p.support := by
        have h1 : u.1 ∈ lift q.support.toFinset :=
          Finset.mem_map.2 ⟨u, List.mem_toFinset.2 hu, rfl⟩
        have h2 : lift q.support.toFinset = p.support.toFinset :=
          (hsupport q).symm.trans (congrArg (fun w : G.Walk a b => w.support.toFinset) hq)
        exact List.mem_toFinset.1 (h2 ▸ h1)
      exact ⟨fun huA => Subtype.ext ((hstrict u.1 hu_p).1 huA),
        fun huB => Subtype.ext ((hstrict u.1 hu_p).2 huB)⟩
    refine ⟨q.support.toFinset, ⟨⟨a, hw a p.start_mem_support⟩, ha,
      ⟨b, hw b p.end_mem_support⟩, hb, q, hq_path, hq_strict, rfl⟩, ?_⟩
    exact (hsupport q).symm.trans (congrArg (fun w : G.Walk a b => w.support.toFinset) hq)
  let M_C : Set (Finset V) := lift '' M₀
  refine ⟨M_C, ?_, ?_, ?_⟩
  · rintro s ⟨s₀, hs₀, rfl⟩
    exact hlift_mem s₀ (hsub hs₀)
  · rintro s ⟨s₀, hs₀, rfl⟩ t ⟨t₀, ht₀, rfl⟩ hne
    exact (Finset.disjoint_map e).2 (hdisj hs₀ ht₀ fun h => hne (congrArg lift h))
  · intro D F hDM hFP hFdisj hcross
    have hD_ex : ∀ d : Finset V, d ∈ D → ∃ d₀ ∈ M₀, lift d₀ = d := fun d hd => hDM hd
    have hF_ex : ∀ s : Finset V, s ∈ F → ∃ s₀ ∈ P₀, lift s₀ = s := fun s hs => hpull_mem s (hFP hs)
    let D₀ : Finset (Finset C.supp) := D.attach.image fun d => (hD_ex d.1 d.2).choose
    let F₀ : Finset (Finset C.supp) := F.attach.image fun s => (hF_ex s.1 s.2).choose
    have hD₀_sub : (D₀ : Set (Finset C.supp)) ⊆ M₀ := by
      intro d₀ hd₀
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hd₀)
      exact (hD_ex d.1 d.2).choose_spec.1
    have hF₀_sub : (F₀ : Set (Finset C.supp)) ⊆ P₀ := by
      intro s₀ hs₀
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs₀)
      exact (hF_ex s.1 s.2).choose_spec.1
    have hD₀_lift : ∀ d : D, lift (hD_ex d.1 d.2).choose = d.1 :=
      fun d => (hD_ex d.1 d.2).choose_spec.2
    have hF₀_lift : ∀ s : F, lift (hF_ex s.1 s.2).choose = s.1 :=
      fun s => (hF_ex s.1 s.2).choose_spec.2
    have hD₀_card : D₀.card = D.card := by
      have hinj : Function.Injective (fun d : D => (hD_ex d.1 d.2).choose) := by
        intro d₁ d₂ heq
        exact Subtype.ext ((hD₀_lift d₁).symm.trans ((congrArg lift heq).trans (hD₀_lift d₂)))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hF₀_card : F₀.card = F.card := by
      have hinj : Function.Injective (fun s : F => (hF_ex s.1 s.2).choose) := by
        intro s₁ s₂ heq
        exact Subtype.ext ((hF₀_lift s₁).symm.trans ((congrArg lift heq).trans (hF₀_lift s₂)))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hF₀_disj : (F₀ : Set (Finset C.supp)).Pairwise Disjoint := by
      intro s₀ hs₀ t₀ ht₀ hne
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs₀)
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht₀)
      have hst : s.1 ≠ t.1 := by
        intro heq
        apply hne
        exact lift.injective ((hF₀_lift s).trans (heq.trans (hF₀_lift t).symm))
      have hdis : Disjoint (Finset.map e (hF_ex s.1 s.2).choose)
          (Finset.map e (hF_ex t.1 t.2).choose) := by
        rw [show Finset.map e (hF_ex s.1 s.2).choose = s.1 from hF₀_lift s,
          show Finset.map e (hF_ex t.1 t.2).choose = t.1 from hF₀_lift t]
        exact hFdisj s.2 t.2 hst
      exact (Finset.disjoint_map e).1 hdis
    have hcross₀ : ∀ d₀ ∈ M₀, d₀ ∉ D₀ → ∀ s₀ ∈ F₀, Disjoint d₀ s₀ := by
      intro d₀ hd₀M hd₀not s₀ hs₀
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs₀)
      have hd_notD : lift d₀ ∉ D := by
        intro hmem
        apply hd₀not
        refine Finset.mem_image.2 ⟨⟨lift d₀, hmem⟩, Finset.mem_attach _ _, ?_⟩
        exact lift.injective (hD₀_lift ⟨lift d₀, hmem⟩)
      have hdis := hcross (lift d₀) ⟨d₀, hd₀M, rfl⟩ hd_notD s.1 s.2
      have hdis' : Disjoint (Finset.map e d₀) (Finset.map e (hF_ex s.1 s.2).choose) := by
        rw [show Finset.map e (hF_ex s.1 s.2).choose = s.1 from hF₀_lift s]
        exact hdis
      exact (Finset.disjoint_map e).1 hdis'
    rw [← hF₀_card, ← hD₀_card]
    exact hmax D₀ F₀ hD₀_sub hF₀_sub hF₀_disj hcross₀

/-- Aharoni (1987): every countable connected graph with disjoint independent sets `A, B` and
unbounded finite packings of strict `A`-`B` paths admits a strongly maximal packing of strict
`A`-`B` paths. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (A B : Set V),
    Countable V → G.Connected → Disjoint A B → G.IsIndepSet A → G.IsIndepSet B →
    let strictP : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
      p.support.toFinset = s}
    (∀ k : ℕ, ∃ F : Finset (Finset V), ↑F ⊆ strictP ∧
      (F : Set (Finset V)).Pairwise Disjoint ∧ k < F.card) →
    ∃ M : Set (Finset V), M ⊆ strictP ∧ M.Pairwise Disjoint ∧
      ∀ D F : Finset (Finset V), ↑D ⊆ M → ↑F ⊆ strictP →
        (F : Set (Finset V)).Pairwise Disjoint →
        (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card

/-- Aharoni-Berger (2009): every uncountable connected graph with disjoint independent sets `A, B`
and unbounded finite packings of strict `A`-`B` paths admits a strongly maximal packing of strict
`A`-`B` paths. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (A B : Set V),
    ¬ Countable V → G.Connected → Disjoint A B → G.IsIndepSet A → G.IsIndepSet B →
    let strictP : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
      p.support.toFinset = s}
    (∀ k : ℕ, ∃ F : Finset (Finset V), ↑F ⊆ strictP ∧
      (F : Set (Finset V)).Pairwise Disjoint ∧ k < F.card) →
    ∃ M : Set (Finset V), M ⊆ strictP ∧ M.Pairwise Disjoint ∧
      ∀ D F : Finset (Finset V), ↑D ⊆ M → ↑F ⊆ strictP →
        (F : Set (Finset V)).Pairwise Disjoint →
        (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card

theorem main : H1 → H2 → OMA.R_Erdos599_erdos_599_R2.H1 := by
  classical
  intro hcount huncount V _ G A B hAB hA hB _ _
  let strictP : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
    p.IsPath ∧ (∀ v ∈ p.support, (v ∈ A → v = a) ∧ (v ∈ B → v = b)) ∧
    p.support.toFinset = s}
  let P_C (C : G.ConnectedComponent) : Set (Finset V) :=
    {s ∈ strictP | ∀ v ∈ s, G.connectedComponentMk v = C}
  have hnon : ∀ s ∈ strictP, s.Nonempty := by
    rintro s ⟨a, _, _, _, p, _, _, rfl⟩
    exact ⟨a, List.mem_toFinset.2 p.start_mem_support⟩
  have hpath_comp : ∀ s ∈ strictP, ∃ C : G.ConnectedComponent, s ∈ P_C C := by
    rintro s ⟨a, ha, b, hb, p, hp, hstrict, rfl⟩
    refine ⟨G.connectedComponentMk a, ⟨a, ha, b, hb, p, hp, hstrict, rfl⟩, ?_⟩
    intro v hv
    exact walk_component_eq p v (List.mem_toFinset.1 hv)
  have hcomp_pack : ∀ C : G.ConnectedComponent,
      ∃ M_C : Set (Finset V), M_C ⊆ P_C C ∧ M_C.Pairwise Disjoint ∧
        ∀ D F : Finset (Finset V), ↑D ⊆ M_C → ↑F ⊆ P_C C →
          (F : Set (Finset V)).Pairwise Disjoint →
          (∀ d ∈ M_C, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card := by
    intro C
    let A_C : Set C.supp := Subtype.val ⁻¹' A
    let B_C : Set C.supp := Subtype.val ⁻¹' B
    let P₀ : Set (Finset C.supp) := {s | ∃ a ∈ A_C, ∃ b ∈ B_C,
      ∃ p : (G.induce C.supp).Walk a b, p.IsPath ∧
        (∀ v ∈ p.support, (v ∈ A_C → v = a) ∧ (v ∈ B_C → v = b)) ∧
        p.support.toFinset = s}
    have hAB_C : Disjoint A_C B_C := hAB.preimage Subtype.val
    have hA_C : (G.induce C.supp).IsIndepSet A_C := fun u hu v hv hne hadj =>
      hA hu hv (fun h => hne (Subtype.ext h)) hadj
    have hB_C : (G.induce C.supp).IsIndepSet B_C := fun u hu v hv hne hadj =>
      hB hu hv (fun h => hne (Subtype.ext h)) hadj
    have hconn : (G.induce C.supp).Connected := connected_induce_component G C
    by_cases hunb : ∀ k : ℕ, ∃ F : Finset (Finset C.supp), ↑F ⊆ P₀ ∧
        (F : Set (Finset C.supp)).Pairwise Disjoint ∧ k < F.card
    · by_cases hc : Countable C.supp
      · obtain ⟨M₀, hM₀, hdisj₀, hmax₀⟩ :=
          hcount C.supp (G.induce C.supp) A_C B_C hc hconn hAB_C hA_C hB_C hunb
        exact transport_strongly_maximal G A B C M₀ hM₀ hdisj₀ hmax₀
      · obtain ⟨M₀, hM₀, hdisj₀, hmax₀⟩ :=
          huncount C.supp (G.induce C.supp) A_C B_C hc hconn hAB_C hA_C hB_C hunb
        exact transport_strongly_maximal G A B C M₀ hM₀ hdisj₀ hmax₀
    · have hnon₀ : ∀ s ∈ P₀, s.Nonempty := by
        rintro s ⟨a, _, _, _, p, _, _, rfl⟩
        exact ⟨a, List.mem_toFinset.2 p.start_mem_support⟩
      obtain ⟨M₀, hM₀, hdisj₀, hmax₀⟩ := OMA.R_Erdos599_erdos_599_R2.bounded_packing P₀ hnon₀ hunb
      exact transport_strongly_maximal G A B C M₀ hM₀ hdisj₀ hmax₀
  choose M_C hM_sub hM_disj hM_max using hcomp_pack
  let M : Set (Finset V) := ⋃ C : G.ConnectedComponent, M_C C
  have hcomp_unique : ∀ {C₁ C₂ : G.ConnectedComponent} {s : Finset V},
      s ∈ P_C C₁ → s ∈ P_C C₂ → C₁ = C₂ := by
    intro C₁ C₂ s h1 h2
    obtain ⟨v, hv⟩ := hnon s h1.1
    exact (h1.2 v hv).symm.trans (h2.2 v hv)
  have hM_strict : M ⊆ strictP := by
    intro s hs
    obtain ⟨C, hC⟩ := Set.mem_iUnion.1 hs
    exact (hM_sub C hC).1
  have hM_disj_all : M.Pairwise Disjoint := by
    intro s hs t ht hne
    obtain ⟨C₁, hC₁⟩ := Set.mem_iUnion.1 hs
    obtain ⟨C₂, hC₂⟩ := Set.mem_iUnion.1 ht
    by_cases hCeq : C₁ = C₂
    · subst hCeq
      exact hM_disj C₁ hC₁ hC₂ hne
    · refine Finset.disjoint_left.2 fun v hvs hvt => hCeq ?_
      exact ((hM_sub C₁ hC₁).2 v hvs).symm.trans ((hM_sub C₂ hC₂).2 v hvt)
  have hM_max_strict : ∀ D F : Finset (Finset V), ↑D ⊆ M → ↑F ⊆ strictP →
      (F : Set (Finset V)).Pairwise Disjoint →
      (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card := by
    intro D F hDM hFP hFdisj hcross
    by_cases hFempty : F = ∅
    · simp [hFempty]
    obtain ⟨s_def, hs_def⟩ := Finset.nonempty_iff_ne_empty.2 hFempty
    obtain ⟨C_def, _⟩ := hpath_comp s_def (hFP hs_def)
    let compOf : Finset V → G.ConnectedComponent := fun s =>
      if hs : s ∈ strictP then (hpath_comp s hs).choose else C_def
    have hcompOf_mem : ∀ {s : Finset V} (hs : s ∈ strictP), s ∈ P_C (compOf s) := by
      intro s hs
      dsimp [compOf]
      rw [dif_pos hs]
      exact (hpath_comp s hs).choose_spec
    have hcompOf_eq : ∀ {C : G.ConnectedComponent} {s : Finset V}, s ∈ P_C C → compOf s = C := by
      intro C s hs
      exact hcomp_unique (hcompOf_mem hs.1) hs
    let K : Finset G.ConnectedComponent := D.image compOf ∪ F.image compOf
    have hF_card : F.card = ∑ C ∈ K, (F.filter fun s => compOf s = C).card := by
      refine Finset.card_eq_sum_card_fiberwise fun s hs => ?_
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem compOf hs)
    have hD_card : D.card = ∑ C ∈ K, (D.filter fun d => compOf d = C).card := by
      refine Finset.card_eq_sum_card_fiberwise fun d hd => ?_
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem compOf hd)
    rw [hF_card, hD_card]
    refine Finset.sum_le_sum fun C _ => ?_
    let D_C := D.filter fun d => compOf d = C
    let F_C := F.filter fun s => compOf s = C
    have hDC_sub : (D_C : Set (Finset V)) ⊆ M_C C := by
      intro d hd
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hd) with ⟨hdD, hdC⟩
      obtain ⟨C', hC'⟩ := Set.mem_iUnion.1 (hDM hdD)
      have hEq : C' = C := (hcompOf_eq (hM_sub C' hC')).symm.trans hdC
      exact hEq ▸ hC'
    have hFC_sub : (F_C : Set (Finset V)) ⊆ P_C C := by
      intro s hs
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hs) with ⟨hsF, hsC⟩
      exact hsC ▸ hcompOf_mem (hFP hsF)
    have hFC_disj : (F_C : Set (Finset V)).Pairwise Disjoint :=
      hFdisj.mono fun s hs => (Finset.mem_filter.1 hs).1
    have hcross_C : ∀ d ∈ M_C C, d ∉ D_C → ∀ s ∈ F_C, Disjoint d s := by
      intro d hdM hdnot s hsF
      have hdnotD : d ∉ D := fun hmem =>
        hdnot (Finset.mem_filter.2 ⟨hmem, hcompOf_eq (hM_sub C hdM)⟩)
      exact hcross d (Set.mem_iUnion.2 ⟨C, hdM⟩) hdnotD s (Finset.mem_filter.1 hsF).1
    exact hM_max C D_C F_C hDC_sub hFC_sub hFC_disj hcross_C
  obtain ⟨hM_paths, hM_max_all⟩ := strongly_maximal_of_strict G A B M hM_strict hM_max_strict
  exact ⟨M, hM_paths, hM_disj_all, hM_max_all⟩

end OMA.R_Erdos599_erdos_599_R2_H1_R1
