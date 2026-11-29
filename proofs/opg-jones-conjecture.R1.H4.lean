import OMAReductions.R_opg_jones_conjecture_R1
import Mathlib

-- READY step opg-jones-conjecture.R1.H4 | PR 76648 | by LD (claude-code, claude-opus-5-5)

namespace LDJ4

open SimpleGraph OMA.S_opg_jones_conjecture

/-! ### Cycle packing -/

theorem pack_bound {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCyclePacking G k) : k ≤ Fintype.card V := by
  obtain ⟨c, hc, hd⟩ := h
  have inj : Function.Injective (fun i : Fin k => (c i).1) := by
    intro i j hij
    by_contra hne
    apply hd i j hne (c i).1 (c i).2.start_mem_support
    have h2 : (c i).1 ∈ (c j).2.support := by
      have hij' : (c i).1 = (c j).1 := hij
      rw [hij']
      exact (c j).2.start_mem_support
    exact h2
  have := Fintype.card_le_of_injective _ inj
  simpa using this

theorem pack_bdd {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | HasCyclePacking G k} :=
  ⟨Fintype.card V, fun _ hk => pack_bound hk⟩

theorem pack_zero {V : Type} (G : SimpleGraph V) : HasCyclePacking G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem pack_exists {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasCyclePacking G (cyclePackingNumber G) :=
  Nat.sSup_mem ⟨0, pack_zero G⟩ (pack_bdd G)

theorem pack_le {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (h : HasCyclePacking G k) : k ≤ cyclePackingNumber G :=
  le_csSup (pack_bdd G) h

theorem mem_support_map_induce {V : Type} {G : SimpleGraph V} (T : Set V) {a : ↥T}
    (w : (G.induce T).Walk a a) (x : V) :
    x ∈ (w.map (Embedding.induce (G := G) T).toHom).support ↔ ∃ y ∈ w.support, y.1 = x := by
  rw [Walk.support_map]
  simp

theorem pack_lift {V : Type} (G : SimpleGraph V) (T : Set V) {k : ℕ}
    (h : HasCyclePacking (G.induce T) k) :
    ∃ c : Fin k → Σ v : V, G.Walk v v, (∀ i, (c i).2.IsCycle) ∧
      (∀ i, ∀ x ∈ (c i).2.support, x ∈ T) ∧
      ∀ i j, i ≠ j → ∀ v, v ∈ (c i).2.support → v ∉ (c j).2.support := by
  obtain ⟨c, hc, hd⟩ := h
  refine ⟨fun i => ⟨(c i).1.1, (c i).2.map (Embedding.induce (G := G) T).toHom⟩, ?_, ?_, ?_⟩
  · intro i
    exact (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) T).injective).mpr (hc i)
  · intro i x hx
    obtain ⟨y, _, hyx⟩ := (mem_support_map_induce T (c i).2 x).mp hx
    subst hyx
    exact y.2
  · intro i j hij v hv hv'
    beta_reduce at hv hv'
    obtain ⟨a, ha, hav⟩ := (mem_support_map_induce T (c i).2 v).mp hv
    obtain ⟨b, hb, hbv⟩ := (mem_support_map_induce T (c j).2 v).mp hv'
    have hba : b = a := Subtype.ext (hbv.trans hav.symm)
    subst hba
    exact hd i j hij b ha hb

theorem pack_comb {V : Type} (G : SimpleGraph V) (T : Set V) {k l : ℕ}
    (c1 : Fin k → Σ v : V, G.Walk v v) (c2 : Fin l → Σ v : V, G.Walk v v)
    (hc1 : ∀ i, (c1 i).2.IsCycle) (hc2 : ∀ i, (c2 i).2.IsCycle)
    (hT1 : ∀ i, ∀ x ∈ (c1 i).2.support, x ∈ T)
    (hT2 : ∀ i, ∀ x ∈ (c2 i).2.support, x ∉ T)
    (hd1 : ∀ i j, i ≠ j → ∀ v, v ∈ (c1 i).2.support → v ∉ (c1 j).2.support)
    (hd2 : ∀ i j, i ≠ j → ∀ v, v ∈ (c2 i).2.support → v ∉ (c2 j).2.support) :
    HasCyclePacking G (k + l) := by
  have hL : ∀ i : Fin k, Fin.addCases c1 c2 (Fin.castAdd l i) = c1 i := fun i => Fin.addCases_left i
  have hR : ∀ j : Fin l, Fin.addCases c1 c2 (Fin.natAdd k j) = c2 j := fun j => Fin.addCases_right j
  refine ⟨fun i => Fin.addCases c1 c2 i, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => beta_reduce; rw [hL]; exact hc1 i
    | right j => beta_reduce; rw [hR]; exact hc2 j
  · intro i j hij v hv hv'
    beta_reduce at hv hv'
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        rw [hL] at hv hv'
        exact hd1 i j hij' v hv hv'
      | right j =>
        rw [hL] at hv
        rw [hR] at hv'
        exact hT2 j v hv' (hT1 i v hv)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hR] at hv
        rw [hL] at hv'
        exact hT2 i v hv (hT1 j v hv')
      | right j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        rw [hR] at hv hv'
        exact hd2 i j hij' v hv hv'

theorem packing_part {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    cyclePackingNumber (G.induce S) + cyclePackingNumber (G.induce Sᶜ) ≤
      cyclePackingNumber G := by
  classical
  haveI : Fintype ↥S := Fintype.ofFinite _
  haveI : Fintype ↥Sᶜ := Fintype.ofFinite _
  obtain ⟨c1, hc1, hT1, hd1⟩ := pack_lift G S (pack_exists (G.induce S))
  obtain ⟨c2, hc2, hT2, hd2⟩ := pack_lift G Sᶜ (pack_exists (G.induce Sᶜ))
  exact pack_le G (pack_comb G S c1 c2 hc1 hc2 hT1 (fun i x hx => hT2 i x hx) hd1 hd2)

/-! ### Feedback vertex sets -/

theorem induce_cycle {V : Type} {G : SimpleGraph V} (s : Set V) {u : V} (w : G.Walk u u)
    (hw : ∀ x ∈ w.support, x ∈ s) (hc : w.IsCycle) : (w.induce s hw).IsCycle := by
  apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G) s).toHom)
  rw [Walk.map_induce]
  exact hc

theorem support_induce_map {V : Type} {G : SimpleGraph V} (s : Set V) {u : V} (w : G.Walk u u)
    (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).support.map Subtype.val = w.support := by
  have := congrArg Walk.support (Walk.map_induce w hw)
  rw [Walk.support_map] at this
  exact this

theorem acyc_of_support {V : Type} (G : SimpleGraph V) (T : Set V)
    (h : ∀ u (c : G.Walk u u), c.IsCycle → ∃ x ∈ c.support, x ∉ T) :
    (G.induce T).IsAcyclic := by
  intro u c hc
  have hc' : (c.map (Embedding.induce (G := G) T).toHom).IsCycle :=
    (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) T).injective).mpr hc
  obtain ⟨x, hx, hxT⟩ := h _ _ hc'
  obtain ⟨y, _, hyx⟩ := (mem_support_map_induce T _ x).mp hx
  subst hyx
  exact hxT y.2

theorem lift_cycle {V : Type} (G : SimpleGraph V) (T : Set V) (X : Finset ↥T)
    (hX : ((G.induce T).induce ((X : Set ↥T)ᶜ)).IsAcyclic) {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) (hT : ∀ x ∈ c.support, x ∈ T) :
    ∃ x ∈ c.support, ∃ y ∈ X, y.1 = x := by
  have hc' := induce_cycle T c hT hc
  have hsup := support_induce_map T c hT
  by_contra hcon
  push_neg at hcon
  have hw : ∀ x ∈ (c.induce T hT).support, x ∈ ((X : Set ↥T)ᶜ) := by
    intro x hx hxX
    exact hcon x.1 (by rw [← hsup]; exact List.mem_map.mpr ⟨x, hx, rfl⟩) x
      (Finset.mem_coe.mp hxX) rfl
  exact hX _ (induce_cycle _ _ hw hc')

theorem walk_side {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ a b, G.Adj a b → P a → P b) {u v : V} (w : G.Walk u v) (hu : P u) :
    ∀ x ∈ w.support, P x := by
  induction w with
  | nil => intro x hx; simpa using (show x = _ from by simpa using hx) ▸ hu
  | cons h w ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih (hP _ _ h hu) x hx

theorem feedback_exists {V : Type} (G : SimpleGraph V) [Finite V] :
    ∃ X : Finset V, X.card = feedbackVertexNumber G ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  have hne : {k | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic}.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, ?_⟩
    intro v c _
    exact absurd v.2 (by simp)
  exact Nat.sInf_mem hne

theorem feedback_part {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hS : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v) :
    feedbackVertexNumber G ≤
      feedbackVertexNumber (G.induce S) + feedbackVertexNumber (G.induce Sᶜ) := by
  classical
  haveI : Finite ↥S := inferInstance
  haveI : Finite ↥Sᶜ := inferInstance
  obtain ⟨XA, hXA, hAa⟩ := feedback_exists (G.induce S)
  obtain ⟨XB, hXB, hBa⟩ := feedback_exists (G.induce Sᶜ)
  set X : Finset V := XA.map (Function.Embedding.subtype _) ∪ XB.map (Function.Embedding.subtype _)
    with hX
  have hacyc : (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
    apply acyc_of_support
    intro u c hc
    by_contra hcon
    push_neg at hcon
    have hall : ∀ x ∈ c.support, x ∈ (X : Set V)ᶜ := fun x hx => hcon x hx
    have hXmem : ∀ x ∈ c.support, x ∉ X := fun x hx => hall x hx
    by_cases hu : u ∈ S
    · have hSall : ∀ x ∈ c.support, x ∈ S :=
        walk_side (fun x => x ∈ S) (fun a b hab ha => by
          by_contra hb
          exact hS a ha b hb hab) c hu
      obtain ⟨x, hx, y, hy, rfl⟩ := lift_cycle G S XA hAa c hc hSall
      apply hXmem y.1 hx
      rw [hX]
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
    · have hSall : ∀ x ∈ c.support, x ∈ Sᶜ :=
        walk_side (fun x => x ∈ Sᶜ) (fun a b hab ha => by
          by_contra hb
          have hb' : b ∈ S := by simpa using hb
          exact hS b hb' a ha hab.symm) c hu
      obtain ⟨x, hx, y, hy, rfl⟩ := lift_cycle G Sᶜ XB hBa c hc hSall
      apply hXmem y.1 hx
      rw [hX]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
  calc feedbackVertexNumber G ≤ X.card := Nat.sInf_le ⟨X, rfl, hacyc⟩
    _ ≤ (XA.map (Function.Embedding.subtype _)).card + (XB.map (Function.Embedding.subtype _)).card :=
        Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_map, Finset.card_map, hXA, hXB]

theorem solution : OMA.R_opg_jones_conjecture_R1.H4 := by
  intro V _ G S hS
  exact ⟨feedback_part G S hS, packing_part G S⟩

end LDJ4

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H4 := LDJ4.solution
