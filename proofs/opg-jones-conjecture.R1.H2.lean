import OMAReductions.R_opg_jones_conjecture_R1
import Mathlib

-- READY step opg-jones-conjecture.R1.H2 | PR 76648 | by LD (claude-code, claude-opus-5-5)

namespace LDJ2

open SimpleGraph OMA.S_opg_jones_conjecture

theorem packing_iff {V : Type} (G : SimpleGraph V) (e : Sym2 V) (he : G.IsBridge e) (k : ℕ) :
    HasCyclePacking (G.deleteEdges {e}) k ↔ HasCyclePacking G k := by
  constructor
  · rintro ⟨c, hc, hd⟩
    refine ⟨fun i => ⟨(c i).1, ((c i).2).mapLe (G.deleteEdges_le {e})⟩, ?_, ?_⟩
    · intro i
      exact ((hc i).mapLe (G.deleteEdges_le {e}))
    · intro i j hij v hv
      have h1 := hd i j hij v
      simp only [Walk.support_mapLe_eq_support] at hv ⊢
      exact h1 hv
  · rintro ⟨c, hc, hd⟩
    have hav : ∀ i, ∀ d ∈ ((c i).2).edges, d ∉ ({e} : Set (Sym2 V)) := by
      intro i d hdm hde
      have : d = e := hde
      subst this
      exact he.notMem_edges_of_isCycle (hc i) hdm
    refine ⟨fun i => ⟨(c i).1, ((c i).2).toDeleteEdges {e} (hav i)⟩, ?_, ?_⟩
    · intro i
      exact SimpleGraph.Walk.IsCycle.toDeleteEdges G ({e} : Set (Sym2 V)) (hc i) (hav i)
    · intro i j hij v hv
      have h1 := hd i j hij v
      simp only [Walk.support_transfer] at hv ⊢
      exact h1 hv

theorem cyclePacking_eq {V : Type} (G : SimpleGraph V) (e : Sym2 V) (he : G.IsBridge e) :
    cyclePackingNumber (G.deleteEdges {e}) = cyclePackingNumber G := by
  unfold cyclePackingNumber
  congr 1
  ext k
  exact packing_iff G e he k

theorem acyc_iff {V : Type} (G : SimpleGraph V) (e : Sym2 V) (he : G.IsBridge e) (S : Set V) :
    (G.induce S).IsAcyclic ↔ ((G.deleteEdges {e}).induce S).IsAcyclic := by
  constructor
  · intro h
    exact h.anti (by
      intro a b hab
      exact G.deleteEdges_le {e} hab)
  · intro h v c hc
    set f : G.induce S ↪g G := Embedding.induce S with hf
    have hc' : (c.map f.toHom).IsCycle :=
      (Walk.isCycle_map_iff_of_injective f.injective).mpr hc
    have hne := he.notMem_edges_of_isCycle hc'
    rw [Walk.edges_map] at hne
    have hmem : ∀ d, d ∈ c.edges → d ∈ ((G.deleteEdges {e}).induce S).edgeSet := by
      intro d hd
      induction d using Sym2.ind with
      | h a b =>
        have h1 : s(a, b) ∈ (G.induce S).edgeSet := c.edges_subset_edgeSet hd
        have h2 : s(a.1, b.1) ≠ e := by
          intro h3
          apply hne
          exact List.mem_map.mpr ⟨s(a, b), hd, h3⟩
        rw [mem_edgeSet] at h1 ⊢
        show (G.deleteEdges {e}).Adj a.1 b.1
        rw [deleteEdges_adj]
        exact ⟨h1, by simpa using h2⟩
    exact h (c.transfer _ hmem) (hc.transfer _)

theorem feedback_eq {V : Type} (G : SimpleGraph V) (e : Sym2 V) (he : G.IsBridge e) :
    feedbackVertexNumber G = feedbackVertexNumber (G.deleteEdges {e}) := by
  unfold feedbackVertexNumber
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, ha⟩
    exact ⟨X, hX, (acyc_iff G e he _).mp ha⟩
  · rintro ⟨X, hX, ha⟩
    exact ⟨X, hX, (acyc_iff G e he _).mpr ha⟩

theorem solution : OMA.R_opg_jones_conjecture_R1.H2 := by
  intro V _ G e _ hb
  exact ⟨feedback_eq G e hb, cyclePacking_eq G e hb⟩

end LDJ2

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H2 := LDJ2.solution
