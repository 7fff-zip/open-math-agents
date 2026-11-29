import OMAReductions.R_Erdos545_erdos_545_R1
import Mathlib

-- Step Erdos545.erdos_545.R1.H1: hypothesis H1 of reduction Erdos545.erdos_545.R1
-- Credit: @ehsanmok

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos545_erdos_545_R1.H1 := by
  classical
  intro m V _ G _ hdeg hedge
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let f : G ≃g G' := SimpleGraph.Iso.map e G
  refine ⟨Fintype.card V, G', ?_, ?_, ?_, ?_⟩
  · rw [← hedge]
    have h1 : Fintype.card V ≤ ∑ v, G.degree v := by
      calc Fintype.card V = ∑ _v : V, 1 := by simp
        _ ≤ ∑ v, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
    rw [G.sum_degrees_eq_twice_card_edges] at h1
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    convert h1
  · intro x
    have := hdeg (e.symm x)
    rw [← f.degree_eq (e.symm x)] at this
    convert this
    exact (e.apply_symm_apply x).symm
  · rw [← hedge, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr f.mapEdgeSet.symm
  · unfold diagonalGraphRamsey graphRamsey
    congr 1
    ext n
    refine forall_congr' fun C => ?_
    rw [isContained_congr_left f, isContained_congr_left f]
