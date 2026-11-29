import OMAReductions.R_mse_1688329_R1
import Mathlib

/-! Count the non-backtracking two-edge walks out of a single vertex. More
than |V|-1 force two to land on the same vertex, producing a 4-cycle. -/
namespace OMA.R_mse_1688329_R1_H2_R1
open OMA.S_mse_1688329

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
  Fintype.card V - 1 < ∑ u ∈ G.neighborFinset v, (G.degree u - 1) → HasPowerOfTwoCycle G

def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) →
  (∀ v, ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1) → HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hm hs
  by_cases h : ∀ v, ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1
  · exact h2 V G hm hs h
  · push_neg at h; obtain ⟨v,hv⟩ := h; exact h1 V G v hv
end OMA.R_mse_1688329_R1_H2_R1
