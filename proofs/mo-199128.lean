import OMAStatements.S_mo_199128
import Mathlib

open OMA.S_mo_199128

namespace OMA.P_mo_199128

/-- The six two-point subsets of `Fin 4`. Their associated graph is the line graph of `K₄`
(the octahedron), which is `4`-regular, so its coloring number is `5`, while it is represented
on the `4` points of `Fin 4`. -/
def L4 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}

instance instAdj : DecidableRel (assocGraph L4).Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ a b).symm

end OMA.P_mo_199128

open OMA.P_mo_199128

theorem OMA.solution : type_of% @OMA.S_mo_199128.main := by
  refine ⟨↥L4, inferInstance, assocGraph L4, ?_⟩
  have hlin : IsLinearHypergraph L4 := by
    unfold IsLinearHypergraph L4
    decide +kernel
  have hl : linearIntersectionNumber (assocGraph L4) ≤ 4 := by
    unfold linearIntersectionNumber
    refine Nat.sInf_le ?_
    simp only [Set.mem_setOf_eq]
    exact ⟨by norm_num, L4, hlin, ⟨SimpleGraph.Iso.refl⟩⟩
  have hdeg : ∀ v : ↥L4, 4 ≤ (Finset.univ.filter (fun w => (assocGraph L4).Adj v w)).card := by
    decide +kernel
  have hmem : 4 ∈ {d : ℕ | ∃ H : (assocGraph L4).Subgraph, H.verts.Nonempty ∧
      ∀ v ∈ H.verts, d ≤ (H.neighborSet v).ncard} := by
    simp only [Set.mem_setOf_eq]
    refine ⟨⊤, ⟨⟨{0, 1}, by decide +kernel⟩, by simp⟩, fun v _ => ?_⟩
    have hset : (⊤ : (assocGraph L4).Subgraph).neighborSet v =
        ↑(Finset.univ.filter (fun w => (assocGraph L4).Adj v w)) := by
      ext w
      simp
    rw [hset, Set.ncard_coe_finset]
    exact hdeg v
  have hbdd : BddAbove {d : ℕ | ∃ H : (assocGraph L4).Subgraph, H.verts.Nonempty ∧
      ∀ v ∈ H.verts, d ≤ (H.neighborSet v).ncard} := by
    refine ⟨Nat.card ↥L4, ?_⟩
    rintro d ⟨H, ⟨v, hv⟩, h⟩
    calc d ≤ (H.neighborSet v).ncard := h v hv
      _ ≤ (Set.univ : Set ↥L4).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Nat.card ↥L4 := by rw [Set.ncard_univ]
  have hc : 5 ≤ coloringNumber (assocGraph L4) := by
    unfold coloringNumber
    have := le_csSup hbdd hmem
    omega
  omega
