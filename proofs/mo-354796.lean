import OMAStatements.S_mo_354796
import Mathlib

open OMA.S_mo_354796

namespace Proof_mo_354796

theorem main : (∀ n k : ℕ, k ≤ n → ((graphs n k).card : ℤ) =
    ∑ t : {s // s ∈ (matchings n k).powerset.filter Finset.Nonempty},
      (-1 : ℤ) ^ (t.val.card+1) * 2 ^ (n*n - (t.val.biUnion id).card)) ∧
    ∀ m : ℕ, let n := m+1
             (graphs n n).card ≤ 2^(n*n) - 2^(m*n) := by
  classical
  constructor
  · intro n k _
    unfold graphs
    rw [Finset.inclusion_exclusion_card_biUnion]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    have he : t.val.inf' (Finset.mem_filter.mp t.property).2
        (fun e => Finset.Icc e (Finset.univ : Edges n)) =
        Finset.Icc (t.val.biUnion id) Finset.univ := by
      ext g
      simp [Finset.mem_inf', Finset.mem_Icc, Finset.biUnion_subset_iff_forall_subset]
    rw [he, Finset.card_Icc_finset (Finset.subset_univ _)]
    simp
  · intro m
    let rowFree : Edges (m+1) := (Finset.univ.erase (0 : Fin (m+1))).product Finset.univ
    have hd : Disjoint (graphs (m+1) (m+1)) rowFree.powerset := by
      rw [Finset.disjoint_left]
      intro g hg hfree
      obtain ⟨p,hp,hpg⟩ := Finset.mem_biUnion.mp hg
      have hrows := (Finset.mem_filter.mp hp).2.2.1
      have hall : p.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hrows)
      have hzero : (0 : Fin (m+1)) ∈ p.image Prod.fst := by simp [hall]
      obtain ⟨e,he,he0⟩ := Finset.mem_image.mp hzero
      have hmem := (Finset.mem_powerset.mp hfree) ((Finset.mem_Icc.mp hpg).1 he)
      exact (Finset.mem_erase.mp (Finset.mem_product.mp hmem).1).1 he0
    have bound := Finset.card_le_univ ((graphs (m+1) (m+1)) ∪ rowFree.powerset)
    rw [Finset.card_union_of_disjoint hd] at bound
    simp [rowFree, Finset.card_erase_of_mem] at bound
    dsimp
    omega

end Proof_mo_354796

theorem OMA.solution : type_of% @OMA.S_mo_354796.main := Proof_mo_354796.main
