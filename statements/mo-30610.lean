import Mathlib

/-!
# What matrix groups can be embedded in Sp_4?

Source: https://mathoverflow.net/questions/30610/what-matrix-groups-can-be-embedded-in-sp-4
Credit: @xor2k

The question (MathOverflow 30610) first describes an exotic embedding of
SL_2(R) in Sp_4(R) and then asks:
  I am interested in an exhaustive list of possibilities to embed
  other matrix groups and their direct products in $Sp_4(\mathbb R)$ (or $PSp_4(\mathbb R)$).
  For example, can the direct product of two copies of $SL_2(\mathbb R)$ be embedded?

What is stated: the answer YES to the one precise question of the post, the last sentence above:
there is an embedding of SL_2(R) x SL_2(R) into Sp_4(R). The request for an exhaustive list is
open-ended and is not stated; the exotic embedding of SL_2(R) described in the post is a premise
and is not stated either.

Where it is settled: the answer on the page (score 2) gives the embedding: one copy of SL_2(R)
acts on one symplectic plane of R^4, the other copy on the complementary symplectic plane.

Conventions and reading choices:
* Sp_4(R) is `Matrix.symplecticGroup (Fin 2) ℝ`: the real matrices `A` indexed by
  `Fin 2 ⊕ Fin 2` (that is, 4 x 4 matrices) with `A * J * Aᵀ = J`, where
  `J = fromBlocks 0 (-1) 1 0` is the standard skew-symmetric matrix with 2 x 2 blocks
  (equivalently `Aᵀ * J * A = J`, Mathlib lemma `SymplecticGroup.mem_iff'`).
* SL_2(R) is `Matrix.SpecialLinearGroup (Fin 2) ℝ`; the direct product is the product group.
* Embedded: there is a group homomorphism `f` from the product into Sp_4(R) that is injective
  and, as a map to the 4 x 4 real matrices, a closed topological embedding (both groups carry
  their usual topologies as subspaces of matrix spaces, the product the product topology).
  This is the reading as Lie groups (a continuous injective homomorphism onto a closed
  subgroup, homeomorphic onto its image); it is stronger than the purely group-theoretic
  reading (an injective homomorphism), which it implies.
-/

namespace OMA.S_mo_30610

/-- The direct product of two copies of `SL_2(ℝ)` embeds into `Sp_4(ℝ)`, as groups and as
topological groups (closed embedding). -/
theorem main :
    ∃ f : Matrix.SpecialLinearGroup (Fin 2) ℝ × Matrix.SpecialLinearGroup (Fin 2) ℝ →*
        Matrix.symplecticGroup (Fin 2) ℝ,
      Function.Injective f ∧
        Topology.IsClosedEmbedding
          (fun p => ((f p : Matrix.symplecticGroup (Fin 2) ℝ) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) := by
  sorry

end OMA.S_mo_30610
