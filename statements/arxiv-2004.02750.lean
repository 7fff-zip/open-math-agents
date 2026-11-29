import Mathlib

/-!
# Highly symmetric Hamilton decompositions of even hypercubes

Source: arXiv:2004.02750
Credit: @jarrettbranch

A Hamilton decomposition of a graph partitions its edges into spanning cycles. The hypercube
`Q_{2n}` has one; the paper constructs, for `n = 2^a 3^b`, a decomposition that is *highly symmetric
in the sense that every cycle can be derived from every other cycle just by permuting the axes*, and
writes: *We conjecture that a similar decomposition exists for every n.*

Conventions:
* `Q_{2n}` has vertices `Fin (2n) → Bool`, two vertices adjacent iff they differ in exactly one
  coordinate. A permutation `τ` of the axes acts on vertices by `v ↦ v ∘ τ⁻¹`, and on edges through
  `Sym2.map`.
* The decomposition consists of `n` Hamilton cycles; "derived from each other by permuting axes" is
  stated as: there is one Hamilton cycle `C` (as an edge set) and permutations `τ_1, …, τ_n` of the
  axes whose images of `C` are pairwise disjoint and together cover all edges.
* `main` states the conjecture for every `n ≥ 1`.
-/

namespace OMA.S_arxiv_2004_02750

/-- The hypercube `Q_m`. -/
def Q (m : ℕ) : SimpleGraph (Fin m → Bool) :=
  SimpleGraph.fromRel fun v w => ((Finset.univ.filter fun i => v i ≠ w i).card = 1)

/-- The action of an axis permutation on vertices. -/
def act {m : ℕ} (τ : Equiv.Perm (Fin m)) (v : Fin m → Bool) : Fin m → Bool := v ∘ τ.symm

/-- The conjecture of arXiv:2004.02750. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ (u : Fin (2 * n) → Bool) (p : (Q (2 * n)).Walk u u),
    p.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
      (∀ i j, i ≠ j → Disjoint (p.edges.toFinset.image (Sym2.map (act (τ i))))
        (p.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
      ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ p.edges.toFinset.image (Sym2.map (act (τ i))) := by
  sorry

end OMA.S_arxiv_2004_02750
