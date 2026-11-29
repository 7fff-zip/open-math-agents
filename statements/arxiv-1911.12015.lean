import Mathlib

/-!
# Is the Poljak–Rödl function bounded?

Source: arXiv:1911.12015
Credit: @jarrettbranch

For graphs `G, H`, the (tensor) product `G × H` has vertex set `V(G) × V(H)`, with `(x, y) ∼ (x', y')`
iff `x ∼ x'` in `G` and `y ∼ y'` in `H`. The Poljak–Rödl function is
`f(n) = min{χ(G × H) : χ(G) = χ(H) = n}`. Hedetniemi's conjecture (`f(n) = n`) was disproved by
Shitov; the paper notes: *it is unknown whether f(n) is bounded by a constant.*

Conventions:
* Graphs are finite simple graphs on `Fin a`, `Fin b`; `χ` is `SimpleGraph.chromaticNumber` (in
  `ℕ∞`).
* `main` states that `f` is bounded: for some `C`, every `n` admits `G, H` with `χ(G) = χ(H) = n`
  and `χ(G × H) ≤ C`. A disproof shows `f(n) → ∞`.
-/

namespace OMA.S_arxiv_1911_12015

/-- The tensor product of two graphs. -/
def tensor {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) :=
  SimpleGraph.fromRel fun p q => G.Adj p.1 q.1 ∧ H.Adj p.2 q.2

/-- The Poljak–Rödl function is bounded. -/
theorem main : ∃ C : ℕ, ∀ n : ℕ, ∃ (a b : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b)),
    G.chromaticNumber = n ∧ H.chromaticNumber = n ∧ (tensor G H).chromaticNumber ≤ C := by
  sorry

end OMA.S_arxiv_1911_12015
