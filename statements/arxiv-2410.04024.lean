import Mathlib

/-!
# Second largest maximal cliques in Paley graphs of square order

Source: https://arxiv.org/abs/2410.04024
Credit: Sudharsan Rajendiran

For an odd prime power `q`, the Paley graph `P(q^2)` has vertex set the finite field `F` with `q^2`
elements, two distinct vertices `a, b` being adjacent when `a - b` is a nonzero square. The paper
(Second largest maximal cliques in small Paley graphs of square order) recalls the conjecture that
the second largest maximal cliques in `P(q^2)` have size `(q + ε)/2`, where `q ≡ ε (mod 4)` with
`ε = ±1`, and split into two orbits under the full automorphism group whenever `q ≥ 25` (extra
cliques of this size occur for `q ∈ {9, 11, 13, 17, 19, 23}`). We state both parts for `q ≥ 25`,
reading the range `q ≥ 25` as applying to the whole conjecture.

Conventions: `F` is any finite field with `q^2` elements (all are isomorphic). Since `-1` is a
square in `F`, the adjacency is symmetric; we build the graph with `SimpleGraph.fromRel`, which
gives `a ≠ b ∧ (IsSquare (a - b) ∨ IsSquare (b - a))`, equivalent to the definition. A maximal
clique is a finset clique not strictly contained in another clique. The second largest maximal
clique size is the largest size of a maximal clique that is smaller than some other maximal clique
(an `sSup` of a finite set of naturals). Two cliques are in the same orbit if some graph
automorphism `φ : G ≃g G` maps one onto the other; splitting into two orbits means there are two
such cliques in different orbits and every such clique is in the orbit of one of them.
-/

namespace OMA.S_arxiv_2410_04024

/-- The Paley graph on a finite field `F`: distinct `a, b` are adjacent when `a - b` is a square
(equivalently `b - a`, when `-1` is a square). -/
def paley (F : Type*) [Field F] : SimpleGraph F :=
  SimpleGraph.fromRel fun a b => IsSquare (a - b)

/-- `C` is a maximal clique of `G`: a clique contained in no strictly larger clique. -/
def IsMaxlClique {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  G.IsClique (C : Set V) ∧ ∀ D : Finset V, G.IsClique (D : Set V) → C ⊆ D → C = D

/-- The size of the second largest maximal cliques: the largest size of a maximal clique which is
smaller than some maximal clique. -/
noncomputable def secondMaxlSize {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {s | ∃ C : Finset V, IsMaxlClique G C ∧ C.card = s ∧
    ∃ D : Finset V, IsMaxlClique G D ∧ s < D.card}

/-- `(q + ε)/2` where `q ≡ ε (mod 4)`, `ε = ±1`, for odd `q`. -/
def conjSize (q : ℕ) : ℕ := if q % 4 = 1 then (q + 1) / 2 else (q - 1) / 2

/-- `C` and `D` lie in the same orbit of the automorphism group of `G`. -/
def SameOrbit {V : Type*} (G : SimpleGraph V) (C D : Finset V) : Prop :=
  ∃ φ : G ≃g G, C.map φ.toEquiv.toEmbedding = D

theorem main :
    ∀ (q : ℕ) (F : Type) [Field F] [Fintype F], Fintype.card F = q ^ 2 → Odd q → 25 ≤ q →
      secondMaxlSize (paley F) = conjSize q ∧
        ∃ C₁ C₂ : Finset F, IsMaxlClique (paley F) C₁ ∧ C₁.card = conjSize q ∧
          IsMaxlClique (paley F) C₂ ∧ C₂.card = conjSize q ∧ ¬ SameOrbit (paley F) C₁ C₂ ∧
          ∀ C : Finset F, IsMaxlClique (paley F) C → C.card = conjSize q →
            SameOrbit (paley F) C₁ C ∨ SameOrbit (paley F) C₂ C := by
  sorry

end OMA.S_arxiv_2410_04024
