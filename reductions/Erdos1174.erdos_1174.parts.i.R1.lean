import FormalConjectures.ErdosProblems.«1174»

-- Reduction Erdos1174.erdos_1174.parts.i.R1 of Erdős Problem 1174 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Relation-based `Sym2`-free and `CliqueFree`-free reduction of Erdős Problem 1174 (i)

Unpacking `SimpleGraph V`, `G.CliqueFree 4`, and unordered-pair colorings `c : Sym2 V → ℕ` into an
irreflexive symmetric binary relation `E : V → V → Prop` with no four pairwise-adjacent vertices
and symmetric two-argument colorings `c : V → V → ℕ` (`∀ u v, c u v = c v u`) eliminates
`SimpleGraph`, `CliqueFree`, `Finset`, and `Sym2` completely.
-/

namespace OMA.R_Erdos1174_erdos_1174_parts_i_R1

/-- Bridge: constructing `SimpleGraph V` from a symmetric irreflexive relation `E`, unpacking
`CliqueFree 4` via 4-element `Finset.card_eq_four` elimination, and evaluating `Sym2` colorings
symmetrically reduce `Erdos1174.erdos_1174.parts.i` to plain binary relations. -/
def H1 : Prop :=
  (∃ (V : Type) (E : V → V → Prop),
    (∀ u v, E u v → E v u) ∧
    (∀ u, ¬ E u u) ∧
    (∀ a b c d : V, E a b → E a c → E a d → E b c → E b d → ¬ E c d) ∧
    ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧ c x y = c y z ∧ c y z = c x z) →
  ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ∀ c : Sym2 V → ℕ, ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)

/-- Open core: there exists a type `V` with a symmetric irreflexive relation `E` containing no
4-clique such that every symmetric coloring `c : V → V → ℕ` contains a monochromatic triangle. -/
def H2 : Prop :=
  ∃ (V : Type) (E : V → V → Prop),
    (∀ u v, E u v → E v u) ∧
    (∀ u, ¬ E u u) ∧
    (∀ a b c d : V, E a b → E a c → E a d → E b c → E b d → ¬ E c d) ∧
    ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧ c x y = c y z ∧ c y z = c x z

theorem main : H1 → H2 → type_of% @Erdos1174.erdos_1174.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1174_erdos_1174_parts_i_R1
