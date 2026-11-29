import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1

/-!
# Sands–Sauer–Woodrow for 3 colours: split off transitive tournaments

H1 is the case where the tournament has no directed triangle, i.e. it is transitive. A vertex of
maximum out-degree then beats every other vertex (otherwise some `w → v` would beat `v` and
everything `v` beats, contradicting maximality), so it reaches each `w` by a single arc, which is
monochromatic. H2 is the remaining case: the tournament contains a directed triangle.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- Transitive tournaments (no directed triangle). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

/-- The remaining case: the tournament contains a directed triangle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1.H2 := by
  intro h1 h2 V _ _ G col hT hv
  by_cases h : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact h2 V G col hT hv h
  · exact h1 V G col hT hv h

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1
