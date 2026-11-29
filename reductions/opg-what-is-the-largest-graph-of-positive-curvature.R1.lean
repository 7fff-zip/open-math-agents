import OMAStatements.S_opg_what_is_the_largest_graph_of_positive_curvature

/-!
# Reduction `opg-what-is-the-largest-graph-of-positive-curvature.R1`

The largest graph of everywhere positive combinatorial curvature (minimum degree 3, not a prism
or an antiprism) has exactly 208 vertices. The statement is `IsGreatest`, so it splits into its
two published halves:

* `H1` (existence): there is such a graph on 208 vertices. Source: R. Nicholson and J. Sneddon,
  *New graphs with thinly spread positive combinatorial curvature*, New Zealand J. Math. 41
  (2011), 39-43 (the 208-vertex example). A finite check once the graph is written down.
* `H2` (upper bound): every such graph has at most 208 vertices. Source: L. Ghidelli, *On the
  largest planar graphs with everywhere positive combinatorial curvature*, J. Combin. Theory
  Ser. B, doi:10.1016/j.jctb.2022.08.009, Theorem 3.1: every planar PCC graph has at most 208
  vertices (https://arxiv.org/abs/1708.08502). As here, the paper takes simple connected graphs
  2-cell embedded in the sphere and counts a face by its boundary steps with multiplicity.

Each hypothesis is one half of the `IsGreatest` statement and neither mentions the other; `H1` is
a single explicit example, `H2` is the cited extremal theorem. Nothing is tested numerically.
-/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Nicholson and Sneddon (2011): a graph of positive combinatorial curvature on 208 vertices. -/
def H1 : Prop := ∃ G : SimpleGraph (Fin 208), IsPCC G

/-- Ghidelli, Theorem 3.1: such a graph has at most 208 vertices. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPCC G → n ≤ 208

theorem main : H1 → H2 → type_of% @OMA.S_opg_what_is_the_largest_graph_of_positive_curvature.main := by
  intro h1 h2
  exact ⟨h1, fun n ⟨G, hG⟩ => h2 n G hG⟩

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1
