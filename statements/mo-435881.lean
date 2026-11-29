import Mathlib

/-!
# MathOverflow 435881: unimodality of the number of triangle-free graphs by edge count

Source: https://mathoverflow.net/questions/435881
Credit: Sudharsan Rajendiran

Let `f(n, e)` be the number of triangle-free graphs on `n` vertices with `e` edges. Conjecture:
`f(n, e)` is unimodal in `e`, i.e. for each `n` there is a mode `m = m(n)` such that
`f(n, e) ≤ f(n, e + 1)` if `e < m` and `f(n, e) ≥ f(n, e + 1)` if `e ≥ m`.

Conventions: graphs are labeled, i.e. simple graphs on the vertex set `Fin n` (this matches the
equivalent formulation in the question as the independence polynomial of the triangle hypergraph on
the vertex set of all pairs of `[n]`); triangle-free is `SimpleGraph.CliqueFree 3`. For example
`f(4, ·) = 1, 6, 15, 16, 3`.
-/

namespace OMA.S_mo_435881

open Classical in
/-- `f(n, e)`: the number of triangle-free simple graphs on `Fin n` with exactly `e` edges. -/
noncomputable def f (n e : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = e).card

theorem main :
    ∀ n : ℕ, ∃ m : ℕ, ∀ e : ℕ, (e < m → f n e ≤ f n (e + 1)) ∧ (m ≤ e → f n (e + 1) ≤ f n e) := by
  sorry

end OMA.S_mo_435881
