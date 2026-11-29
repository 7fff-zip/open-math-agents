import Mathlib

/-!
# Triangles in a graph with given clique number

Source: https://mathoverflow.net/questions/122416

Question (MathOverflow 122416). Turán's theorem says that a graph with `n` vertices, `m` edges
and clique number `r` has `2m ≤ (r - 1) n² / r`. If `t` denotes the number of triangles, is there a
similar upper bound for `t` in terms of `r` and `n` (and/or `m`), for `r ≥ 3`?

`main` states the sharp answer given on the page (Zykov's theorem for triangles): a graph on `n`
vertices with clique number at most `r` has at most `C(r, 3) · (n / r)³` triangles. (This is
attained by the balanced complete `r`-partite Turán graph when `r ∣ n`, so it is the exact analogue
of Turán's bound.)

Translation choices:
* Graphs are simple graphs on `Fin n`; "clique number at most `r`" is `G.CliqueFree (r + 1)`
  (this includes clique number exactly `r`, and only strengthens the statement), with `r ≥ 1`.
* The number of triangles is the number of `3`-cliques, `(G.cliqueFinset 3).card`.
-/

namespace OMA.S_mo_122416

open SimpleGraph

open Classical in
/-- Zykov's bound: a `K_{r+1}`-free graph on `n` vertices has at most `C(r,3) (n/r)³` triangles. -/
theorem main : ∀ (n r : ℕ), 1 ≤ r → ∀ G : SimpleGraph (Fin n), G.CliqueFree (r + 1) →
    ((G.cliqueFinset 3).card : ℝ) ≤ (r.choose 3 : ℝ) * ((n : ℝ) / r) ^ 3 := by
  sorry

end OMA.S_mo_122416
