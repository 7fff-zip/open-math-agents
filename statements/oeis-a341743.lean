import Mathlib

/-!
# OEIS A341743: labeled Eulerian graphs with n vertices and k edges

Source: https://oeis.org/A341743
Credit: Sudharsan Rajendiran

T(n,k) is the number of labeled Eulerian graphs (connected graphs with every vertex of even degree)
with `n` vertices and `k` edges. The entry (Petros Hadjicostas, Feb 2021) conjectures
`T(n,n+1) = n! * (n-4)/8` for `n >= 4`. We state it over `ℚ`.

Conventions: a labeled graph on `n` vertices is `G : SimpleGraph (Fin n)`; connected is
`SimpleGraph.Connected` (which requires a nonempty vertex set, so `T(0,0) = 0` as in the entry);
the degree of `v` is the cardinality of its neighbor set; the number of edges is the cardinality of
the edge set.
-/

namespace OMA.S_oeis_a341743

/-- T(n,k): the number of connected simple graphs on vertex set `Fin n` with `k` edges in which
every vertex has even degree. -/
noncomputable def T (n k : ℕ) : ℕ :=
  {G : SimpleGraph (Fin n) |
    G.Connected ∧ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = k}.ncard

theorem main : ∀ n : ℕ, 4 ≤ n → (T n (n + 1) : ℚ) = (n.factorial : ℚ) * ((n : ℚ) - 4) / 8 := by
  sorry

end OMA.S_oeis_a341743
