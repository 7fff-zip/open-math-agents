import Mathlib

/-!
# MathOverflow 471424: Minimum number of possible proper colorings

Source: https://mathoverflow.net/questions/471424
Credit: Sudharsan Rajendiran

A proper edge coloring gives adjacent edges distinct colors. The asker guesses that every graph with
`2k - 2` edges admitting a proper `k`-edge-coloring has at least `k! (k-2)!` proper `k`-edge-colorings,
and more generally asks whether every graph with `k + s` edges (`0 < s ≤ k - 2`) admitting a proper
`k`-edge-coloring has at least `k! (k-2)_s` of them, where `(m)_s = m (m-1) ... (m-s+1)`. We state the
general claim (the case `s = k - 2` is the first one).

Conventions: finite simple graphs; proper `k`-edge-colorings are colorings of the line graph with
`Fin k`. The phrase more than is read as at least: for `s = 1` the bound is attained (a `k`-star with an
edge joining two leaves has exactly `k! (k-2)` proper colorings).
-/

namespace OMA.S_mo_471424

/-- The number of proper `k`-edge-colorings of `G`. -/
noncomputable def numEdgeColorings {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (G.lineGraph.Coloring (Fin k))

theorem main :
    ∀ k s : ℕ, 0 < s → s ≤ k - 2 → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.edgeSet.ncard = k + s → G.lineGraph.Colorable k →
        k.factorial * (k - 2).descFactorial s ≤ numEdgeColorings G k := by
  sorry

end OMA.S_mo_471424
