import Mathlib

/-!
# Chromatic number versus independence and clique numbers (little-o bound)

Source: https://mathoverflow.net/questions/262872

Credit: @max-otc

Claim: for every finite graph G, chi(G) = o(sqrt2^alpha(G) + sqrt2^omega(G)). The
little-o is read uniformly over all finite graphs: for every ε > 0 there is M such that every
finite graph with sqrt2^alpha + sqrt2^omega ≥ M satisfies chi ≤ ε * (sqrt2^alpha + sqrt2^omega).
The direction stated is the one the asker asks about (that the bound is true).
Not stated here: the follow-up question in the edit (chi ≤ sqrt2^r / r with r = alpha + omega).
-/

namespace OMA.S_mo_262872

open Classical in
/-- Independence number: the largest size of an independent set of a finite graph. -/
noncomputable def alpha {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))).sup Finset.card

open Classical in
/-- Clique number: the largest size of a clique of a finite graph. -/
noncomputable def omega {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.powerset.filter (fun s : Finset V => G.IsClique (s : Set V))).sup Finset.card

theorem main : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    M ≤ Real.sqrt 2 ^ alpha G + Real.sqrt 2 ^ omega G →
      ((G.chromaticNumber).toNat : ℝ) ≤ ε * (Real.sqrt 2 ^ alpha G + Real.sqrt 2 ^ omega G) := by
  sorry

end OMA.S_mo_262872
