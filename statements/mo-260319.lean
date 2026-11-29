import Mathlib

/-!
# MO 260319: intersections of vertex cut sets in bipartite graphs

Source: https://mathoverflow.net/questions/260319
Credit: Sudharsan Rajendiran

Let `G` be a graph on `[n]` and let `c(S)` be the number of connected components of `G - S`.
A subset `S ⊆ [n]` is a cut set if `c(S \ {i}) < c(S)` for every `i ∈ S` (so `∅` is a cut set).
The question asks: if `G` is bipartite and `c(S) = |S| + 1` for every cut set `S`, is the
intersection of any two cut sets again a cut set? We state the affirmative answer (checked for
all labeled graphs with at most 6 vertices).

Conventions: `[n]` is `Fin n`, `G - S` is the induced graph on the complement of `S`, and `c(S)`
is the number of its connected components (`Nat.card` of `ConnectedComponent`). Bipartite means
`G.Colorable 2`.
-/

namespace OMA.S_mo_260319

/-- `c(S)`: the number of connected components of `G - S`. -/
noncomputable def c {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent

/-- `S` is a cut set of `G`. -/
def IsCutSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, c G (S.erase i) < c G S

theorem main :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.Colorable 2 →
      (∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1) →
      ∀ S T : Finset (Fin n), IsCutSet G S → IsCutSet G T → IsCutSet G (S ∩ T) := by
  sorry

end OMA.S_mo_260319
