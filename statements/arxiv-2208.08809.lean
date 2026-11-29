import Mathlib

/-!
# Locally irregular chromatic index of doubled graphs

Source: https://arxiv.org/abs/2208.08809
Credit: @max-otc

Claim: for every connected simple graph G not isomorphic to K_2, the multigraph obtained by doubling each edge has a locally irregular edge coloring with at most 2 colors (lir ≤ 2).
Conventions: G is a simple graph on Fin n. Each edge uv has two parallel copies, indexed by Fin 2. A coloring assigns a Bool color to each copy. A color class is locally irregular if any two vertices joined by a copy of that color have different degrees in that color. An unused color class is empty, hence vacuously locally irregular.
-/

namespace OMA.S_arxiv_2208_08809

open Classical in
/-- Degree of vertex v in color b: the number of edge copies at v with color b. -/
noncomputable def colDeg {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2 → Bool)
    (b : Bool) (v : Fin n) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => G.Adj v w),
    (Finset.univ.filter (fun i : Fin 2 => c s(v, w) i = b)).card

/-- Every connected graph not isomorphic to K_2 has a 2-coloring of its doubled edges
in which each color class is locally irregular. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v := by
  sorry

end OMA.S_arxiv_2208_08809
