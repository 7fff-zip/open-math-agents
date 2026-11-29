import Mathlib

/-!
# Nine distances for three-dimensional Kronecker sequences

Source: https://arxiv.org/abs/2009.08444 (Alan Haynes and Jens Marklof, "A five distance
theorem for Kronecker sequences"). After Theorem 1, which gives the bound `13` in dimension
three, the authors write: "we conjecture that `g_N(α, L) ≤ 9` for `d = 3`".

Setting, following Section 1 of the paper:
* `L` is a unimodular lattice in `ℝ³`, written `L = A ℤ³` with `|det A| = 1`.
* `S_N(α, L) = {ξ_n = nα + L | 1 ≤ n ≤ N}` on the torus `𝕋³ = ℝ³ / L`, for `α ∈ ℝ³`, with
  multiple occurrences removed.
* `δ_{n,N}` is the distance from `ξ_n` to its nearest neighbor in `S_N` for the standard flat
  Riemannian metric on `𝕋³`, which is `d(x + L, y + L) = min_{ℓ ∈ L} ‖x - y - ℓ‖` with the
  Euclidean norm. The neighbors of `ξ_n` are the points `ξ_m` different from `ξ_n`, that is,
  those at positive torus distance.
* `g_N(α, L)` is the number of distinct values `δ_{n,N}`. Points that coincide have the same
  nearest-neighbor distance, so removing multiple occurrences does not change this number. A
  point with no other point of `S_N` (only possible when `S_N` is a single point) has no
  nearest neighbor and contributes no distance.

Credit: @Evyrrun
-/

namespace OMA.S_arxiv_2009_08444

/-- The Euclidean norm on `ℝ³`. -/
noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- The flat torus distance from `v + L` to `0 + L`, where `L = A ℤ³`. -/
noncomputable def torusDist (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  sInf (Set.range fun z : Fin 3 → ℤ => euclidNorm (v - A.mulVec (fun i => (z i : ℝ))))

/-- The distance from `ξ_n = nα + L` to its nearest neighbor among `ξ_1, …, ξ_N`. -/
noncomputable def nearestDist (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) (N n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ m ∈ Finset.Icc 1 N, r = torusDist A (((m : ℝ) - n) • α) ∧ 0 < r}

/-- The set of nearest-neighbor distances `δ_{n,N}` of `S_N(α, L)`. -/
def distances (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ) (N : ℕ) : Set ℝ :=
  {r : ℝ | ∃ n ∈ Finset.Icc 1 N,
    (∃ m ∈ Finset.Icc 1 N, 0 < torusDist A (((m : ℝ) - n) • α)) ∧ r = nearestDist A α N n}

theorem main :
    ∀ (A : Matrix (Fin 3) (Fin 3) ℝ), |A.det| = 1 →
      ∀ (α : Fin 3 → ℝ) (N : ℕ), (distances A α N).encard ≤ 9 := by
  sorry

end OMA.S_arxiv_2009_08444
