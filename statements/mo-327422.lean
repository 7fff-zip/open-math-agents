import Mathlib

/-!
# MathOverflow 327422: Hooks, monomers, dimers and Young diagrams, Part II

Source: https://mathoverflow.net/questions/327422
Credit: Sudharsan Rajendiran

Tile the Young diagram of the `k × n` rectangle (`k` rows of length `n`) by monomers and dimers and put
the hook length `h` into every cell. A monomer on a cell has weight `h` of that cell, a dimer has weight
the product of the hook lengths of its two cells, and a tiling has weight the SUM of the weights of its
pieces. Let `b_{n,k}` be the total weight of all tilings and `G_k(x) = ∑_n b_{n,k} x^n`. The question
asks whether every `G_k` is a rational function, and records (from a comment) that
`G_1(x) = x(1 + x + 5x^3 - 3x^4)/(1 - x - x^2)^4`. We state both: rationality of `G_k` for all `k ≥ 1`,
and the formula for `G_1` as a power-series identity over `ℚ` with the denominator multiplied across.

Conventions: cells are `(i, j) : Fin k × Fin n` (row `i`, column `j`, 0-indexed), with hook length
`(n - j) + (k - i) - 1`; a tiling is a set of pairwise disjoint dominoes, the remaining cells being
monomers; `b_{0,k} = 0` (the empty tiling has weight `0`). Rational means `G_k · Q = P` for polynomials
`P, Q` with `Q(0) ≠ 0`.
-/

namespace OMA.S_mo_327422

/-- The hook length of cell `(i, j)` of the `k × n` rectangle. -/
def hook (k n : ℕ) (c : Fin k × Fin n) : ℕ :=
  (n - (c.2 : ℕ)) + (k - (c.1 : ℕ)) - 1

/-- `D` is a dimer: two horizontally or vertically adjacent cells. -/
def IsDomino {k n : ℕ} (D : Finset (Fin k × Fin n)) : Prop :=
  ∃ x y : Fin k × Fin n, D = {x, y} ∧
    ((x.1 = y.1 ∧ (x.2 : ℕ) + 1 = y.2) ∨ (x.2 = y.2 ∧ (x.1 : ℕ) + 1 = y.1))

/-- A monomer-dimer tiling, given by its set of pairwise disjoint dimers. -/
def IsTiling {k n : ℕ} (T : Finset (Finset (Fin k × Fin n))) : Prop :=
  (∀ D ∈ T, IsDomino D) ∧ ∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E

/-- The weight of a tiling: hook lengths of the monomers plus products of hook lengths over dimers. -/
def weight {k n : ℕ} (T : Finset (Finset (Fin k × Fin n))) : ℕ :=
  (∑ c ∈ Finset.univ.filter (fun c => ∀ D ∈ T, c ∉ D), hook k n c) +
    ∑ D ∈ T, ∏ c ∈ D, hook k n c

/-- `b n k`: the total weight of all monomer-dimer tilings of the `k × n` rectangle. -/
noncomputable def b (n k : ℕ) : ℕ := by
  classical
  exact ∑ T ∈ (Finset.univ : Finset (Finset (Finset (Fin k × Fin n)))).filter IsTiling, weight T

open PowerSeries in
theorem main :
    (∀ k : ℕ, 1 ≤ k → ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧
      PowerSeries.mk (fun n => (b n k : ℚ)) * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ)) ∧
    PowerSeries.mk (fun n => (b n 1 : ℚ)) * (1 - X - X ^ 2) ^ 4 =
      X * (1 + X + 5 * X ^ 3 - 3 * X ^ 4) := by
  sorry

end OMA.S_mo_327422
