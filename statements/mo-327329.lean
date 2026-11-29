import Mathlib

/-!
# Hooks, monomers and dimers on a bar: rationality of the generating function

Source: https://mathoverflow.net/questions/327329
Credit: Sudharsan Rajendiran

Tile the `1 × n` bar `Y_n` with monomers and dimers. A monomer covering a cell has weight the hook
length of that cell; a dimer has weight the product of the hook lengths of its two cells; the weight
of a tiling is the sum of the weights of its tiles, and `b_n` is the total weight over all tilings
(`b_1 = 1, b_2 = 5, b_3 = 18, b_4 = 59, b_5 = 162`). The question asks whether
`G(x) = ∑_n b_n x^n` is a rational function; we state that it is.

Conventions: the cells of `Y_n` are `0, ..., n-1` from left to right and the hook length of cell `i`
is `n - i`. A tiling is a list of tile sizes in `{1, 2}` with sum `n`, read from the left;
`b_0 = 0` (the empty tiling has weight `0`). Rationality: `G · Q = P` for polynomials `P, Q` over
`ℚ` with `Q(0) ≠ 0`.
-/

namespace OMA.S_mo_327329

/-- All tilings of a bar of length `n` by monomers (`1`) and dimers (`2`), read from the left. -/
def tilings : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | n + 2 => (tilings (n + 1)).map (List.cons 1) ++ (tilings n).map (List.cons 2)

/-- The weight of the tiles `l` placed from cell `s` on in the bar of length `n`. -/
def weight (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | t :: l, s => (if t = 1 then n - s else (n - s) * (n - (s + 1))) + weight n l (s + t)

/-- `b_n`: the total weight of all monomer-dimer tilings of the bar `Y_n`. -/
def b (n : ℕ) : ℕ :=
  ((tilings n).map fun l => weight n l 0).sum

open PowerSeries in
theorem main :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧
      (PowerSeries.mk fun n => (b n : ℚ)) * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) := by
  sorry

end OMA.S_mo_327329
