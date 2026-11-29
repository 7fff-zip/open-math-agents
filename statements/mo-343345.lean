import Mathlib

/-!
# MathOverflow 343345: number of solutions in Sixy Sudoku

Source: https://mathoverflow.net/questions/343345 (CC BY-SA).

Question (first of three): Sixy Sudoku is played on a 6 × 6 grid; a filled grid must contain each
of the digits 1–6 exactly once in each 1 × 6 row, each 6 × 1 column, each of the six 2 × 3 shaded
rectangles and each of the six 3 × 2 outlined rectangles. Given a grid with no initial filled
cells, how many valid filled grids K exist (up to digit-permutation symmetry)?

The answer posted on MathOverflow reports, from a backtracking computer search, that there are
1936 completions of a first row 1 2 3 4 5 6, i.e. K = 1936. Only this first question is formalized
here (the other two ask for the minimum number of clues forcing a unique solution and for the
number of such clue placements).

Formalization notes:
* Rows, columns and digits are indexed by `Fin 6` (digit d stands for d + 1); a grid is a map
  `g : Fin 6 → Fin 6 → Fin 6`, `g r c` being the digit in row r, column c.
* The 2 × 3 shaded rectangles are the blocks of cells with equal (r / 2, c / 3) and the 3 × 2
  outlined rectangles the blocks with equal (r / 3, c / 2). Two distinct cells are `Peer`s when
  they share a row, a column, a shaded rectangle or an outlined rectangle.
* Every row, column and rectangle has exactly six cells, so "each digit appears exactly once in
  each of them" is the same as "peers carry different digits"; this is `Valid`.
* Two grids are digit-permutation equivalent (`DigitEquiv`) when one is obtained from the other by
  applying a permutation σ of the six digits to every cell.
* `main`: the number of equivalence classes of valid grids (the number of distinct sets
  {h | h is valid and equivalent to g}, g valid) is 1936; also the total number of valid grids is
  6! · 1936 = 1393920 (`Set.ncard`; both sets are finite).
-/

namespace OMA.S_mo_343345

/-- A filled 6 × 6 grid: `g r c` is the digit in row `r`, column `c`. -/
abbrev Grid := Fin 6 → Fin 6 → Fin 6

/-- Distinct cells sharing a row, a column, a 2 × 3 shaded rectangle or a 3 × 2 outlined
rectangle. -/
def Peer (r c r' c' : Fin 6) : Prop :=
  (r, c) ≠ (r', c') ∧
    (r = r' ∨ c = c' ∨ ((r : ℕ) / 2 = (r' : ℕ) / 2 ∧ (c : ℕ) / 3 = (c' : ℕ) / 3) ∨
      ((r : ℕ) / 3 = (r' : ℕ) / 3 ∧ (c : ℕ) / 2 = (c' : ℕ) / 2))

/-- A valid filled Sixy Sudoku grid. -/
def Valid (g : Grid) : Prop := ∀ r c r' c' : Fin 6, Peer r c r' c' → g r c ≠ g r' c'

/-- `h` is obtained from `g` by permuting the digits. -/
def DigitEquiv (g h : Grid) : Prop := ∃ σ : Equiv.Perm (Fin 6), ∀ r c, h r c = σ (g r c)

/-- There are K = 1936 valid Sixy Sudoku grids up to digit permutation, and 6! · 1936 in all. -/
theorem main :
    ((fun g => {h : Grid | Valid h ∧ DigitEquiv g h}) '' {g : Grid | Valid g}).ncard = 1936 ∧
      {g : Grid | Valid g}.ncard = 1393920 := by
  sorry

end OMA.S_mo_343345
