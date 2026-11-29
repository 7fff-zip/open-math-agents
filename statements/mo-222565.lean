import Mathlib

/-!
# MO 222565: domino tilings of the straight versus the L-shaped triomino

Source: https://mathoverflow.net/questions/222565
Credit: Sudharsan Rajendiran

`I_n` is the straight triomino made of three `2n × 2n` squares in a row, and `L_n` is the
L-shaped triomino made of three `2n × 2n` squares. The question asks whether `I_n` always has at
least as many domino tilings as `L_n` (the asker computed `L_1 = 12`, `I_1 = 13`,
`L_2 = 128832`, `I_2 = 145601`). We state: for every `n`, the number of domino tilings of `L_n`
is at most that of `I_n` (for `n = 0` both regions are empty and the claim is trivial).

Conventions: a region is a finite set of unit cells `(x, y) ∈ ℕ × ℕ`. `I_n` is
`[0, 6n) × [0, 2n)` and `L_n` is `[0, 4n) × [0, 2n) ∪ [0, 2n) × [2n, 4n)`. A domino tiling of a
region `R` is encoded as a fixed-point-free involution `f` of the cells of `R` such that every
cell `c` is edge-adjacent to its partner `f c`; such involutions correspond bijectively to domino
tilings (each domino is a pair `{c, f c}`).
-/

namespace OMA.S_mo_222565

/-- Two unit cells are edge-adjacent. -/
def Adj (c d : ℕ × ℕ) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨
    (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- The straight triomino `I_n` of three `2n × 2n` squares in a row. -/
def IShape (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (6 * n) ×ˢ Finset.range (2 * n)

/-- The L-shaped triomino `L_n` of three `2n × 2n` squares. -/
def LShape (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (4 * n) ×ˢ Finset.range (2 * n) ∪
    Finset.range (2 * n) ×ˢ Finset.Ico (2 * n) (4 * n)

/-- Domino tilings of a region `R`, as involutions pairing each cell with an adjacent cell. -/
def Tilings (R : Finset (ℕ × ℕ)) : Set (R → R) :=
  {f | ∀ c : R, Adj (f c).1 c.1 ∧ f (f c) = c}

/-- The number of domino tilings of a region. -/
noncomputable def numTilings (R : Finset (ℕ × ℕ)) : ℕ :=
  Nat.card (Tilings R)

theorem main :
    ∀ n : ℕ, numTilings (LShape n) ≤ numTilings (IShape n) := by
  sorry

end OMA.S_mo_222565
