import Mathlib

/-!
# Congruent polyomino tilings of a square of prime side

Source: https://mathoverflow.net/questions/487157/is-there-only-one-way-to-dissect-a-p-times-p-square-into-p-congruent-p-omi.
Cells share a side at Manhattan distance one. Congruences allow a
translation, independent changes of coordinate signs, and interchange
of the coordinates. A straight piece of size `p` in this board fills
an entire row or column, so bars of different directions would overlap.
-/

namespace OMA.S_mo_487157

abbrev Cell := ℤ × ℤ

def SideConnected (piece : Finset Cell) : Prop :=
  piece.Nonempty ∧ ∀ x ∈ piece, ∀ y ∈ piece,
    Relation.ReflTransGen (fun a b : Cell =>
      a ∈ piece ∧ b ∈ piece ∧ |a.1 - b.1| + |a.2 - b.2| = 1) x y

def Congruent (first second : Finset Cell) : Prop :=
  ∃ (shift : Cell) (sx sy : ℤ) (swap : Bool),
    (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
    ∀ y : Cell, y ∈ second ↔
      ∃ x ∈ first,
        let coords := if swap then (x.2, x.1) else x
        y = (shift.1 + sx * coords.1, shift.2 + sy * coords.2)

def Straight (piece : Finset Cell) : Prop :=
  (∃ x : ℤ, ∀ z ∈ piece, z.1 = x) ∨ (∃ y : ℤ, ∀ z ∈ piece, z.2 = y)

theorem main :
    ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p.Prime →
      (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
      (∀ i j, Congruent (tiles i) (tiles j)) →
      (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
      (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
        0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
      ∀ i, Straight (tiles i) := by
  sorry

end OMA.S_mo_487157
