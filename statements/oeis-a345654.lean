import Mathlib

/-!
# OEIS A345654: Five prime neighbors on the hexagonal odd-number spiral

Source: https://oeis.org/A345654

Cell i is labeled 2i + 1. Ring 0 is the center, so the source's layer
number is the ring radius plus one. The stated regions are represented
by closed bounds in the odd labels.
-/

namespace OMA.S_oeis_a345654

def ringStart (r : ℕ) : ℕ := 1 + 3 * r * (r - 1)

def ring (i : ℕ) : ℕ := Nat.findGreatest (fun r => ringStart r ≤ i) i

def spiral (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0, 0)
  else
    let r := ring i
    let offset := i - ringStart r
    let side : ℤ := r
    let t : ℤ := ((offset % r : ℕ) : ℤ)
    match offset / r with
    | 0 => (side, 1 - side + t)
    | 1 => (side - t - 1, t + 1)
    | 2 => (-t - 1, side)
    | 3 => (-side, side - t - 1)
    | 4 => (-side + t + 1, -t - 1)
    | _ => (t + 1, -side)

def Neighbor (p q : ℤ × ℤ) : Prop :=
  let x := p.1 - q.1
  let y := p.2 - q.2
  max x.natAbs (max y.natAbs (x + y).natAbs) = 1

def label (i : ℕ) : ℕ := 2 * i + 1

def HasFive (i : ℕ) : Prop :=
  {j : ℕ | Neighbor (spiral i) (spiral j) ∧ (label j).Prime}.ncard = 5

def InRegion (i : ℕ) : Prop :=
  let k : ℤ := (ring i : ℤ) + 1
  let m : ℤ := label i
  (6 * k ^ 2 - 16 * k + 11 ≤ m ∧ m ≤ 6 * k ^ 2 - 14 * k + 9) ∨
    (6 * k ^ 2 - 10 * k + 5 ≤ m ∧ m ≤ 6 * k ^ 2 - 8 * k + 3)

theorem main :
    {i | HasFive i}.Infinite ∧
      ∀ i, HasFive i → label i ≠ 1 → label i ≠ 15 → InRegion i := by
  sorry

end OMA.S_oeis_a345654
