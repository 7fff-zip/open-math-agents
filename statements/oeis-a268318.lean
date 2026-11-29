import Mathlib

/-!
# A268318: sums and voids of the Fibonacci diagonal path.

Source: https://oeis.org/A268318
Credit: @Aryan-Poonacha

Use the corner-to-corner diagonal in the illustration linked from A268317.
Within each row the first cell is occupied, and each internal vertical grid
line crossed strictly inside that row starts one more occupied cell. A line
at column j crosses at height j*h/w. At a row boundary it starts the first
cell of the next row, so it is excluded from the additional crossings.
Transposing the grid gives the column counts. The first difference of the
half-voids is written after multiplying by two.
-/

namespace OMA.S_oeis_a268318

def diagonalRow (h w r : ℕ) : ℕ :=
  if w = 0 then 0 else 1 +
    (((Finset.Ioo 0 w).filter (fun j => ¬ w ∣ j*h)).filter (fun j => j*h/w = r)).card

def total (h w : ℕ) : ℕ := ∑ r ∈ Finset.range h, diagonalRow h w r

def voids (n : ℕ) : ℕ :=
  Nat.fib (n+1) * Nat.fib n - total (Nat.fib (n+1)) (Nat.fib n)

theorem main : ∀ n : ℕ,
    total (Nat.fib (n+1)) (Nat.fib n) = Nat.fib (n+2)-1 ∧
    total (Nat.fib n) (Nat.fib (n+1)) = Nat.fib (n+2)-1 ∧
    voids (n+1) = voids n + 2 * (Nat.fib (n+1)).choose 2 := by
  sorry

end OMA.S_oeis_a268318
