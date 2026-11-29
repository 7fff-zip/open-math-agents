import Mathlib

/-!
# A241671: Where zeros occur in A065806

Source: https://oeis.org/A241671
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a241671

-- At step i, the program in A065806 outputs j+1 and swaps positions i and j.
def jump (b : ℤ → ℤ) (i : ℤ) : ℤ := b i - b (i - 1)

def board : ℕ → ℤ → ℤ
  | 0 => id
  | i + 1 => fun x =>
    let b := board i
    let j := jump b i
    if x = i then b j else if x = j then b i else b x

-- A065806 has offset 1: step i produces the term with index i+1.
def a065806 (k : ℕ) : ℤ := jump (board (k - 1)) (↑(k - 1) : ℤ) + 1

-- A241671 enumerates precisely the positive indices k with A065806(k)=0.
theorem main : ∀ k : ℕ, 1 ≤ k → a065806 k = 0 → a065806 (k - 1) = (k : ℤ) := by
  sorry

end OMA.S_oeis_a241671
