import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs

/-!
# Determinant arising in a problem from probability

Source: https://mathoverflow.net/questions/310155
Credit: @marcusbuffett

The indices are positive because the specified fraction is undefined at
zero. The criterion below uses only integer powers and products and also
covers coincident indices. Lean row indices `0` through `3` correspond to
source subscripts `1` through `4`.
-/

namespace OMA.S_mo_310155

def numer (n : ℕ) : ℤ := 3 ^ n - 1
def denom (n : ℕ) : ℤ := 3 ^ n - 2 ^ n

def a (n : ℕ) : ℚ := (numer n : ℚ) / (denom n : ℚ)

def differenceNumerator (r s : ℕ) : ℤ := numer r * denom s - numer s * denom r

def matrix (j k : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r => ![a (j r), a (k r), a (j r) * a (k r), 1]

theorem main : ∀ (j k : Fin 4 → ℕ), (∀ i, 0 < j i) → (∀ i, 0 < k i) →
    ((matrix j k).det ≠ 0 ↔
      (differenceNumerator (j 0) (j 2) * differenceNumerator (j 1) (j 3)) *
          (differenceNumerator (k 0) (k 1) * differenceNumerator (k 2) (k 3)) ≠
        (differenceNumerator (j 0) (j 1) * differenceNumerator (j 2) (j 3)) *
          (differenceNumerator (k 0) (k 2) * differenceNumerator (k 1) (k 3))) := by
  sorry

end OMA.S_mo_310155
