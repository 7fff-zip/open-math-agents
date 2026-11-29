import Mathlib

/-!
# A143514: conjectures (5) and (6) on the array of best remaining lower approximates of the golden ratio

Source: https://oeis.org/A143514
Credit: @max-otc

Claim: with D the array of denominators, N(n,k) = floor(D(n,k)*phi) and R = N/D, (5) every quotient
(N(n,k+1)-N(n,k))/(D(n,k+1)-D(n,k)) is a principal convergent F(j+1)/F(j) (j ≥ 1) of phi, and
(6) for consecutive terms p/q, s/t in row n of R, q*s - p*t = n.
Conventions: D is built by Kimberling's fractional-part description (row 1 starts at 1, each later row starts at the least unused
positive integer, and each next term is the least unused k with fract(k*phi) smaller than the previous term's). Rows and columns
n, k ≥ 1. Numerators use p = floor(q*phi), as stated in comment (4) of the entry.
The theorem states the conjunction of (5) and (6).
-/

namespace OMA.S_oeis_a143514

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- First term of a row, given the set `U` of already used numbers. -/
noncomputable def firstTerm (U : Set ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ U}

/-- Next term of a row after `prev`: least unused k with smaller fractional part of k*phi. -/
noncomputable def nextTerm (U : Set ℕ) (prev : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ U ∧ Int.fract ((k : ℝ) * phi) < Int.fract ((prev : ℝ) * phi)}

/-- A row (0-indexed) built from the used set `U`. -/
noncomputable def row (U : Set ℕ) : ℕ → ℕ
  | 0 => firstTerm U
  | j + 1 => nextTerm U (row U j)

/-- Numbers used by rows with 0-indexed index below m. -/
noncomputable def used : ℕ → Set ℕ
  | 0 => ∅
  | m + 1 => used m ∪ Set.range (row (used m))

/-- The array D(n,k), with n,k ≥ 1. -/
noncomputable def D (n k : ℕ) : ℕ := row (used (n - 1)) (k - 1)

/-- The numerator N(n,k) = floor(D(n,k)*phi). -/
noncomputable def N (n k : ℕ) : ℤ := ⌊(D n k : ℝ) * phi⌋

theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ j : ℕ, 1 ≤ j ∧
        ((N n (k + 1) - N n k : ℤ) : ℚ) / (((D n (k + 1) : ℤ) - (D n k : ℤ) : ℤ) : ℚ)
          = (Nat.fib (j + 1) : ℚ) / (Nat.fib j : ℚ)) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (D n k : ℤ) * N n (k + 1) - N n k * (D n (k + 1) : ℤ) = (n : ℤ)) := by
  sorry

end OMA.S_oeis_a143514
