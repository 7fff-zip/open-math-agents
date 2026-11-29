import Mathlib

/-!
# OEIS A143515: conjectures (5) and (6) on the array of best remaining upper approximates of the golden ratio

Source: https://oeis.org/A143515
Credit: @max-otc

Claim: for D the array of denominators (rows n ≥ 1, columns k ≥ 1), with N(n,k) = 1 + floor(D(n,k) * φ), (5) every (N(n,k+1) - N(n,k)) / (D(n,k+1) - D(n,k)) is a principal convergent Fib(m+1)/Fib(m) (m ≥ 1) of φ, and (6) N(n,k) * D(n,k+1) - D(n,k) * N(n,k+1) = n. Both are stated together as a conjunction.
Conventions: D is characterised by Kimberling's description (Feb 2021 comment): D(n,1) is the least positive integer not in earlier rows, and D(n,k+1) is the least such integer q with frac(q φ) > frac(D(n,k) φ). D is taken as any function satisfying these recursions (it is unique). The numerator uses N = 1 + floor(q φ), which the comment says equals p. Principal convergents of φ are Fib(m+1)/Fib(m) for m ≥ 1.
Not stated here: the original best-upper-approximate definition of D; it is replaced by Kimberling's equivalent description.
-/

namespace OMA.S_oeis_a143515

/-- Numerator `p = 1 + floor (q * φ)` attached to the denominator `q = D n k`. -/
noncomputable def N (D : ℕ → ℕ → ℕ) (n k : ℕ) : ℕ :=
  ⌊(D n k : ℝ) * Real.goldenRatio⌋₊ + 1

theorem main : ∀ D : ℕ → ℕ → ℕ,
    (∀ n, 1 ≤ n → D n 1 = sInf {q : ℕ | 0 < q ∧ ∀ m, 1 ≤ m → m < n → ∀ j, 1 ≤ j → D m j ≠ q}) →
    (∀ n k, 1 ≤ n → 1 ≤ k → D n (k+1) = sInf {q : ℕ | 0 < q ∧
        (∀ m, 1 ≤ m → m < n → ∀ j, 1 ≤ j → D m j ≠ q) ∧
        Int.fract ((q : ℝ) * Real.goldenRatio) > Int.fract ((D n k : ℝ) * Real.goldenRatio)}) →
    ∀ n k, 1 ≤ n → 1 ≤ k →
      (∃ m, 1 ≤ m ∧
        (((N D n (k+1) : ℤ) - (N D n k : ℤ) : ℤ) : ℚ) / (((D n (k+1) : ℤ) - (D n k : ℤ) : ℤ) : ℚ)
          = (Nat.fib (m+1) : ℚ) / (Nat.fib m : ℚ)) ∧
      (N D n k : ℤ) * (D n (k+1) : ℤ) - (D n k : ℤ) * (N D n (k+1) : ℤ) = (n : ℤ) := by
  sorry

end OMA.S_oeis_a143515
