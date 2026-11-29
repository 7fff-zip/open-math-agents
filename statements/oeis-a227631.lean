import Mathlib

/-!
# A227631: least splitters of consecutive harmonic numbers

Source: https://oeis.org/A227631
Credit: @max-otc

Claim: with H the harmonic numbers and splitter m the least positive d such that H(m) ≤ c/d < H(m+1) for some integer c, every row n (the set of m ≥ 1 with splitter m = n) is infinite, every positive integer m lies in exactly one row, and the ratio of consecutive terms of row 1 (listed increasingly) tends to e.
Conventions: m starts at 1, H(m) = sum_{i=1}^m 1/i in ℚ, row 1 is enumerated in increasing order from index 0 with Nat.nth.
Not stated here: the antidiagonal reading order of the array.
-/

namespace OMA.S_oeis_a227631

/-- Harmonic number H(m) as a rational. -/
def H (m : ℕ) : ℚ := ∑ i ∈ Finset.range m, (1 : ℚ) / ((i : ℚ) + 1)

/-- Least splitter of H(m) and H(m+1): least d ≥ 1 with H m ≤ c/d < H (m+1) for some integer c. -/
noncomputable def splitter (m : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ c : ℤ, H m ≤ (c : ℚ) / d ∧ (c : ℚ) / d < H (m + 1)}

/-- Row n: the positive integers m whose least splitter is n. -/
def row (n : ℕ) : Set ℕ := {m | 0 < m ∧ splitter m = n}

theorem main :
    (∀ n : ℕ, 0 < n → (row n).Infinite) ∧
    (∀ m : ℕ, 0 < m → ∃! n : ℕ, 0 < n ∧ m ∈ row n) ∧
    Filter.Tendsto
      (fun k : ℕ => (Nat.nth (fun m => m ∈ row 1) (k + 1) : ℝ) /
        (Nat.nth (fun m => m ∈ row 1) k : ℝ))
      Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a227631
