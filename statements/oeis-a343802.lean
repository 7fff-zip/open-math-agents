import Mathlib

/-!
# When the totient summatory function reaches 10^n (OEIS A343802)

Source: https://oeis.org/A343802
Credit: @jarrettbranch

`a(n)` is the least positive integer `k` such that `Σ_{i=1..k} φ(i) ≥ 10^n`. Since
`Σ_{i ≤ k} φ(i) = 3k^2/π^2 + O(k log k)`, the comments state: *Conjecture: For n even, either
a(n) = floor(Pi/sqrt(3)*10^(n/2)) or a(n) = floor(Pi/sqrt(3)*10^(n/2))+1. For n odd, either
a(n) = floor(Pi*sqrt(10/3)*10^((n-1)/2)) or a(n) = floor(Pi*sqrt(10/3)*10^((n-1)/2))+1.*
-/

namespace OMA.S_oeis_a343802

/-- `a(n)`: the least `k ≥ 1` with `Σ_{i=1..k} φ(i) ≥ 10^n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ 10 ^ n ≤ ∑ i ∈ Finset.Icc 1 k, Nat.totient i}

/-- The predicted value `floor(c · 10^⌊n/2⌋)`. -/
noncomputable def F (n : ℕ) : ℤ :=
  if n % 2 = 0 then ⌊Real.pi / Real.sqrt 3 * 10 ^ (n / 2)⌋
  else ⌊Real.pi * Real.sqrt (10 / 3) * 10 ^ ((n - 1) / 2)⌋

/-- The conjecture of A343802. -/
theorem main : ∀ n : ℕ, (a n : ℤ) = F n ∨ (a n : ℤ) = F n + 1 := by
  sorry

end OMA.S_oeis_a343802
