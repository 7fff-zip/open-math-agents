import Mathlib

/-!
# OEIS A391668: Least number coprime to all numbers in [n+1, n+k]

Source: https://oeis.org/A391668
Credit: Sudharsan Rajendiran

A391668 is the table `T(n, k)` (`n, k ≥ 1`, read by antidiagonals) of the least number coprime to all
numbers in `[n+1, n+k]`. The entry records two conjectures of Erdős and Pomerance:
1. for fixed `k ≥ 2` and sufficiently large `n`, `T(n, k) < (1 + o(1)) log n`;
2. there exists `ε > 0` such that `T(n, log n) ≥ (2 + ε) log n` infinitely often.

Conventions: the least number is taken among `m ≥ 2` (1 is coprime to everything; the data start
`T(1,1) = 3`). Conjecture 1 is stated as: for every `k ≥ 2` and `ε > 0`, eventually
`T(n, k) < (1 + ε) log n`. In conjecture 2 the interval length `log n` is read as `⌊log n⌋`.
-/

namespace OMA.S_oeis_a391668

/-- T(n, k): the least `m ≥ 2` coprime to every number in `[n+1, n+k]`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 2 ≤ m ∧ ∀ j ∈ Finset.Icc (n + 1) (n + k), Nat.Coprime m j}

theorem main :
    (∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, (T n k : ℝ) < (1 + ε) * Real.log n) ∧
    (∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log n ≤ (T n ⌊Real.log n⌋₊ : ℝ)) := by
  sorry

end OMA.S_oeis_a391668
