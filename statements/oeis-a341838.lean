import Mathlib

/-!
# OEIS A341838: maximum Shannon entropy of a permutation

Source: https://oeis.org/A341838
Credit: Sudharsan Rajendiran

A341838(n) is the number of permutations of degree `n` with highest Shannon entropy. The entropy of a
permutation `F(1), ..., F(n)` is computed from the cyclic differences `F(j+1) - F(j)` (`j < n`) and
`F(1) - F(n)`, each increased by `n` if negative; if the value `v` occurs `c_v` times among these
differences, the entropy is `-Sum (c_v/n) log(c_v/n)` over the values that occur. The author found
that for `n ≥ 4` the maximum entropy is `log(n) - log(10 - 6(-1)^n)/n`, verified it for `n ≤ 12` and
conjectured it for `n > 12` (confirmed for `n ≤ 15` by Hugo Pfoertner). We state the formula for all
`n ≥ 4`: it is attained by some permutation and bounds every permutation.

Conventions: a permutation is `σ : Equiv.Perm (Fin n)` (values `0..n-1`, which does not change the
differences); the cyclic successor of position `j` is `finRotate n j`, and the difference is
`(σ (j+1) + n - σ j) % n`. The entropy uses `Real.negMulLog x = -x log x` (which vanishes at `0`, so
summing over all values `0..n-1` is the same as omitting the values that do not occur).
-/

namespace OMA.S_oeis_a341838

/-- The cyclic difference at position `j`, reduced into `0..n-1`. -/
def diff {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  ((σ (finRotate n j)).val + n - (σ j).val) % n

/-- The number of positions whose difference equals `v`. -/
def cnt {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun j => diff σ j = v).card

/-- The Shannon entropy of the permutation `σ`. -/
noncomputable def entropy {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ v ∈ Finset.range n, Real.negMulLog ((cnt σ v : ℝ) / n)

/-- Conjecture: for `n ≥ 4` the maximum entropy is `log n - log(10 - 6(-1)^n)/n`. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n →
      (∃ σ : Equiv.Perm (Fin n), entropy σ = Real.log n - Real.log (10 - 6 * (-1) ^ n) / n) ∧
        ∀ σ : Equiv.Perm (Fin n), entropy σ ≤ Real.log n - Real.log (10 - 6 * (-1) ^ n) / n := by
  sorry

end OMA.S_oeis_a341838
