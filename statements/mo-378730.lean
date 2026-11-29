import Mathlib

/-!
# Small radicals of xyz(x+y+z)

Source: https://mathoverflow.net/questions/378730
Credit: @jarrettbranch

For coprime integers `x, y, z` (not necessarily pairwise coprime) such that no proper subset sum of
`{x, y, z, -(x+y+z)}` is zero, the quality is
`q = log max(|x|, |y|, |z|, |x+y+z|) / log rad(xyz(x+y+z))`. The family
`(1, 3(t-1)t, (t-1)^3)` with `t = 2^{large}` gives `q = 3 + o(1)`. The question: *Can we get quality
3 + C infinitely often for positive C?*

Conventions:
* Coprime means `gcd(x, y, z) = 1`. The zero-sum condition is: `x, y, z, x+y+z` and
  `x+y, x+z, y+z` are all non-zero (this covers every proper subset of the four numbers).
* `rad` is the product of the distinct primes dividing `|xyz(x+y+z)|`, computed on `natAbs`.
* `main` states the affirmative answer: for some `C > 0` there are infinitely many such triples of
  quality at least `3 + C`.
-/

namespace OMA.S_mo_378730

/-- The radical of a natural number. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The quality of the quadruple `(x, y, z, -(x+y+z))`. -/
noncomputable def quality (x y z : ℤ) : ℝ :=
  Real.log (max (max |x| |y|) (max |z| |x + y + z|) : ℤ) /
    Real.log (rad (x * y * z * (x + y + z)).natAbs)

/-- The question of mo-378730, in the affirmative. -/
theorem main : ∃ C : ℝ, 0 < C ∧ {t : ℤ × ℤ × ℤ |
    Int.gcd (Int.gcd t.1 t.2.1) t.2.2 = 1 ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
    t.1 + t.2.1 + t.2.2 ≠ 0 ∧ t.1 + t.2.1 ≠ 0 ∧ t.1 + t.2.2 ≠ 0 ∧ t.2.1 + t.2.2 ≠ 0 ∧
    3 + C ≤ quality t.1 t.2.1 t.2.2}.Infinite := by
  sorry

end OMA.S_mo_378730
