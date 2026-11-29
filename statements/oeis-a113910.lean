import Mathlib

/-!
# OEIS A113910: integer values of a Lucas / necklace ratio

Source: https://oeis.org/A113910
Credit: Sudharsan Rajendiran

A113910 lists, in order of increasing `i > 2`, the values
`(Lucas(i+1) - 2*A006206(i+2)) / (A006206(i+2) - A006206(i))` that are integers, where Lucas is
A000204 and A006206(n) is the number of aperiodic binary necklaces of length `n` with no
subsequence `00`, excluding the necklace `0`. The entry states the conjecture
`a(n+4) = A001359(n+2)` for all `n` (A001359 = lesser of twin primes); since `a(4) = 9` while
`A001359(2) = 5`, we read this for `n ≥ 1` (it holds for all listed terms from `n = 1` on).

Conventions: `lucas` is A000204 (`lucas 1 = 1`, `lucas 2 = 3`, `lucas (n+2) = lucas n + lucas (n+1)`;
we also set `lucas 0 = 2`, which is never used). A006206 is given by its standard formula
`A006206(n) = (1/n) * Sum_{d | n} mu(n/d) * Lucas(d)` (`n ≥ 1`), computed in `ℚ`. The ratio is
computed in `ℚ`; an index `i` is used when `i > 2`, the denominator is nonzero, and the ratio is an
integer. `a n` (offset 1) is the ratio at the `n`-th such index. A001359(m) (offset 1) is
`Nat.nth (fun p => p.Prime ∧ (p + 2).Prime) (m - 1)`.
-/

namespace OMA.S_oeis_a113910

/-- Lucas numbers A000204. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- A006206(n) = (1/n) * Sum_{d | n} mu(n/d) * Lucas(d), as a rational number. -/
noncomputable def neck (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * (lucas d : ℚ)

/-- The ratio `(Lucas(i+1) - 2*A006206(i+2)) / (A006206(i+2) - A006206(i))`. -/
noncomputable def ratio (i : ℕ) : ℚ :=
  ((lucas (i + 1) : ℚ) - 2 * neck (i + 2)) / (neck (i + 2) - neck i)

/-- The indices `i > 2` at which the ratio is a well-defined integer. -/
def Good (i : ℕ) : Prop :=
  2 < i ∧ neck (i + 2) - neck i ≠ 0 ∧ ∃ z : ℤ, ratio i = z

/-- A113910(n), offset 1: the ratio at the `n`-th good index. -/
noncomputable def a (n : ℕ) : ℚ :=
  ratio (Nat.nth Good (n - 1))

theorem main :
    ∀ n : ℕ, 1 ≤ n → a (n + 4) = (Nat.nth (fun p => p.Prime ∧ (p + 2).Prime) (n + 1) : ℚ) := by
  sorry

end OMA.S_oeis_a113910
