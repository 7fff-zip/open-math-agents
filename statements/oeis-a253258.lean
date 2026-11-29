import Mathlib

/-!
# OEIS A253258

Square array read by antidiagonals, `j >= 1, k >= 1`: `T(j, k)` is the `j`-th positive
integer `n` such that the symmetric representation of `sigma(n)` (OEIS A237270 / A249351)
has maximum width `k` (OEIS A250068).

Source: https://oeis.org/A253258

OEIS conjecture (Hartmut F. W. Hoft, Sep 20 2024):
> Conjecture: Every column of the square array contains odd numbers.
-/

namespace OMA.S_oeis_a253258

/-- OEIS A003056(`n`): largest `c` with `c * (c + 1) <= 2 * n`. -/
def srsRowLen (n : ℕ) : ℕ :=
  (Nat.sqrt (8 * n + 1) - 1) / 2

/-- OEIS A237048(`n`, `i`): `1` if `i` is odd and `i | n`, or `i` is even and `i | (n - i / 2)`;
otherwise `0`. -/
def a237048 (n i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ n then 1 else 0
  else
    if i ∣ (n - i / 2) then 1 else 0

/-- OEIS A249223(`n`, `t`): width of the `t`-th leg of `SRS(n)`. -/
def srsLegWidth (n t : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 t, (if i % 2 = 1 then a237048 n i else -a237048 n i)

/-- Maximum width of `SRS(n)` (OEIS A250068): maximum of `srsLegWidth n t` over
`1 <= t <= srsRowLen n`. -/
def srsMaxWidth (n : ℕ) : ℤ :=
  if h : (Finset.Icc 1 (srsRowLen n)).Nonempty then
    ((Finset.Icc 1 (srsRowLen n)).image (srsLegWidth n)).max' (h.image _)
  else 0

/-- OEIS A253258 conjecture (Hartmut F. W. Hoft, Sep 20 2024): for every column `k >= 1`,
there exists an odd positive integer `n` whose symmetric representation of `sigma(n)` has
maximum width `k`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, Odd n ∧ srsMaxWidth n = (k : ℤ) := by
  sorry

end OMA.S_oeis_a253258
