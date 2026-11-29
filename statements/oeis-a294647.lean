import Mathlib

/-!
# OEIS A294647: the differential Kolakoski sequence has density of 1's equal to 1/2

Source: https://oeis.org/A294647
Credit: Sudharsan Rajendiran

A294647 is the differential variant of the Kolakoski sequence with initial terms 1, 1: the
sequence `a(1), a(2), ...` of numbers in `{1, 2}` such that the sequence
`D(k) = |a(k+1) - a(k)|` (`k ≥ 1`) of numbers in `{0, 1}`, read as runs, has run lengths
`a(1), a(2), a(3), ...` (data 1, 1, 2, 2, 2, 1, 2, ...). The entry conjectures that the density of
1's is equal to 1/2, i.e. `#{1 ≤ i ≤ n : a(i) = 1} / n → 1/2`.

Conventions: since `D(1) = 0` and consecutive runs of `D` alternate between 0 and 1, the run
condition says: with `s(n) = a(1) + ... + a(n)`, the `n`-th run (`n ≥ 0`) occupies positions
`s(n) + 1, ..., s(n) + a(n+1)` of `D` and has value `n mod 2`. With `a(1) = 1` this determines `a`
uniquely (each run of `D` determines the following terms of `a`), so the theorem takes any `a`
with these properties as a hypothesis. Here `a : ℕ → ℕ` is indexed from 1 (`a 0` is unused).
-/

namespace OMA.S_oeis_a294647

/-- `s a n = a(1) + ... + a(n)`. -/
def s (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, a i

/-- `D(k) = |a(k+1) - a(k)|`. -/
def D (a : ℕ → ℕ) (k : ℕ) : ℕ := Int.natAbs ((a (k + 1) : ℤ) - a k)

/-- `a` is the differential Kolakoski sequence starting with 1, 1 (indexed from 1). -/
def IsDiffKolakoski (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ (∀ i : ℕ, 1 ≤ i → a i = 1 ∨ a i = 2) ∧
    ∀ n j : ℕ, j < a (n + 1) → D a (s a n + j + 1) = n % 2

theorem main :
    ∀ a : ℕ → ℕ, IsDiffKolakoski a →
      Filter.Tendsto
        (fun n : ℕ => (((Finset.Icc 1 n).filter (fun i => a i = 1)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a294647
