import Mathlib

/-!
# OEIS A225819: largest element of an n-tuple whose sum of cubes equals the square of its sum

Source: https://oeis.org/A225819
Credit: Sudharsan Rajendiran

A225819(n) is the largest element occurring in any n-tuple of positive integers whose sum of
cubes equals the square of their sum (offset 1). It is known that `n ≤ a(n) ≤ n^(4/3)`.
Balarka Sen conjectured (2013) that `lim inf log_n a(n) ≥ 5/4`.

Conventions: a tuple is `v : Fin n → ℕ` with all entries positive; its largest element is
`Finset.univ.sup v`; `a n` is the supremum (`sSup`) of these largest elements, a finite set since
the entries are bounded. Since `a(n) ≥ n ≥ 1`, `lim inf log a(n) / log n ≥ 5/4` is stated in the
equivalent form: for every `ε > 0`, eventually `(5/4 - ε) log n ≤ log a(n)`.
-/

namespace OMA.S_oeis_a225819

/-- A225819(n): the largest element in any n-tuple of positive integers whose sum of cubes
equals the square of their sum. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ v : Fin n → ℕ, (∀ i, 0 < v i) ∧
    ∑ i, v i ^ 3 = (∑ i, v i) ^ 2 ∧ m = Finset.univ.sup v}

theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (5 / 4 - ε) * Real.log n ≤ Real.log (a n) := by
  sorry

end OMA.S_oeis_a225819
