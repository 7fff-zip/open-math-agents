import Mathlib

/-!
# OEIS A054394: number of permutations with certain forbidden subsequences

Source: https://oeis.org/A054394
Credit: Sudharsan Rajendiran

A054394 (offset 0) is a sequence of Barcucci et al. (From Motzkin to Catalan permutations) that
interpolates between the Motzkin and Catalan numbers. R. J. Mathar conjectured (Jul 2009) the g.f.
`1 + z(1 - 2z + z^2 - z^3)/(1 - 3z + 3z^2 - 3z^3 + 2z^4 - z^5)` with `z = x M(x)`, where `M(x)` is the
g.f. of the Motzkin numbers A001006. We state it as an identity of formal power series over `ℚ`
with the denominator multiplied across.

Conventions: the OEIS name does not spell out the forbidden patterns, so we use the precise
definition given by the OEIS Mathematica program (which reproduces all listed terms):
`a(0) = 1` and, for `n ≥ 1`, `a(n)` is the top-left entry of `M_n^n`, where `M_n` is the `n × n`
0/1 matrix with `M_n(i, j) = 1` iff `j < i`, or `i = j` with `i ≤ 6` (1-based, i.e. `i < 6` 0-based),
or `j = i + 1`. The Motzkin numbers are defined inline as `M(n) = Sum_k C(n, 2k) Catalan(k)`.
-/

namespace OMA.S_oeis_a054394

/-- The `n × n` 0/1 matrix of the OEIS Mathematica program (0-based indices): entry `(i, j)` is `1`
iff `j < i`, or `i = j` and `i < 6`, or `j = i + 1`. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    if j.val < i.val ∨ (i.val = j.val ∧ i.val < 6) ∨ j.val = i.val + 1 then 1 else 0

/-- A054394(n): `1` for `n = 0`, otherwise the top-left entry of `(M n)^n`. -/
def a (n : ℕ) : ℕ :=
  if h : 0 < n then ((M n) ^ n) ⟨0, h⟩ ⟨0, h⟩ else 1

/-- The Motzkin numbers A001006: `motzkin n = Sum_k C(n, 2k) * catalan k`. -/
def motzkin (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k

/-- The g.f. of the Motzkin numbers over `ℚ`. -/
noncomputable def motzkinGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (motzkin n : ℚ)

open PowerSeries in
theorem main :
    let z : PowerSeries ℚ := X * motzkinGF
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - 3 * z + 3 * z ^ 2 - 3 * z ^ 3 + 2 * z ^ 4 - z ^ 5) =
      (1 - 3 * z + 3 * z ^ 2 - 3 * z ^ 3 + 2 * z ^ 4 - z ^ 5) + z * (1 - 2 * z + z ^ 2 - z ^ 3) := by
  sorry

end OMA.S_oeis_a054394
