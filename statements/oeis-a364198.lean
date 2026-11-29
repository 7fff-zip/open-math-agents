import Mathlib

/-!
# OEIS A364198: index of first occurrence of n in A364197

Source: https://oeis.org/A364198
Credit: Sudharsan Rajendiran

A364197 is defined by `b(0) = 0` and `b(m+1) = b(|m - b(m)^2|) + 1`. A364198(n) is the least index
`k` with `b(k) = n`. The entry conjectures that `a(n) ~ n^3/3`.

Conventions: A364197 is computed by the list table `tab`, where `tab N` holds `b(0), ..., b(N)`;
the index `|m - b(m)^2|` never exceeds `m` (checked numerically), so the default value of `getD` is
never used. The first occurrence is `sInf {k | b k = n}`, and the asymptotic equivalence is
`Asymptotics.IsEquivalent` along `n -> infinity` over `ℝ`.
-/

namespace OMA.S_oeis_a364198

/-- `tab N` is the list `[b(0), ..., b(N)]` of the first terms of A364197. -/
def tab : ℕ → List ℕ
  | 0 => [0]
  | N + 1 =>
    let t := tab N
    t ++ [t.getD (((N : ℤ) - ((t.getD N 0 : ℕ) : ℤ) ^ 2).natAbs) 0 + 1]

/-- A364197(m). -/
def b (m : ℕ) : ℕ :=
  (tab m).getD m 0

/-- A364198(n): the index of the first occurrence of `n` in A364197. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | b k = n}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 3 / 3) := by
  sorry

end OMA.S_oeis_a364198
