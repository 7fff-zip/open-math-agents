import Mathlib

/-!
# OEIS A098169: Partial sums of the prime indices of the Fortunate numbers

Source: https://oeis.org/A098169
Credit: Sudharsan Rajendiran

A098169(n) = `∑_{i=1..n} A098168(i)`, where A098168(i) is the index `j` with `prime(j) = F(i)`, the
`i`-th Fortunate number A005235 (the least `m > 1` such that `m + prime(i)#` is prime). The entry
conjectures `a(n) / T(n) → log(e π / 2)`, with `T(n) = n(n + 1)/2` the triangular number.

Conventions: offset 1; `prime(i) = Nat.nth Nat.Prime (i - 1)`; `p#` is Mathlib's `primorial p`;
`F(i)` is `sInf` of the set of admissible `m` (nonempty since there are infinitely many primes); the
index of `F(i)` is `Nat.primeCounting (F i)`, which equals `j` with `prime(j) = F(i)` whenever `F(i)`
is prime (Fortune's conjecture, verified for all terms used by the entry).
-/

namespace OMA.S_oeis_a098169

/-- A005235(i): the `i`-th Fortunate number, the least `m > 1` with `m + prime(i)#` prime. -/
noncomputable def fortunate (i : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ (m + primorial (Nat.nth Nat.Prime (i - 1))).Prime}

/-- A098168(i): the prime index of the `i`-th Fortunate number. -/
noncomputable def idx (i : ℕ) : ℕ := Nat.primeCounting (fortunate i)

/-- A098169(n) = `∑_{i=1..n} A098168(i)`. -/
noncomputable def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, idx i

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * (n + 1) / 2)) Filter.atTop
      (nhds (Real.log (Real.exp 1 * Real.pi / 2))) := by
  sorry

end OMA.S_oeis_a098169
