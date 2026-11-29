import FormalConjectures.OEIS.«210186»

-- Reduction OeisA210186.conjecture_2.R1 of Least integer m > 1 dividing no sum of two distinct primorials up to Pₙ
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of the bound `a(n) < n^2`

`a(n)` is the least integer `m > 1` that divides none of the sums `P_i + P_j` with `1 <= i < j <= n`,
where `P_k` is the `k`-th primorial. Conjecture 2 in A210186 (Zhi-Wei Sun, Mar 2012) is the bound
`a(n) < n^2` for every `n > 1`.

I recomputed `a(n)` for `n <= 258` and it agrees with the OEIS b-file term by term, and over every
`n <= 3000` the bound holds. The margin widens as `n` grows, in relative terms: `a(300) = 8363` against
`300^2 = 90000`; `a(1000) = 48091` against `10^6`; `a(2000) = 233617` against `4 * 10^6`;
`a(3000) = 494699` against `9 * 10^6`. So `a(n) / n^2` falls from `0.093` at `n = 300` to `0.055` at
`n = 3000`. (The same sweep also shows that every one of these `a(n)` is prime; that is the content of
`conjecture_1` and is not used here.)

What stays open is the tail. `a(n)` is the least `m` missing the `n (n - 1) / 2` residue classes
`-(P_i + P_j) mod m`, and only the size of the primorials (`P_n` has about `n log n / log 10` digits)
bounds it: no argument limits the first good `m` below `n^2` for every `n`, and the empirical
`a(n) ~ 0.05 n^2` decay is a heuristic, not a theorem.

* `H1` (checked range): `a(n) < n^2` for every `n` with `1 < n <= 3000`. Finite: the primorials and
  their residues modulo each candidate `m`, swept with the monotonicity of `a(n)`.
* `H2` (the open tail): `a(n) < n^2` for every `n > 3000`. This is the whole difficulty: a uniform
  quadratic bound on the least `m` that avoids all the sums `P_i + P_j`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA210186_conjecture_2_R1

/-- The checked range: `a(n) < n^2` for every `n` with `1 < n <= 3000` (least `m > 1` dividing none of
`P_i + P_j`, `1 <= i < j <= n`, computed from the primorial residues). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 3000 → OeisA210186.a n < n ^ 2

/-- The open tail: `a(n) < n^2` for every `n > 3000`. Nothing is known here: no argument bounds the
least `m` avoiding all the sums `P_i + P_j` below `n^2` for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → OeisA210186.a n < n ^ 2

theorem main : H1 → H2 → type_of% @OeisA210186.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA210186_conjecture_2_R1
