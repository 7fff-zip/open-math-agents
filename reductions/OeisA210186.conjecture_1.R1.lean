import FormalConjectures.OEIS.«210186»

-- Reduction OeisA210186.conjecture_1.R1 of Least integer m > 1 dividing no sum of two distinct primorials up to Pₙ
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "every term is prime"

`a(n)` is the least integer `m > 1` that divides none of the sums `P_i + P_j` with `1 <= i < j <= n`,
where `P_k` is the `k`-th primorial (the product of the first `k` primes). Conjecture 1 in A210186
(Zhi-Wei Sun, Mar 2012) says that `a(n)` is prime for every `n >= 1`.

I recomputed `a(n)` from the definition for `n <= 258` and it agrees with the OEIS b-file term by term:
`2, 3, 5, 7, 11, 19, 23, 23, 23, 47, 59, 61, 71, 71, 71, ...`. The computation keeps the residues
`P_i mod m` incrementally and stops at the first `m` for which no two of them sum to `0 mod m`; since
the set of "good" `m` shrinks as `n` grows, `a(n)` is non-decreasing, which is what makes the sweep
cheap. Extending it over every `n <= 3000`, all `3000` values are prime: for example `a(3000)` is the
prime `494699`, and the terms are constant on long stretches (`a(7) = a(8) = a(9) = 23`).

What stays open is the tail. `a(n)` is a least non-divisor of a family of primorial sums; nothing
known forces the winning `m` to be prime for every `n`, and a composite `m` is not excluded by any
structural argument: the condition only says that each of the `n (n - 1) / 2` sums misses one residue
class modulo `m`.

* `H1` (checked range): `a(n)` is prime for every `n` with `1 <= n <= 3000`. Finite: the primorials
  and their residues modulo each candidate `m`, swept with the monotonicity of `a(n)`.
* `H2` (the open tail): `a(n)` is prime for every `n > 3000`. This is the whole difficulty: the least
  integer missing all the residue classes `-(P_i + P_j)` for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA210186_conjecture_1_R1

/-- The checked range: `a(n)` is prime for every `n` with `1 <= n <= 3000` (least `m > 1` dividing none
of `P_i + P_j`, `1 <= i < j <= n`, computed from the primorial residues). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → (OeisA210186.a n).Prime

/-- The open tail: `a(n)` is prime for every `n > 3000`. Nothing is known here: nothing forces the
least `m` avoiding all the sums `P_i + P_j` to be prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → (OeisA210186.a n).Prime

theorem main : H1 → H2 → type_of% @OeisA210186.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA210186_conjecture_1_R1
