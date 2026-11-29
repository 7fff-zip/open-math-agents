import FormalConjectures.OEIS.«117545»

-- Reduction OeisA117545.conjecture of Cyclotomic polynomial values $|\Phi_k(n)|$ that are prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A prime value `|Phi_k(n)|` with `k <= 400` for every `n <= 300`, and the open tail

Conjecture in A117545: for every `n >= 1` there is a `k > 0` with `|Phi_k(n)|` prime, where `Phi_k`
is the `k`-th cyclotomic polynomial.

Two small `k` already cover many `n`: `Phi_1 = X - 1` gives `n - 1` and `Phi_2 = X + 1` gives
`n + 1`, so `n` is served whenever `n - 1` or `n + 1` is prime. For the other `n` a larger `k` is
needed, and for fixed `n` the search is finite once `k` is bounded.

I recomputed the entry's `a(n)` (the least such `k`) for `n = 1 .. 300` and it agrees with the OEIS
b-file (2047 terms) term by term, so the polynomial `Phi_k` and the absolute value here are the
entry's. Then I searched `k <= 400` for every `n = 1 .. 300`: a prime value always turns up, and the
largest least `k` is 204, at `n = 64`. Among the small cases, `n = 5` needs `k = 3`
(`Phi_3(5) = 31`), `n = 9` needs `k = 6` (`Phi_6(9) = 73`), `n = 11` needs `k = 9`
(`Phi_9(11) = 1772893`) and `n = 19` needs `k = 19` (`Phi_19(19) = 109912203092239643840221`).

What stays open is the uniformity in `n`. The value `Phi_k(n)` grows like `n^phi(k)`, and shifting
`k` changes both the size and the factorisation in a way no known theorem controls; the conjecture
asks that some value in this two-parameter family be prime for every `n`.

* `H1` (checked range): a `k` with `0 < k <= 400` and `|Phi_k(n)|` prime for every `n` with
  `0 < n <= 300`. Finite: 300 values of `n` times at most 400 cyclotomic values, each a primality
  test.
* `H2` (the open tail): some `k > 0` with `|Phi_k(n)|` prime for every `n > 300`. This is the whole
  difficulty: a prime in the cyclotomic family for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split and no
upstream lemma is used.
-/

namespace OMA.R_OeisA117545_conjecture_R1

/-- The checked range: for every `n` with `0 < n <= 300` there is a `k` with `0 < k <= 400` and
`|Phi_k(n)|` prime (300 values, at most 400 cyclotomic values each; the largest least `k` needed is
204, at `n = 64`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 →
    ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

/-- The open tail: for every `n > 300` there is a `k > 0` with `|Phi_k(n)|` prime. Nothing is known
here: a prime value in the cyclotomic family for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ∃ k : ℕ, 0 < k ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

theorem main : H1 → H2 → type_of% @OeisA117545.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · obtain ⟨k, hk0, _, hk⟩ := h1 n hn h
    exact ⟨k, hk0, hk⟩
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA117545_conjecture_R1
