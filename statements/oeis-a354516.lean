import Mathlib

/-!
# OEIS A354516: smallest k such that m - gpf(m) = k has exactly n solutions

Source: https://oeis.org/A354516
Credit: Sudharsan Rajendiran

A354516(n) is the smallest `k` such that `m - gpf(m) = k` has exactly `n` solutions `m >= 2`, where
`gpf` is the greatest prime factor (A006530), or `-1` if no such `k` exists. The entry conjectures
(if no term equals `-1`) that (1) the sequence is strictly increasing, (2) all terms are squarefree,
and (3) all terms are in A354525, the numbers `k >= 1` such that `gpf(k + p) = p` for every prime factor
`p` of `k`.

Formalization: the number of solutions is counted with `Set.encard` (so `k = 0`, which has infinitely
many solutions, the primes, never counts as having exactly `n`). The hypothesis that no term equals `-1`
is that for every `n` some `k` has exactly `n` solutions; then `a(n)` is the least such `k` (`sInf`).
We state: hypothesis implies (1), (2) and (3).
-/

namespace OMA.S_oeis_a354516

/-- The greatest prime factor of `m` (`0` for `m <= 1`). -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- The number of solutions `m >= 2` of `m - gpf(m) = k`, as an extended natural number. -/
noncomputable def numSol (k : ℕ) : ℕ∞ := {m : ℕ | 2 ≤ m ∧ m - gpf m = k}.encard

/-- No term of A354516 equals `-1`: for every `n` some `k` has exactly `n` solutions. -/
def NoMinusOne : Prop := ∀ n : ℕ, ∃ k : ℕ, numSol k = n

/-- A354516(n) (under `NoMinusOne`): the least `k` with exactly `n` solutions. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | numSol k = n}

/-- A354525: numbers `k >= 1` such that `gpf(k + p) = p` for every prime factor `p` of `k`. -/
def InA354525 (k : ℕ) : Prop := 1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → gpf (k + p) = p

theorem main :
    NoMinusOne → StrictMono a ∧ (∀ n : ℕ, Squarefree (a n)) ∧ (∀ n : ℕ, InA354525 (a n)) := by
  sorry

end OMA.S_oeis_a354516
