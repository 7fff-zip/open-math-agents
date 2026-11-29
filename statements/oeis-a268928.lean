import Mathlib

/-!
# OEIS A268928: record (maximal) gaps between primes of the form 6k - 1

Source: https://oeis.org/A268928
Credit: Sudharsan Rajendiran

A268928(n) is the n-th record (maximal) gap between consecutive primes of the form 6k - 1, and
A268930(n) is the prime of the form 6k - 1 at the end of that gap (offset 1). Alexei Kourbatov
conjectured that `a(n) < phi(6)*log^2(A268930(n))` almost always (phi(6) = 2).
He also conjectured (Nov 27 2019) that `phi(6)*n^2/6 < a(n) < phi(6)*n^2` almost always.

Conventions: `P k` is the k-th prime (0-indexed) congruent to 5 mod 6, `gap k = P (k+1) - P k`,
and index k is a record when `gap i < gap k` for all `i < k`. With `R n` the (n-1)-st record
index (0-indexed `Nat.nth`), `a n = gap (R n)` and the end prime is `P (R n + 1)`; this reproduces
the OEIS data.
We read almost always as: the set of indices n >= 1 where the inequality holds has natural
density 1, i.e. the proportion of such n among 1..N tends to 1.
-/

namespace OMA.S_oeis_a268928

/-- `P k`: the k-th prime (0-indexed) congruent to 5 modulo 6. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 6 = 5) k

/-- The gap between consecutive primes of the form 6k - 1. -/
noncomputable def gap (k : ℕ) : ℕ := P (k + 1) - P k

/-- Index `k` is a record: its gap exceeds every earlier gap. -/
def IsRecord (k : ℕ) : Prop := ∀ i < k, gap i < gap k

/-- The index of the n-th record gap (offset 1). -/
noncomputable def R (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- A268928(n): the n-th record gap. -/
noncomputable def a (n : ℕ) : ℕ := gap (R n)

/-- A268930(n): the prime at the end of the n-th record gap. -/
noncomputable def e (n : ℕ) : ℕ := P (R n + 1)

/-- A property of indices holds almost always: its natural density among n >= 1 is 1. -/
def AlmostAlways (Q : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / N)
    Filter.atTop (nhds 1)

theorem main :
    AlmostAlways (fun n => (a n : ℝ) < 2 * Real.log (e n) ^ 2) ∧
      AlmostAlways (fun n => 2 * (n : ℝ) ^ 2 / 6 < a n ∧ (a n : ℝ) < 2 * (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a268928
