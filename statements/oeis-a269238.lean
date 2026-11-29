import Mathlib

/-!
# OEIS A269238: record (maximal) gaps between primes of the form 10k + 7

Source: https://oeis.org/A269238
Credit: Sudharsan Rajendiran

A269238(n) is the n-th record (maximal) gap between consecutive primes of the form 10k + 7, and
A269240(n) is the prime of the form 10k + 7 at the end of that gap (offset 1). Alexei Kourbatov
conjectured that `a(n) < phi(10)*log^2(A269240(n))` almost always (phi(10) = 4).

Conventions: `P k` is the k-th prime (0-indexed) congruent to 7 mod 10, `gap k = P (k+1) - P k`,
and index k is a record when `gap i < gap k` for all `i < k`. With `R n` the (n-1)-st record
index (0-indexed `Nat.nth`), `a n = gap (R n)` and the end prime is `P (R n + 1)`; this reproduces
the OEIS data.
We read almost always as: the set of indices n >= 1 where the inequality holds has natural
density 1, i.e. the proportion of such n among 1..N tends to 1.
-/

namespace OMA.S_oeis_a269238

/-- `P k`: the k-th prime (0-indexed) congruent to 7 modulo 10. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 10 = 7) k

/-- The gap between consecutive primes of the form 10k + 7. -/
noncomputable def gap (k : ℕ) : ℕ := P (k + 1) - P k

/-- Index `k` is a record: its gap exceeds every earlier gap. -/
def IsRecord (k : ℕ) : Prop := ∀ i < k, gap i < gap k

/-- The index of the n-th record gap (offset 1). -/
noncomputable def R (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- A269238(n): the n-th record gap. -/
noncomputable def a (n : ℕ) : ℕ := gap (R n)

/-- A269240(n): the prime at the end of the n-th record gap. -/
noncomputable def e (n : ℕ) : ℕ := P (R n + 1)

/-- A property of indices holds almost always: its natural density among n >= 1 is 1. -/
def AlmostAlways (Q : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / N)
    Filter.atTop (nhds 1)

theorem main :
    AlmostAlways (fun n => (a n : ℝ) < 4 * Real.log (e n) ^ 2) := by
  sorry

end OMA.S_oeis_a269238
