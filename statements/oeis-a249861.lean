import Mathlib

/-!
# A249861: a(n) are values of k that yield "record-breaking" integer sequence lengths for the recursion: b(i) = 3*(b(i-1) + b(i-2))/2, with b(0) = 1 and b(1) = k.

Source: https://oeis.org/A249861
Credit: @sobrien032

Richard R. Forberg's A249861 has OEIS offset 1,2: its first index is 1 and its first
term greater than 1 is at index 2. In the defining family with j = 1 and m = 3,
a(n) is the n-th record seed in increasing order, starting with a(1) = 1.
The recurrence itself starts at index 0. The columns B(i,k) have positive integer
seeds k and rational terms, with B(0,k) = j and B(1,k) = k. The generalized family
has nonnegative integer j and odd integer m > 2.

A prefix through i includes index 0. A finite Nmax is the last integral index, with
every term up through that index integral and every later term nonintegral.
The initial integral length in this case is Nmax + 1. A seed is a record when its
initial integral length strictly exceeds that at every smaller positive seed.
This comparison is expressed by a prefix that the record seed has and the other
seed lacks, so the comparison also makes sense for an infinite integral prefix.
Two records are consecutive when they are in increasing order with no record
strictly between them.

Rule 1 states that if B(i,k) is integral then B(i,k + 2^(i-1)) is integral.
Here i ≥ 1, as the shift at i = 0 would leave the integer seed domain.
Rule 2 states that consecutive record seeds r1 < r2 satisfy
r2 = r1 + 2^(Nmax(r1) - 1). In a consecutive pair the first record has finite
Nmax. Both initial terms are integral, so Nmax is at least 1.

"Conjecture: Rules 1 & 2 apply for all such b(i) sequences of the form: b(i) = m*(b(i-1) + b(i-2))/2, b(0) = j, b(1) = k, for j >= 0 and odd integers m > 2."

The entry also gives Rule 3 and its odd-m generalization for the actual difference
of the two shifted terms, and suggests a separate question about the next-record
formula for a recurrence with multiplier 2/3. The quoted conjecture specifies
Rules 1 and 2.
-/

namespace OMA.S_oeis_a249861

/-- The rational term at index i in the column with seed k. -/
def B (j m k : ℤ) : ℕ → ℚ
  | 0 => j
  | 1 => k
  | i + 2 => (m : ℚ) * (B j m k (i + 1) + B j m k i) / 2

/-- A rational is integral if it is the image of an integer. -/
def Integral (x : ℚ) : Prop := ∃ z : ℤ, x = (z : ℚ)

/-- All terms from index 0 through i, inclusive, are integral. -/
def IntegralPrefix (j m k : ℤ) (i : ℕ) : Prop :=
  ∀ t ≤ i, Integral (B j m k t)

/-- N is Nmax for this column. -/
def LastIntegralIndex (j m k : ℤ) (N : ℕ) : Prop :=
  IntegralPrefix j m k N ∧ ∀ i > N, ¬ Integral (B j m k i)

/-- A positive seed whose initial integral prefix is longer than that of every earlier seed. -/
def RecordSeed (j m r : ℤ) : Prop :=
  0 < r ∧ ∀ k : ℤ, 0 < k → k < r →
    ∃ i : ℕ, IntegralPrefix j m r i ∧ ¬ IntegralPrefix j m k i

/-- Two successive record seeds in increasing seed order. -/
def ConsecutiveRecords (j m r₁ r₂ : ℤ) : Prop :=
  r₁ < r₂ ∧ RecordSeed j m r₁ ∧ RecordSeed j m r₂ ∧
    ∀ k : ℤ, r₁ < k → k < r₂ → ¬ RecordSeed j m k

theorem main : ∀ j m : ℤ, 0 ≤ j → 2 < m → Odd m →
    (∀ (k : ℤ) (n : ℕ), 0 < k → Integral (B j m k (n + 1)) →
      Integral (B j m (k + 2 ^ n) (n + 1))) ∧
    (∀ r₁ r₂ : ℤ, ConsecutiveRecords j m r₁ r₂ →
      ∃ N : ℕ, LastIntegralIndex j m r₁ N ∧ r₂ = r₁ + 2 ^ (N - 1)) := by
  sorry

end OMA.S_oeis_a249861
