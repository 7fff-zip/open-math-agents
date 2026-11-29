import Mathlib

/-!
# A189888: a(n) = A139602(m) such that for any k>m, A139602(k) > A139602(m).

Source: https://oeis.org/A189888

Conjecture (comment in the entry): Dickson's conjecture implies that this sequence is
infinite. - Charles R Greathouse IV, Mar 22 2011

Formalization notes.
* A139602 (offset 1) is the smallest prime `p` such that `p - 6n` and `p + 6n` are both
  prime while for no `0 < k < n` both `p - 6k` and `p + 6k` are prime. This follows the PARI
  program of that entry (Charles R Greathouse IV, Mar 22 2011), which runs over primes `p`,
  requires `p - 6n` and `p + 6n` prime, and rejects `p` if `p - 6k` and `p + 6k` are both
  prime for some `k = 1..n-1`. Natural-number subtraction is harmless: `p - 6n` prime forces
  `p > 6n > 6k`. The value is `sInf` of the set of such primes (0 if there were none; under
  Dickson's conjecture the set is nonempty for every `n >= 1`).
* A189888 (offset 1) lists, in increasing order, the values `A139602(m)` (`m >= 1`) with
  `A139602(k) > A139602(m)` for every `k > m`. Distinct such `m` give distinct values, so the
  sequence is infinite exactly when the set `terms` of its values is infinite.
* Dickson's conjecture ranges over every nonempty finite family of integer affine forms
  `slope i * x + intercept i` with positive slopes. If for each prime some integer input makes
  none of the forms divisible by that prime, it predicts infinitely many positive integer inputs
  at which all values are prime. `Int.toNat` sends negative values to 0, which is not prime.
-/

namespace OMA.S_oeis_a189888

/-- Dickson's conjecture for general integer affine forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (slope intercept : Fin k → ℤ),
    0 < k →
    (∀ i, 0 < slope i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i, ¬ ((p : ℤ) ∣ slope i * x + intercept i)) →
    {x : ℕ | 0 < x ∧ ∀ i, (slope i * (x : ℤ) + intercept i).toNat.Prime}.Infinite

/-- A139602(n): the smallest prime `p` with `p - 6n` and `p + 6n` prime such that for no
`0 < k < n` both `p - 6k` and `p + 6k` are prime. -/
noncomputable def A139602 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
    ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime)}

/-- The values of A189888: the values `A139602(m)`, `m >= 1`, smaller than every later value. -/
def terms : Set ℕ :=
  {v | ∃ m : ℕ, 1 ≤ m ∧ A139602 m = v ∧ ∀ k : ℕ, m < k → A139602 m < A139602 k}

/-- Dickson's conjecture implies that A189888 is infinite. -/
theorem main : Dickson → terms.Infinite := by
  sorry

end OMA.S_oeis_a189888
