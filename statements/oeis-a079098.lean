import Mathlib

/-!
# A079098: greatest k forcing sqrt(q') - sqrt(q) < 1/n on primes ≥ k

Source: https://oeis.org/A079098
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the (conjectured) greatest `k` such that
for any consecutive primes `q < q'` with `k ≤ q`, one has
`sqrt(q') - sqrt(q) < 1/n`.

Context (verbatim in the entry): "Inspired by Andrica's conjecture."
Andrica's conjecture is the `n = 1` bound: `sqrt(p_{i+1}) - sqrt(p_i)
< 1` for every `i`. `main` states Andrica's conjecture; it is the open
content behind the `n = 1` value of the sequence.

## Encoding

* `prime i` is the `i`-th prime, 1-indexed (`Nat.nth Nat.Prime (i-1)`).
* The square roots are `Real.sqrt` of the natural casts.
-/

namespace OMA.S_oeis_a079098

/-- The `i`-th prime, 1-indexed. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- Andrica's conjecture: `sqrt(p_{i+1}) - sqrt(p_i) < 1` for every
index `i ≥ 1`. -/
theorem main : ∀ i : ℕ, 1 ≤ i →
    Real.sqrt (prime (i + 1) : ℝ) - Real.sqrt (prime i : ℝ) < 1 := by
  sorry

end OMA.S_oeis_a079098
