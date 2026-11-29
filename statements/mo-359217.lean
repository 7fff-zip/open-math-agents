import Mathlib

/-!
# Counting `n` with `n^2 + 1` coprime to a primorial

Source: https://mathoverflow.net/questions/359217

Question (MathOverflow 359217). For a prime `q` let `P = ∏_{p ≤ q} p` and
`N(q) = #{n ∈ ℕ | gcd(n^2 + 1, P) = 1, n^2 + 1 ≤ P}`. Using the Chinese remainder theorem and
the number of roots of `m^2 + 1` modulo `p`, the asker derives the formula
`N(q) = (∏_{p ≤ q, p ≡ 3 mod 4} p) · ∏_{p ≤ q, p ≡ 1 mod 4} (p - 2)`
and asks whether, and why not, this formula is correct.

`main` states the asker's formula for every prime `q`.

Conventions:
* `P` is `primorial q`, the product of the primes `p ≤ q`.
* Every `n` with `n^2 + 1 ≤ P` satisfies `n ≤ P`, so `N(q)` counts within `Finset.range (P + 1)`;
  `ℕ` contains `0`.
-/

namespace OMA.S_mo_359217

/-- `N(q) = #{n | gcd(n^2 + 1, P) = 1, n^2 + 1 ≤ P}` with `P = primorial q`. -/
def N (q : ℕ) : ℕ :=
  ((Finset.range (primorial q + 1)).filter
    (fun n => Nat.Coprime (n ^ 2 + 1) (primorial q) ∧ n ^ 2 + 1 ≤ primorial q)).card

/-- The asker's formula `(∏_{p ≡ 3 (4)} p) · ∏_{p ≡ 1 (4)} (p - 2)` over primes `p ≤ q`. -/
def formula (q : ℕ) : ℕ :=
  (∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 3), p) *
    ∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), (p - 2)

/-- The asker's formula: `N(q) = formula q` for every prime `q`. -/
theorem main : ∀ q : ℕ, q.Prime → N q = formula q := by
  sorry

end OMA.S_mo_359217
