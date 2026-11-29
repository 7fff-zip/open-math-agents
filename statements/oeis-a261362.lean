import Mathlib

/-!
# OEIS A261362: least k with k and k*n both in {m : 2 prime(prime(m)) + 1 = prime(p), p prime}

Source: https://oeis.org/A261362
Credit: Sudharsan Rajendiran

A261362(n) is the least positive integer `k` such that both `k` and `k*n` belong to the set
`{m > 0 : 2*prime(prime(m)) + 1 = prime(p) for some prime p}`. Zhi-Wei Sun (Aug 16 2015)
conjectured more generally: let `a, b, c` be positive integers with `gcd(a,b) = gcd(a,c) =
gcd(b,c) = 1`. If `a + b + c` is even and `a ≠ b`, then any positive rational number `r` can be
written as `m/n` with `m` and `n` in the set `{k > 0 : a*prime(p) - b*prime(prime(k)) = c for some
prime p}`. (The set in the name of A261362 is the case `a = 1, b = 2, c = 1`.) We state this
general conjecture.

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)` for `i ≥ 1` (so `prime(1) = 2`); the equation
`a*prime(p) - b*prime(prime(k)) = c` is read in `ℤ`; `r = m/n` is an equality in `ℚ`.
-/

namespace OMA.S_oeis_a261362

/-- prime(i) for `i ≥ 1`: the `i`-th prime, `prime(1) = 2`. -/
noncomputable def prime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i - 1)

/-- The set `{k > 0 : a*prime(p) - b*prime(prime(k)) = c for some prime p}`. -/
def S (a b c : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ p : ℕ, p.Prime ∧
    (a : ℤ) * (prime p : ℤ) - (b : ℤ) * (prime (prime k) : ℤ) = (c : ℤ)}

theorem main :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.gcd a b = 1 → Nat.gcd a c = 1 → Nat.gcd b c = 1 →
      Even (a + b + c) → a ≠ b →
      ∀ r : ℚ, 0 < r → ∃ m ∈ S a b c, ∃ n ∈ S a b c, r = (m : ℚ) / (n : ℚ) := by
  sorry

end OMA.S_oeis_a261362
