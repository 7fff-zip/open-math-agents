import Mathlib

/-!
# OEIS A214883: A016090(n)/2^n: 6-automorphic numbers divided by 2^n

Source: https://oeis.org/A214883
Credit: Sudharsan Rajendiran

A214883(n) = A016090(n)/2^n, where A016090(n) = 16^(5^n) mod 10^n is the automorphic number ending in 6 (divisible by 2^n); offset 1. The entry conjectures that for any `m` coprime to 5 and any `k`, the set of `n` with
`a(n) == k (mod m)` has natural density `1/m`.

Conventions: `m >= 1` and `k` ranges over `ℕ` (only its residue mod `m` matters, so every residue
class is covered); the density is taken over the indices `1 <= n <= N`:
`#{1 <= n <= N : a(n) == k (mod m)} / N -> 1/m`.
-/

namespace OMA.S_oeis_a214883

/-- A214883(n). -/
def a (n : ℕ) : ℕ := (16 ^ (5 ^ n) % 10 ^ n) / 2 ^ n

/-- The number of `n` in `1..N` with `a(n) == k (mod m)`. -/
def count (m k N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => a n % m = k % m)).card

theorem main :
    ∀ m k : ℕ, 1 ≤ m → Nat.Coprime m 5 →
      Filter.Tendsto (fun N : ℕ => (count m k N : ℝ) / N) Filter.atTop (nhds (1 / (m : ℝ))) := by
  sorry

end OMA.S_oeis_a214883
