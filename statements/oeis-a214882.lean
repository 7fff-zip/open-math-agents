import Mathlib

/-!
# OEIS A214882: A007185(n)/5^n: 5-automorphic numbers divided by 5^n

Source: https://oeis.org/A214882
Credit: Sudharsan Rajendiran

A214882(n) = A007185(n)/5^n, where A007185(n) = 5^(2^n) mod 10^n is the automorphic number ending in 5 (divisible by 5^n); offset 1. The entry conjectures that for any odd `m` and any `k`, the set of `n` with
`a(n) == k (mod m)` has natural density `1/m`.

Conventions: `m >= 1` and `k` ranges over `ℕ` (only its residue mod `m` matters, so every residue
class is covered); the density is taken over the indices `1 <= n <= N`:
`#{1 <= n <= N : a(n) == k (mod m)} / N -> 1/m`.
-/

namespace OMA.S_oeis_a214882

/-- A214882(n). -/
def a (n : ℕ) : ℕ := (5 ^ (2 ^ n) % 10 ^ n) / 5 ^ n

/-- The number of `n` in `1..N` with `a(n) == k (mod m)`. -/
def count (m k N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => a n % m = k % m)).card

theorem main :
    ∀ m k : ℕ, 1 ≤ m → m % 2 = 1 →
      Filter.Tendsto (fun N : ℕ => (count m k N : ℝ) / N) Filter.atTop (nhds (1 / (m : ℝ))) := by
  sorry

end OMA.S_oeis_a214882
