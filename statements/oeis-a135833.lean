import Mathlib

/-!
# OEIS A135833: Number of Section I primes between 2^n and 2^(n+1)

Source: https://oeis.org/A135833
Credit: Sudharsan Rajendiran

A135833(n) (offset 1) is the number of Section I primes in row `n` of A135832: primes `p` with
`2^n < p < 2^(n+1)` and `φ^n(p) = 2`, where `φ^n` is the `n`-fold iterate of Euler's totient
function. Comparing with A036378 (the number of primes between `2^n` and `2^(n+1)`) the entry
conjectures that the density of Section I primes is 0.

Reading chosen: as the comparison in the entry suggests, density is taken relative to the primes in
each dyadic block, i.e. `a(n) / A036378(n) → 0` as `n → ∞`, where A036378(n) counts the primes `p`
with `2^n < p ≤ 2^(n+1)`, as in its entry.
-/

namespace OMA.S_oeis_a135833

/-- A135833(n): the number of primes `p` with `2^n < p < 2^(n+1)` and `φ^n(p) = 2`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (2 ^ n) (2 ^ (n + 1))).filter (fun p => p.Prime ∧ Nat.totient^[n] p = 2)).card

/-- A036378(n): the number of primes `p` with `2^n < p ≤ 2^(n+1)`. -/
def A036378 (n : ℕ) : ℕ := ((Finset.Ioc (2 ^ n) (2 ^ (n + 1))).filter Nat.Prime).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (A036378 n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a135833
