import Mathlib

/-!
# OEIS A187810: Smallest prime(m) with exactly three primes in (prime(m)*n, prime(m+1)*n)

Source: https://oeis.org/A187810
Credit: Sudharsan Rajendiran

A187810(n), offset 2, is the smallest prime `prime(m)` such that the open interval
`(prime(m) * n, prime(m+1) * n)` contains exactly three primes. The entry conjectures that, in the
supposition that there are infinitely many twin primes, every term beginning with the fourth (n = 5) is `2` or a lesser twin
prime (A001359). We state this implication for all `n ≥ 5`.

Conventions: primes are indexed from `0` by `Nat.nth Nat.Prime`; the index `m` is an `sInf`; the
number of primes in the open interval is a `Finset.Ioo` count. A lesser twin prime is a prime `p`
with `p + 2` prime.
-/

namespace OMA.S_oeis_a187810

/-- The `m`-th prime, indexed from `0`. -/
noncomputable def pr (m : ℕ) : ℕ := Nat.nth Nat.Prime m

/-- The number of primes in the open interval `(pr m * n, pr (m+1) * n)`. -/
noncomputable def cnt (n m : ℕ) : ℕ :=
  ((Finset.Ioo (pr m * n) (pr (m + 1) * n)).filter Nat.Prime).card

/-- A187810(n): the smallest `pr m` whose interval contains exactly 3 primes. -/
noncomputable def a (n : ℕ) : ℕ := pr (sInf {m : ℕ | cnt n m = 3})

theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
      ∀ n : ℕ, 5 ≤ n → a n = 2 ∨ ((a n).Prime ∧ (a n + 2).Prime) := by
  sorry

end OMA.S_oeis_a187810
