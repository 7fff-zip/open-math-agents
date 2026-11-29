import Mathlib

/-!
# OEIS A074796: Count of k ≤ n with tau(k) ≡ 2 (mod 3)

Source: https://oeis.org/A074796
Credit: Sudharsan Rajendiran

A074796(n) is the number of numbers `k ≤ n` such that `tau(k) ≡ 2 (mod 3)`, where `tau(k)` is the
number of divisors of `k`. The entry notes `a(n) ~ c n` and Amiram Eldar (Feb 01 2025) states that the
constant is conjecturally `3 ζ(3) / π^2 = 0.36538...`. We state `a(n) / n → 3 ζ(3) / π^2`.

Conventions: offset 1, `k` ranges over `1..n`; `tau(k) = (Nat.divisors k).card`; `ζ(3)` is written as
the real series `∑' m : ℕ, 1 / (m + 1)^3`.
-/

namespace OMA.S_oeis_a074796

/-- A074796(n): the number of `k` in `1..n` whose number of divisors is `≡ 2 (mod 3)`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => (Nat.divisors k).card % 3 = 2)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
      (nhds (3 * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3) / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a074796
