import Mathlib

/-!
# OEIS A194217: Ramanujan primes minus Labos primes

Source: https://oeis.org/A194217
Credit: Sudharsan Rajendiran

A194217(n) = A104272(n) - A080359(n) (offset 1), where A104272(n) = R_n is the n-th Ramanujan
prime (the least number such that `pi(x) - pi(x/2) >= n` for all `x >= R_n`) and A080359(n) is the
least integer `x > 0` such that the number of primes in `(x/2, x]` equals `n`. The entry
conjectures that the asymptotic density of the nonzero terms is `3/4`. We state:
`#{1 <= n <= N : a(n) != 0} / N` tends to `3/4`.

Conventions: `pi = Nat.primeCounting`; since `pi(x) - pi(x/2)` for real `x` only changes at integers
and equals its value at `floor x`, it suffices to quantify over natural `x` with `x / 2` the floor
division. The difference is taken in `ℤ`.
-/

namespace OMA.S_oeis_a194217

/-- The number of primes in `(x/2, x]`. -/
def f (x : ℕ) : ℕ := Nat.primeCounting x - Nat.primeCounting (x / 2)

/-- A104272(n): the n-th Ramanujan prime. -/
noncomputable def R (n : ℕ) : ℕ := sInf {a : ℕ | ∀ x : ℕ, a ≤ x → n ≤ f x}

/-- A080359(n): the least `x > 0` with exactly `n` primes in `(x/2, x]`. -/
noncomputable def L (n : ℕ) : ℕ := sInf {x : ℕ | 0 < x ∧ f x = n}

/-- A194217(n) = A104272(n) - A080359(n). -/
noncomputable def a (n : ℕ) : ℤ := (R n : ℤ) - L n

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a n ≠ 0)).card : ℝ) / N)
      Filter.atTop (nhds (3 / 4)) := by
  sorry

end OMA.S_oeis_a194217
