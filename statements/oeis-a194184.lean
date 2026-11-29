import Mathlib

/-!
# OEIS A194184: Ramanujan primes minus Ramanujan primes of the second kind

Source: https://oeis.org/A194184
Credit: Sudharsan Rajendiran

A194184(n) = A104272(n) - A193507(n) (offset 1), where A104272(n) = R_n is the n-th Ramanujan
prime (the least number such that `pi(x) - pi(x/2) >= n` for all `x >= R_n`) and A193507(n) is the
least prime `p` such that `pi(x) - pi(x/2) >= n` for all primes `x >= p`. The entry conjectures
(1) that the sequence is unbounded and (2) that the lower asymptotic density of the nonzero terms
is positive. We state both, as a conjunction; (2) is stated as: there are `c > 0` and `N0` with
`#{1 <= n <= N : a(n) != 0} >= c * N` for all `N >= N0` (equivalent to a positive lower density).

Conventions: `pi = Nat.primeCounting`; since `pi(x) - pi(x/2)` for real `x` only changes at integers
and equals its value at `floor x`, it suffices to quantify over natural `x` with `x / 2` the floor
division. The difference is taken in `ℤ`.
-/

namespace OMA.S_oeis_a194184

/-- The number of primes in `(x/2, x]`. -/
def f (x : ℕ) : ℕ := Nat.primeCounting x - Nat.primeCounting (x / 2)

/-- A104272(n): the n-th Ramanujan prime. -/
noncomputable def R (n : ℕ) : ℕ := sInf {a : ℕ | ∀ x : ℕ, a ≤ x → n ≤ f x}

/-- A193507(n): the n-th Ramanujan prime of the second kind. -/
noncomputable def R2 (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ∀ x : ℕ, x.Prime → p ≤ x → n ≤ f x}

/-- A194184(n) = A104272(n) - A193507(n). -/
noncomputable def a (n : ℕ) : ℤ := (R n : ℤ) - R2 n

theorem main :
    (∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ M < a n) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        c * N ≤ (((Finset.Icc 1 N).filter (fun n => a n ≠ 0)).card : ℝ)) := by
  sorry

end OMA.S_oeis_a194184
