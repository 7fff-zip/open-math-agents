import Mathlib

/-!
# A160364: First simultaneous weak descent of two Collatz statistics with at least one strict descent.

Source: https://oeis.org/A160364
Credit: @Aryan-Poonacha

The state n denotes the positive odd integer 2n+1. A step takes this
integer to the odd part of 3(2n+1)+1. Thus reaching state zero is the
odd-iterate form of the Collatz conjecture: even inputs first halve to
an odd input, and the accelerated steps omit only divisions by two.
-/

namespace OMA.S_oeis_a160364

def step (n : ℕ) : ℕ :=
  ((3 * n + 2) / 2 ^ (3 * n + 2).factorization 2 - 1) / 2

def weight (n : ℕ) : ℕ := (Nat.digits 2 (2 * n + 1)).count 1

/-- The nonzero doubling orbits modulo 2n+1, using the divisor formula of A006694. -/
noncomputable def cosets (n : ℕ) : ℕ :=
  ∑ d ∈ (2 * n + 1).divisors.erase 1, d.totient / orderOf (2 : ZMod d)

def drops (n m : ℕ) : Prop :=
  (weight m < weight n ∧ cosets m ≤ cosets n) ∨
    (weight m ≤ weight n ∧ cosets m < cosets n)

theorem main : (∀ n : ℕ, 0 < n → ∃ k : ℕ, drops n (step^[k] n)) →
    ∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0 := by
  sorry

end OMA.S_oeis_a160364
