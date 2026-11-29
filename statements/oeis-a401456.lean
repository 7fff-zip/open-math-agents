import Mathlib

/-!
# OEIS A401456: Window length for consecutive Legendre symbols mod prime(n)

Source: https://oeis.org/A401456
Credit: Sudharsan Rajendiran

For `p = prime(n)` (offset 2, so `p ≥ 3`), A401456(n) is the smallest `m` such that the
`m`-tuples `((x/p), ((x+1)/p), ..., ((x+m-1)/p))` of consecutive Legendre symbols are pairwise
distinct for `x = 0, ..., p-1`. The entry conjectures that `a(n)/log_2(p) → 2` as `n → ∞`
through a set of natural density `1`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; the Legendre symbol `(a/p)` for the odd
prime `p` is `jacobiSym a p` (equal to `legendreSym p a`), taken of the integer `x + i`, so the
arguments are read mod `p`. The natural density of `A ⊆ ℕ` is the limit of
`#{n ∈ A : n ≤ N} / N`; convergence through `A` is convergence along `atTop ⊓ principal A`.
-/

namespace OMA.S_oeis_a401456

/-- `prime(n)`, the `n`-th prime, with `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The length-`m` window of Legendre symbols mod `p` starting at `x`. -/
def window (p m x : ℕ) : Fin m → ℤ := fun i => jacobiSym ((x : ℤ) + i) p

/-- A401456(n): the smallest `m` such that the windows at `x = 0, ..., p-1` are pairwise
distinct, where `p = prime(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | Set.InjOn (window (prime n) m) (Set.Iio (prime n))}

/-- Conjecture: `a(n)/log_2(prime(n)) → 2` through a set of natural density `1`. -/
theorem main :
    ∃ A : Set ℕ,
      Filter.Tendsto (fun N : ℕ => ({n | n ∈ A ∧ n ≤ N}.ncard : ℝ) / N) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / Real.logb 2 (prime n))
        (Filter.atTop ⊓ Filter.principal A) (nhds 2) := by
  sorry

end OMA.S_oeis_a401456
