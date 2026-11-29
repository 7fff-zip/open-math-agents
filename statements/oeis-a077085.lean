import Mathlib

/-!
# A077085: starting values whose phi(sigma + phi) orbit does not
converge

Source: https://oeis.org/A077085
Credit: @gaudinfrederic

Definition (OEIS): initial values such that the iteration of
`A077080(x) = phi(sigma(x) + phi(x))` started at `x` does not
converge.

Conjecture (verbatim in the entry): "These terms are only
conjectures." `main` states the conjectural content: each listed
term `x` has an orbit under `f(x) = phi(sigma(x) + phi(x))` that
never reaches a fixed point (i.e. does not converge); cf. the entry's
further comment "These terms survive 1000 iterations."

## Encoding

* `f x = Nat.totient (ArithmeticFunction.sigma 1 x + Nat.totient x)`
  is `phi(sigma(x) + phi(x))` verbatim.
* Reaching a fixed point means `f^(t+1) x = f^t x` for some `t`;
  "does not converge" is encoded as `f^(t+1) x ≠ f^t x` for all `t`.
-/

namespace OMA.S_oeis_a077085

/-- The iterated map of A077080: `f x = phi(sigma(x) + phi(x))`. -/
def f (x : ℕ) : ℕ :=
  Nat.totient (ArithmeticFunction.sigma 1 x + Nat.totient x)

/-- The conjecture in A077085: every listed initial value has an orbit
under `f` that never reaches a fixed point. -/
theorem main :
    ∀ x ∈ ({534, 556, 557, 580, 624, 702, 710, 738, 739, 740, 748, 784,
      789, 822, 823, 841, 852, 853, 900, 912, 913, 916, 924, 931, 938,
      960, 961, 962, 1020, 1021, 1029, 1032, 1033, 1034, 1065, 1089,
      1092, 1093, 1098, 1126, 1136} : Finset ℕ),
      ∀ t : ℕ, Nat.iterate f (t + 1) x ≠ Nat.iterate f t x := by
  sorry

end OMA.S_oeis_a077085
