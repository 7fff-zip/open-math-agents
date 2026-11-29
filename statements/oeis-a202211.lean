import Mathlib

/-!
# OEIS A202211: the recurrence a(n) = 2(gpf(a(n-1)) + gpf(a(n-2))) + 1

Source: https://oeis.org/A202211
Credit: Sudharsan Rajendiran

A202211 is defined by `a(1) = 2`, `a(2) = 3` and `a(n) = 2(gpf(a(n-1)) + gpf(a(n-2))) + 1` for
`n ≥ 3`, where `gpf` is the greatest prime factor. The OEIS entry poses two problems about this
recurrence with arbitrary initial terms: (a) for every `N`, do there exist initial terms for which the
sequence has least period of length `≥ N`? (b) do there exist initial terms for which the sequence has
no period? It conjectures that (a) has a positive answer and (b) a negative one. We state both as a
conjunction.

Conventions: initial terms `x, y ≥ 2` (so that `gpf` is defined), indexed from `0`:
`seq x y 0 = x`, `seq x y 1 = y`. `gpf n` is the largest element of `n.primeFactors`. A sequence `s`
is eventually periodic with period `p` if `s (n + p) = s n` for all large `n`; its least period is at
least `N` if it is eventually periodic and every positive eventual period is `≥ N`.
-/

namespace OMA.S_oeis_a202211

/-- Greatest prime factor (`0` for `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- The recurrence with initial terms `x, y`. -/
def seq (x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | n + 2 => 2 * (gpf (seq x y (n + 1)) + gpf (seq x y n)) + 1

/-- `s` is eventually periodic with period `p`. -/
def EvPeriodic (s : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ n₀, ∀ n ≥ n₀, s (n + p) = s n

/-- Conjecture: (a) least periods can be arbitrarily long; (b) every such sequence is eventually
periodic. -/
theorem main :
    (∀ N : ℕ, ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ (∃ p, 0 < p ∧ EvPeriodic (seq x y) p) ∧
        ∀ p, 0 < p → EvPeriodic (seq x y) p → N ≤ p) ∧
      ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → ∃ p, 0 < p ∧ EvPeriodic (seq x y) p := by
  sorry

end OMA.S_oeis_a202211
