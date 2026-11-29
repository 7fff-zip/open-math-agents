import Mathlib

/-!
# A113593: Minimal differences that appear in arithmetic progressions of primes.

Source: https://oeis.org/A113593
Credit: @Aryan-Poonacha

A033188 states Wilson's conjecture for lengths at least eight. Its
one-term progression has minimum difference zero. A113593 lists the
distinct minima in increasing order, so its terms are specified by membership.
-/

namespace OMA.S_oeis_a113593

def differences (n : ℕ) : Set ℕ :=
  {d | (1 < n → 0 < d) ∧ ∃ a : ℕ, ∀ j : Fin n, (a + j.val * d).Prime}

theorem main :
    (∀ n : ℕ, 8 ≤ n → IsLeast (differences n) (primorial n)) →
    ∀ d : ℕ, (∃ n : ℕ, 0 < n ∧ IsLeast (differences n) d) ↔
      d = 0 ∨ d = 150 ∨ ∃ k : ℕ, d = primorial k := by
  sorry

end OMA.S_oeis_a113593
