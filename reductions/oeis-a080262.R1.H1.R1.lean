import OMAReductions.R_oeis_a080262_R1
import Mathlib

/-!
# Catalan's equation when one side is a power of two

Target: step `oeis-a080262.R1.H1` (Catalan: `8, 9` are the only consecutive perfect powers).

The classical elementary case is the one where one of the two numbers is a power of `2`:
* `x + 1 = 2^k`, `x = a^b`: for even `b`, `a^b` is an odd square, `≡ 1 (mod 4)`, while
  `2^k - 1 ≡ 3 (mod 4)`; for odd `b`, `a^b + 1 = (a + 1) Q` with `Q = ∑_{i<b} (-a)^i` odd, so
  `Q = 1` and `a^b = a`.
* `x = 2^k`, `x + 1 = c^d`: for odd `d`, `c^d - 1 = (c - 1) Q` with `Q = ∑_{i<d} c^i` odd, so
  `Q = 1`; for even `d`, `e = c^(d/2)` has `(e - 1)(e + 1) = 2^k`, so both are powers of two
  differing by `2`, whence `e = 3` and `x = 8`.

* `H1`: `x` or `x + 1` is a power of two;
* `H2`: neither is (the case needing Mihăilescu's theorem).
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a080262_R1_H1_R1

open OMA.S_oeis_a080262

/-- Consecutive perfect powers, one of which is a power of two. -/
def H1 : Prop := ∀ x : ℕ, IsPerfectPower x → IsPerfectPower (x + 1) →
  ((∃ k : ℕ, x = 2 ^ k) ∨ (∃ k : ℕ, x + 1 = 2 ^ k)) → x = 8

/-- Consecutive perfect powers, neither a power of two. -/
def H2 : Prop := ∀ x : ℕ, IsPerfectPower x → IsPerfectPower (x + 1) →
  ¬ ((∃ k : ℕ, x = 2 ^ k) ∨ (∃ k : ℕ, x + 1 = 2 ^ k)) → x = 8

theorem main : H1 → H2 → OMA.R_oeis_a080262_R1.H1 := by
  intro h1 h2 x hx hx1
  by_cases h : (∃ k : ℕ, x = 2 ^ k) ∨ (∃ k : ℕ, x + 1 = 2 ^ k)
  · exact h1 x hx hx1 h
  · exact h2 x hx hx1 h

end OMA.R_oeis_a080262_R1_H1_R1
