import Mathlib

/-!
# A268694: a prime plus a power of two.

Source: https://oeis.org/A268694
Credit: @Aryan-Poonacha

A156695 excludes two positive exponents even when equal. A268693 excludes
two distinct positive exponents, and A268694 removes the multiples of 255.
The exponent x in the conclusion may be zero, as required by the term 3.
-/

namespace OMA.S_oeis_a268694

def inA156695 (n : ℕ) : Prop := Odd n ∧ ¬ ∃ p a b : ℕ,
    p.Prime ∧ 0 < a ∧ 0 < b ∧ n = p + 2^a + 2^b

def inA268694 (n : ℕ) : Prop := Odd n ∧ ¬ (255 ∣ n) ∧ ¬ ∃ p a b : ℕ,
    p.Prime ∧ 0 < a ∧ a < b ∧ n = p + 2^a + 2^b

theorem main :
    ((∀ n : ℕ, inA156695 n → 5 < n → 255 ∣ n) →
      ∀ n : ℕ, inA268694 n → 1 < n → ∃ p x : ℕ, p.Prime ∧ n = p + 2^x) ∧
    (144465 - 2^2 = (144461 : ℕ) ∧ Nat.Prime 144461) ∧
    (4330455 - 2^8 = (4330199 : ℕ) ∧ Nat.Prime 4330199) := by
  sorry

end OMA.S_oeis_a268694
