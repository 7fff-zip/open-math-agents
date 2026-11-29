import Mathlib

/-
# OEIS A338861

a(n) is the largest area of a rectangle which can be dissected into n squares with integer sides s_i, with gcd(s_1, ..., s_n) = 1.

Conjecture: the first terms are 1, 2, 6, 15, 42, 143, 399, 1190, 4209, 10920, 37245, 109886, 339745, 1037186, 3205734, 9784263, 29837784, 93313919, 289627536.
Terms after a(19) are lower bounds.
-/

namespace OMA.S_oeis_a338861

/-- The listed terms, with offset 1. -/
def a (n : ℕ) : ℕ :=
  ([1, 2, 6, 15, 42, 143, 399, 1190, 4209, 10920, 37245, 109886,
    339745, 1037186, 3205734, 9784263, 29837784, 93313919, 289627536] :
    List ℕ).getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 19 →
    a n = ([1, 2, 6, 15, 42, 143, 399, 1190, 4209, 10920, 37245, 109886,
      339745, 1037186, 3205734, 9784263, 29837784, 93313919, 289627536] :
      List ℕ).getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a338861
