import Mathlib

/-!
# OEIS A401194: Missing largest incircle tangent lengths of Heronian triangles

Sources: https://oeis.org/A401194, https://oeis.org/A401193,
https://oeis.org/A003628, and https://oeis.org/A139530

The positive tangent lengths n, k, m determine sides n+k, k+m, m+n.
By Heron's formula the squared area is n*k*m*(n+k+m).
-/

namespace OMA.S_oeis_a401194

def Attained (n : ℕ) : Prop :=
  ∃ k m area : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ n ∧ n * k * m * (n + k + m) = area ^ 2

def InQuadraticRange (p : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = 2 * x ^ 2 + 5 * y ^ 2 ∧
    5 * y ^ 2 ≤ 4 * x ^ 2 ∧ 4 * x ^ 2 ≤ 20 * y ^ 2

theorem main :
    ∀ n : ℕ, (¬ Attained n) ↔
      n ≤ 2 ∨ (n.Prime ∧ (n % 8 = 5 ∨ n % 8 = 7)) ∨
      ∃ p : ℕ, p.Prime ∧ p % 24 = 13 ∧ n = 2 * p ∧ ¬ InQuadraticRange p := by
  sorry

end OMA.S_oeis_a401194
