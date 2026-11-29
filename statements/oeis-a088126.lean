import Mathlib

/-!
# OEIS A088126: least x such that x + 3x^2 + 6x^3 + ... + (n(n+1)/2)x^n is triangular

Source: https://oeis.org/A088126
Credit: Sudharsan Rajendiran

Let f(n, x) = x + 3x^2 + 6x^3 + ... + (n(n+1)/2)x^n. A088126(n) (offset 1) is the least x such that
f(n, x) is a triangular number, or 0 if no such x exists. The OEIS entry says that the zero values
are conjectures (Wasserman searched a(4) up to x = 10^7, a(5) up to x = 10^6 and the rest up to
x = 10^4). The listed data (n = 1..104) are 0 except a(1) = 1, a(2) = 18, a(3) = 1, a(8) = 1,
a(20) = 1, a(34) = 1. We state the conjecture that all listed zero values are correct: for every
n in 1..104 other than 1, 2, 3, 8, 20, 34, f(n, x) is not triangular for any x ≥ 1.

Conventions: x ranges over positive integers (x = 0 would give the triangular number 0); a natural
number v is triangular iff `∃ m, 2 * v = m * (m + 1)`.
-/

namespace OMA.S_oeis_a088126

/-- f(n, x) = Σ_{k=1}^{n} (k(k+1)/2) x^k. -/
def f (n x : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, k * (k + 1) / 2 * x ^ k

/-- v is a triangular number. -/
def IsTriangular (v : ℕ) : Prop := ∃ m : ℕ, 2 * v = m * (m + 1)

theorem main :
    ∀ n ∈ Finset.Icc 1 104, n ∉ ({1, 2, 3, 8, 20, 34} : Finset ℕ) →
      ∀ x : ℕ, 1 ≤ x → ¬ IsTriangular (f n x) := by
  sorry

end OMA.S_oeis_a088126
