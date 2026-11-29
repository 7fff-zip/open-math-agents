import Mathlib

/-!
# OEIS A262887: n = x^3 + y^2 + pi(z^2) with z-1 or z+1 prime

Source: https://oeis.org/A262887
Credit: Sudharsan Rajendiran

A262887(n) (offset 1) is the number of ordered ways to write n as x^3 + y^2 + pi(z^2) with
x ≥ 0, y ≥ 0, z > 0 and z-1 or z+1 prime, where pi(m) is the number of primes not exceeding m.
Zhi-Wei Sun conjectured (Oct 2015):
(i) a(n) > 0 for all n > 0; also each natural number can be written as x^2 + y^2 + pi(z^2) with
    0 ≤ x ≤ y, z > 0 and z-1 or z+1 prime;
(ii) any integer n > 1 can be written as x^3 + y^2 + pi(z^2) with x ≥ 0, y ≥ 0, z > 0 such that
    y or z is prime;
(iii) any integer n > 1 can be written as x^3 + pi(y^2) + pi(z^2) with x ≥ 0, y > 0, z > 0 and
    y or z prime; also each integer n > 1 can be written as x^2 + pi(p^2) + pi(q^2) with x ≥ 0,
    p ≥ q > 0 and p prime.
We state all five claims as a conjunction.

Conventions: all variables range over ℕ; pi is `Nat.primeCounting`; z - 1 is natural subtraction
(for z = 1 it is 0, which is not prime, as intended). Natural numbers include 0.
-/

namespace OMA.S_oeis_a262887

/-- The representations counted by A262887(n). -/
def Reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.2.2 ∧ ((t.2.2 - 1).Prime ∨ (t.2.2 + 1).Prime) ∧
    t.1 ^ 3 + t.2.1 ^ 2 + Nat.primeCounting (t.2.2 ^ 2) = n}

/-- A262887(n): the number of such representations. -/
noncomputable def a (n : ℕ) : ℕ := (Reps n).ncard

theorem main :
    (∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 0 < z ∧ ((z - 1).Prime ∨ (z + 1).Prime) ∧
      x ^ 3 + y ^ 2 + Nat.primeCounting (z ^ 2) = n) ∧
    (∀ n : ℕ, ∃ x y z : ℕ, x ≤ y ∧ 0 < z ∧ ((z - 1).Prime ∨ (z + 1).Prime) ∧
      x ^ 2 + y ^ 2 + Nat.primeCounting (z ^ 2) = n) ∧
    (∀ n : ℕ, 1 < n → ∃ x y z : ℕ, 0 < z ∧ (y.Prime ∨ z.Prime) ∧
      x ^ 3 + y ^ 2 + Nat.primeCounting (z ^ 2) = n) ∧
    (∀ n : ℕ, 1 < n → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ (y.Prime ∨ z.Prime) ∧
      x ^ 3 + Nat.primeCounting (y ^ 2) + Nat.primeCounting (z ^ 2) = n) ∧
    (∀ n : ℕ, 1 < n → ∃ x p q : ℕ, 0 < q ∧ q ≤ p ∧ p.Prime ∧
      x ^ 2 + Nat.primeCounting (p ^ 2) + Nat.primeCounting (q ^ 2) = n) := by
  sorry

end OMA.S_oeis_a262887
