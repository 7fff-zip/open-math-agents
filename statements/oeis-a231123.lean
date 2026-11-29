import Mathlib

/-!
# OEIS A231123: values T(n,k) making x^(4n+2) - T(n,k) x^(2n+1) + 1 reducible

Source: https://oeis.org/A231123
Credit: Sudharsan Rajendiran

A231123 is the array T(n,k), n ≥ 1, k ≥ 2, with
T(n,k) = Sum_{i=0..n} (-1)^(n+i) * C(n+i,2i) * (2n+1)/(2i+1) * k^(2i+1).
(The OEIS name prints the factor as n/(2i+1); the PARI program and the data use p/(2i+1) with
p = 2n+1, e.g. T(1,k) = k^3 - 3k, T(2,k) = k^5 - 5k^3 + 5k; we follow the program and data.)
The entry states that x^(4n+2) - T(n,k) x^(2n+1) + 1 is reducible, and conjectures that for prime
p = 2n+1 these are the only values where this holds.

Formalization: reducibility is over ℚ (equivalently over ℤ, the polynomial being monic), stated
as `¬ Irreducible`. Chosen reading of only values: for prime 2n+1 and integer c ≥ 2, the
polynomial x^(4n+2) - c x^(2n+1) + 1 is reducible iff c = T(n,k) for some integer k ≥ 2. (The
range c ≥ 2 is needed: all array values are ≥ 2, while e.g. c = 0, or c = 1 with 2n+1 = 5, also
give reducible polynomials.) We state both claims as a conjunction.
-/

namespace OMA.S_oeis_a231123

/-- A231123: T(n,k) = Sum_{i=0..n} (-1)^(n+i) C(n+i,2i) (2n+1)/(2i+1) k^(2i+1), computed in ℚ
(it is an integer). -/
def T (n : ℕ) (k : ℤ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ (n + i) * (Nat.choose (n + i) (2 * i) : ℚ) * (2 * n + 1) / (2 * i + 1) *
      (k : ℚ) ^ (2 * i + 1)

open Polynomial in
/-- The polynomial x^(4n+2) - c x^(2n+1) + 1 over ℚ. -/
noncomputable def P (n : ℕ) (c : ℚ) : ℚ[X] :=
  X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) + 1

/-- The stated property for all n ≥ 1, k ≥ 2, and the conjectured converse for prime 2n+1. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, 2 ≤ k → ¬ Irreducible (P n (T n k))) ∧
    (∀ n : ℕ, 1 ≤ n → (2 * n + 1).Prime → ∀ c : ℤ, 2 ≤ c →
      (¬ Irreducible (P n (c : ℚ)) ↔ ∃ k : ℤ, 2 ≤ k ∧ (c : ℚ) = T n k)) := by
  sorry

end OMA.S_oeis_a231123
