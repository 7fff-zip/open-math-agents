import Mathlib

/-!
# OEIS A307706

Name: Number of unitary divisors of n that are smaller than sqrt((sqrt(2) - 1)*n).
Offset: 1,10

Comments:
Related to A024359:
Note that all the primitive Pythagorean triangles are given by
A = min{2*u*v, u^2 - v^2}, B = max{2*u*v, u^2 - v^2}, C = u^2 + v^2,
where u, v are coprime positive integers, u > v and u - v is odd.
A024359(n) = a(n) for odd n; A024359(n) = a(n/2) for n divisible by 4.
For k >= 2, the earliest occurrence of k is at n = A132404(k)/2 if A132404(k) is even
(and thus being a multiple of 4). Conjecture: this is always the case.

OEIS A024359: Number of primitive Pythagorean triangles with short leg A.
OEIS A132404: Smallest short legs 'A' of exactly k primitive Pythagorean triangles or 0 if no
such number exists.
-/

namespace OMA.S_oeis_a307706

open scoped Classical

/-- OEIS A307706: number of unitary divisors `d` of `n` (`d ∣ n` and `gcd(d, n/d) = 1`)
satisfying `d < sqrt((sqrt 2 - 1) * n)`. -/
noncomputable def a307706 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun d =>
    d ∣ n ∧ Nat.Coprime d (n / d) ∧ (d : ℝ) < Real.sqrt ((Real.sqrt 2 - 1) * (n : ℝ))).card

/-- OEIS A024359: number of primitive Pythagorean triangles with short leg `A`, i.e., pairs `(B, C)`
of natural numbers with `A < B`, `Nat.Coprime A B`, and `A^2 + B^2 = C^2`. -/
noncomputable def a024359 (A : ℕ) : ℕ :=
  Nat.card {p : ℕ × ℕ // A < p.1 ∧ Nat.Coprime A p.1 ∧ A ^ 2 + p.1 ^ 2 = p.2 ^ 2}

/-- OEIS A132404: smallest positive integer `A` that is the short leg of exactly `k` primitive
Pythagorean triangles, or `0` if no such integer exists. -/
noncomputable def a132404 (k : ℕ) : ℕ :=
  if h : ∃ A : ℕ, 1 ≤ A ∧ a024359 A = k then Nat.find h else 0

/-- `n ≥ 1` is the earliest occurrence of `k` in OEIS A307706. -/
def IsEarliestOcc (k n : ℕ) : Prop :=
  1 ≤ n ∧ a307706 n = k ∧ ∀ m : ℕ, 1 ≤ m → m < n → a307706 m ≠ k

/-- Conjecture from OEIS A307706: for every `k ≥ 2`, `A132404(k)` is a positive multiple of `4`
and the earliest occurrence of `k` in A307706 is `n = A132404(k) / 2`. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k →
      a132404 k ≠ 0 ∧ 4 ∣ a132404 k ∧ IsEarliestOcc k (a132404 k / 2) := by
  sorry

end OMA.S_oeis_a307706
