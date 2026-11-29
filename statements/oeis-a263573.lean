import Mathlib

/-!
# OEIS A263573: intersection of A024365 and A129912

Source: https://oeis.org/A263573

Credit: @max-otc

Claim: the set of numbers that are both areas of primitive Pythagorean triangles (A024365) and products of distinct primorials (A129912) is infinite, and its 12th and 13th terms (offset 1) are 200560490130 and 401120980260.
Conventions: primorials are 2, 6, 30, ... (product of the first k primes, k ≥ 1); the empty product 1 counts as a product of distinct primorials. The terms are indexed from 1, so a(12) and a(13) are `Nat.nth` at indices 11 and 12.
-/

namespace OMA.S_oeis_a263573

/-- n is the area of a right triangle with coprime positive integer sides (A024365). -/
def IsArea (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ Nat.Coprime a b ∧ 2 * n = a * b

/-- n is a product of distinct primorials 2, 6, 30, ... (A129912). -/
def IsPrimorialProd (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, 0 ∉ s ∧ n = ∏ k ∈ s, ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The intersection of A024365 and A129912. -/
def S : Set ℕ := {n | IsArea n ∧ IsPrimorialProd n}

theorem main : S.Infinite ∧ Nat.nth (fun n => n ∈ S) 11 = 200560490130 ∧
    Nat.nth (fun n => n ∈ S) 12 = 401120980260 := by
  sorry

end OMA.S_oeis_a263573
