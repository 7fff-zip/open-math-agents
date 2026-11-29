import Mathlib

/-!
# A155764 Conjectures 1 and 2 (Ya-Ping Lu)

Source: https://oeis.org/A155764
Credit: @max-otc

Conjecture 1: a(n) < 0.138*log(A155765(n))^3.6 for n > 4, where A155765(n) is the n-th position of a record in A047160 and a(n) = A047160(A155765(n)).
Conjecture 2: if Conjecture 1 and Goldbach's conjecture hold, then every integer m > 22 has d < 0.138*log(m)^3.6 with m-d and m+d both prime.
Conventions: A047160(m) for m ≥ 2 is the least k ≥ 0 with m-k, m+k both prime, or -1 if none. Records are strict (first term m = 2 counts). Indices start at 1, so A155765(n) is Nat.nth at n-1.
The theorem states the conjunction of Conjecture 1 and Conjecture 2 (the latter as an implication).
-/

namespace OMA.S_oeis_a155764

open Classical in
/-- A047160 for m ≥ 2: least k with m-k and m+k prime, or -1 if none. -/
noncomputable def A047160 (m : ℕ) : ℤ :=
  if h : ∃ k : ℕ, (m - k).Prime ∧ (m + k).Prime then (Nat.find h : ℤ) else -1

/-- m ≥ 2 is a strict record position of A047160. -/
def IsRec (m : ℕ) : Prop :=
  2 ≤ m ∧ ∀ j, 2 ≤ j → j < m → A047160 j < A047160 m

/-- A155765(n), with n ≥ 1. -/
noncomputable def A155765 (n : ℕ) : ℕ := Nat.nth IsRec (n - 1)

/-- A155764(n) = A047160(A155765(n)). -/
noncomputable def A155764 (n : ℕ) : ℤ := A047160 (A155765 n)

theorem main :
    (∀ n : ℕ, 5 ≤ n →
      (A155764 n : ℝ) < 0.138 * (Real.log (A155765 n : ℝ)) ^ (3.6 : ℝ)) ∧
    ((∀ n : ℕ, 5 ≤ n →
        (A155764 n : ℝ) < 0.138 * (Real.log (A155765 n : ℝ)) ^ (3.6 : ℝ)) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) →
      ∀ m : ℕ, 22 < m → ∃ d : ℕ, (m - d).Prime ∧ (m + d).Prime ∧
        (d : ℝ) < 0.138 * (Real.log (m : ℝ)) ^ (3.6 : ℝ)) := by
  sorry

end OMA.S_oeis_a155764
