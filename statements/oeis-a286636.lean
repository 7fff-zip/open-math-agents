import Mathlib

/-!
# OEIS A286636: even numbers that are a sum of two squares plus 1

Source: https://oeis.org/A286636
Credit: Sudharsan Rajendiran

A286636 lists the even numbers that are a sum of two squares plus 1. A000952 lists the numbers
k == 2 (mod 4) that are orders of conference matrices. The entry for A000952 records the conjecture
that for k == 2 (mod 4) the necessary condition that k - 1 is a sum of two squares is also sufficient
for a conference matrix of order k to exist. R. J. Mathar (May 2017) remarks: if the conjecture in
A000952 is true, the two sequences are the same. We state this conditional claim.

Conventions: following A000952, a conference matrix of order k is a k x k matrix with entries in
{-1, 0, 1} such that A * A^T = (k - 1) I (over ℤ). The hypothesis is the A000952 conjecture; the
conclusion is equality of the two sets of positive integers listed by the two sequences.
-/

namespace OMA.S_oeis_a286636

/-- A conference matrix of order k exists (in the sense of A000952). -/
def HasConference (k : ℕ) : Prop :=
  ∃ A : Matrix (Fin k) (Fin k) ℤ,
    (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧ A * A.transpose = ((k : ℤ) - 1) • 1

/-- The conjecture in A000952: for k == 2 (mod 4), if k - 1 is a sum of two squares then a
conference matrix of order k exists. -/
def ConferenceConjecture : Prop :=
  ∀ k : ℕ, k % 4 = 2 → (∃ x y : ℕ, k - 1 = x ^ 2 + y ^ 2) → HasConference k

/-- The terms of A000952: numbers k == 2 (mod 4) that are orders of conference matrices. -/
def A000952 : Set ℕ := {k | k % 4 = 2 ∧ HasConference k}

/-- The terms of A286636: even numbers that are a sum of two squares plus 1. -/
def A286636 : Set ℕ := {k | Even k ∧ ∃ x y : ℕ, k = x ^ 2 + y ^ 2 + 1}

theorem main : ConferenceConjecture → A000952 = A286636 := by
  sorry

end OMA.S_oeis_a286636
