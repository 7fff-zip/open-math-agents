import Mathlib

/-!
# A166245: Positive integers whose stopped Collatz trajectory never exceeds its start.

Source: https://oeis.org/A166245
Credit: @Aryan-Poonacha

The OEIS name and the example at 1 stop the trajectory upon reaching 1.
I keep that value fixed thereafter. Strict comparisons concern positive
iteration counts, since the zeroth iterate is the starting value.
-/

namespace OMA.S_oeis_a166245

def step (x : ℕ) : ℕ :=
  if x = 1 then 1 else if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def members : Set ℕ := {x | 0 < x ∧ ∀ k : ℕ, step^[k] x ≤ x}

def noNontrivialCycles : Prop :=
  ∀ x : ℕ, 2 < x → ∀ k : ℕ, 0 < k → step^[k] x ≠ x

def strictAtMembers : Prop :=
  ∀ x : ℕ, 2 < x → (x ∈ members ↔ ∀ k : ℕ, 0 < k → step^[k] x < x)

def reachesMember (x : ℕ) : Prop := ∃ k : ℕ, step^[k] x ∈ members

def collatzConjecture : Prop :=
  ∀ x : ℕ, 0 < x → ∃ k : ℕ, step^[k] x = 1

theorem main :
    (noNontrivialCycles ↔ strictAtMembers) ∧
    (∀ x : ℕ, 0 < x → ((∃ b : ℕ, ∀ k : ℕ, step^[k] x ≤ b) ↔ reachesMember x)) ∧
    (collatzConjecture ↔ strictAtMembers ∧ ∀ x : ℕ, 0 < x → reachesMember x) := by
  sorry

end OMA.S_oeis_a166245
