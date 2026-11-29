import Mathlib

/-!
# OEIS A377182: Composite numbers in the distinct-remainder sequence

Source: https://oeis.org/A377182

The source excludes remainders 0 and 1. Its lexicographic rule is a
comparison of infinite sequences, which incorporates the requirement
that each chosen prefix can extend.
The missing-number conjecture is expressed as coverage of every composite.
-/

namespace OMA.S_oeis_a377182

def remainder (a : ℕ → ℕ) (i : ℕ) : ℕ := a i % a (i + 1)

def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ i, 0 < a i) ∧ Function.Injective (remainder a) ∧
    ∀ i, 1 < remainder a i ∧ 1 < Nat.gcd (a (i + 2)) (remainder a i)

def Earlier (a b : ℕ → ℕ) : Prop :=
  ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

theorem main :
    ∃ a : ℕ → ℕ, Valid a ∧ (∀ b, Valid b → a = b ∨ Earlier a b) ∧
      ∀ m : ℕ, 1 < m → ¬ m.Prime → ∃ i : ℕ, a i = m := by
  sorry

end OMA.S_oeis_a377182
