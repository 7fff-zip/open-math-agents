import Mathlib

/-!
# A229492: Even numbers with exactly n unordered representations by two odd primes.

Source: https://oeis.org/A229492
Credit: @Aryan-Poonacha

An unordered representation is indexed by its smaller summand. A229492
uses odd primes and A000974 allows all primes. Extended cardinality keeps
the counts meaningful without assuming that every fiber is finite.
-/

namespace OMA.S_oeis_a229492

def reps (oddOnly : Bool) (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter fun p => p ≤ N-p ∧ p.Prime ∧ (N-p).Prime ∧
    (oddOnly = true → p % 2 = 1 ∧ (N-p) % 2 = 1)

def fiber (oddOnly : Bool) (n : ℕ) : Set ℕ :=
  {N | 0 < N ∧ N % 2 = 0 ∧ (reps oddOnly N).card = n}

def goldbach : Prop :=
  ∀ N : ℕ, 2 < N → N % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = N

theorem main :
    (goldbach ↔ (fiber true 0).encard = 2) ∧
    (fiber true 0).encard = (fiber false 0).encard + 1 ∧
    (fiber false 1).encard = (fiber true 1).encard + 1 ∧
    ∀ n : ℕ, 2 ≤ n → (fiber true n).encard = (fiber false n).encard := by
  sorry

end OMA.S_oeis_a229492
