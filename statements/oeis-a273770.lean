import Mathlib

/-!
# A273770: the cutoff for runs of primes.

Source: https://oeis.org/A273770
Credit: @Aryan-Poonacha

The program searches prime constants p. For such p every polynomial value
is at least two, so the first nonprime is the first composite. Raising the
positive cutoff to the tenth power expresses p < 10^(5+n/10) exactly.
The source discusses possible alternative cutoffs without specifying one.
-/

namespace OMA.S_oeis_a273770

def value (n p x : ℕ) : ℕ := p + (2*n+1)*x + x^2

def stops (n p : ℕ) : Set ℕ := {x | ¬ (value n p x).Prime}

noncomputable def first (n p : ℕ) : ℕ := sInf (stops n p)

def primeTupleConjecture : Prop := ∀ H : Finset ℕ,
    (∀ m : ℕ, m.Prime → ∃ t : ℕ, ∀ h ∈ H, ¬ m ∣ t+h) →
    ∀ B : ℕ, ∃ q : ℕ, B < q ∧ ∀ h ∈ H, (q+h).Prime

theorem main :
    (∀ n : ℕ, (∀ p : ℕ, p.Prime → p^10 < 10^(50+n) →
      IsLeast (stops n p) (first n p)) ∧
      ∃ M : ℕ, IsGreatest {d : ℕ | ∃ p : ℕ, p.Prime ∧ p^10 < 10^(50+n) ∧ first n p = d} M) ∧
    (primeTupleConjecture → ∀ n L : ℕ, ∃ p : ℕ, p.Prime ∧ L < first n p ∧
      ∀ x ≤ L, (value n p x).Prime) := by
  sorry

end OMA.S_oeis_a273770
