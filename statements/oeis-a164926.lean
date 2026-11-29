import Mathlib

/-!
# A164926: least prime p such that x^2+x+p is prime for x=0..n-1 and composite for x=n

Source: https://oeis.org/A164926
Credit: @max-otc

Claim: a(16)=17 and a(40)=41; the only terms below 10^12 are those with index in 1..13, 16 or 40; and every Euler lucky number (2,3,5,11,17,41) is a term of the sequence.
Conventions: offset 1; `IsTerm n p` says p is the least prime with the property for n (so no existence is assumed), and a term is a p with `IsTerm n p` for some n ≥ 1.
Not stated here: the conditional claim that, assuming the prime k-tuples conjecture, the sequence is defined for all n>0 (Mollin's theorem 2.1).
-/

namespace OMA.S_oeis_a164926

/-- `Good n p`: p is prime, x^2+x+p is prime for all x<n and composite at x=n. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ (∀ x < n, (x ^ 2 + x + p).Prime) ∧ ¬ (n ^ 2 + n + p).Prime

/-- `IsTerm n p`: p is the least prime with `Good n p`, i.e. a(n) = p. -/
def IsTerm (n p : ℕ) : Prop :=
  Good n p ∧ ∀ q < p, ¬ Good n q

theorem main :
    IsTerm 16 17 ∧ IsTerm 40 41 ∧
    (∀ n p : ℕ, 1 ≤ n → IsTerm n p → p < 10 ^ 12 →
        n ∈ Finset.Icc 1 13 ∪ {16, 40}) ∧
    (∀ p ∈ ({2, 3, 5, 11, 17, 41} : Finset ℕ), ∃ n : ℕ, 1 ≤ n ∧ IsTerm n p) := by
  sorry

end OMA.S_oeis_a164926
