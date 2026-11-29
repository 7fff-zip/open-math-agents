import Mathlib

/-!
# Perfect powers preserved in the Cat's tongue permutation

Source: https://oeis.org/A366278. The maximal perfect-power exponent of
an integer greater than one is the gcd of its prime exponents (A052409).
A366275 applies A057889 and then A163511. The latter is characterized
by two initial values and a recurrence on the quotient by two.
-/

namespace OMA.S_oeis_a366278

def powerExponent (n : ℕ) : ℕ :=
  n.primeFactors.gcd fun p => n.factorization p

def reverseOddPart (n : ℕ) : ℕ :=
  let twos := 2 ^ n.factorization 2
  twos * Nat.ofDigits 2 ((Nat.digits 2 (n / twos)).reverse)

noncomputable def shiftPrimes (n : ℕ) : ℕ :=
  n.primeFactors.prod fun p => (sInf {q : ℕ | p < q ∧ q.Prime}) ^ n.factorization p

def HasPermutationRule (f : ℕ → ℕ) : Prop :=
  f 0 = 1 ∧ f 1 = 2 ∧ ∀ n : ℕ, 0 < n →
    f (2 * n) = 2 * f n ∧ f (2 * n + 1) = shiftPrimes (f n)

theorem main :
    ∃ f : ℕ → ℕ, HasPermutationRule f ∧ ∀ n : ℕ, 1 < powerExponent n →
      powerExponent n = powerExponent (f (reverseOddPart n)) → powerExponent n = 2 := by
  sorry

end OMA.S_oeis_a366278
