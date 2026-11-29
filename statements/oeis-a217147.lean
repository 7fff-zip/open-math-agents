import Mathlib

/-!
# OEIS A217147: primes after which at least four classes mod 7 are equally represented

Source: https://oeis.org/A217147
Credit: Sudharsan Rajendiran

A217147 lists the primes p such that, among the primes up to p, at least four distinct residue
classes modulo 7 are equally represented. The entry comments: only after 13 and 223 are five of the
congruence classes modulo 7 equally represented, and conjectures that this holds permanently.

Formalization (chosen reading): for a prime p and a class r, let cnt p r be the number of primes
q ≤ p with q ≡ r (mod 7). Five classes are equally represented after p if there are five distinct
classes r among the invertible classes 1..6 whose counts cnt p r are all equal to the same positive
value. (The class 0 contains only the prime 7, and requiring a positive common count excludes the
trivial coincidence of empty classes among the first few primes.) The conjecture: this happens only
for p = 13 and p = 223.
-/

namespace OMA.S_oeis_a217147

/-- The number of primes q ≤ p with q % 7 = r. -/
def cnt (p r : ℕ) : ℕ := ((Finset.range (p + 1)).filter (fun q => q.Prime ∧ q % 7 = r)).card

/-- After p, five distinct classes among 1..6 mod 7 have the same positive number of primes. -/
def FiveEqual (p : ℕ) : Prop :=
  ∃ S ⊆ Finset.Icc 1 6, S.card = 5 ∧ ∃ v : ℕ, 0 < v ∧ ∀ r ∈ S, cnt p r = v

/-- Conjecture: five classes mod 7 are equally represented only after the primes 13 and 223. -/
theorem main : ∀ p : ℕ, p.Prime → (FiveEqual p ↔ p = 13 ∨ p = 223) := by
  sorry

end OMA.S_oeis_a217147
