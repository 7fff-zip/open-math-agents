import Mathlib

/-!
# OEIS A294179: finitely many Carmichael terms

Source: https://oeis.org/A294179
Credit: @max-otc

Claim: the sequence a(n) (smallest k with n prime factors such that p^k ≡ p (mod k) for every prime p dividing k) contains only finitely many Carmichael numbers.
Conventions: offset 1; 'n prime factors' is taken as n distinct prime factors (terms are squarefree, so this agrees with counting multiplicity). Carmichael means composite, squarefree, and (p-1) ∣ (m-1) for every prime p ∣ m. The statement ranges over n ≥ 3, as in the comment.
Not stated here: the open question about the smallest n ≥ 3 with a(n) not Carmichael, the question whether all composite terms are odd, and the inequality a(n) ≤ A006931(n).
-/

namespace OMA.S_oeis_a294179

/-- a(n): the smallest k with n distinct prime factors such that p^k ≡ p (mod k) for every prime p dividing k. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.primeFactors.card = n ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ^ k ≡ p [MOD k]}

/-- Carmichael number via Korselt's criterion: composite, squarefree, and p-1 divides m-1 for every prime p dividing m. -/
def IsCarmichael (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1)

theorem main : {n : ℕ | 3 ≤ n ∧ IsCarmichael (a n)}.Finite := by
  sorry

end OMA.S_oeis_a294179
