import Mathlib

/-!
# OEIS A386915: Numbers k such that k^3 - 1 is a triprime

Source: https://oeis.org/A386915
Credit: Sudharsan Rajendiran

A386915 lists the numbers `k` such that `k^3 - 1` is a triprime (has exactly three prime factors
counted with multiplicity). The entry remarks:
(1) if `k` is odd, `k - 1 = 2*p` for a prime `p` such that `4*p^2 + 6*p + 3` is prime, and the
Generalized Bunyakovsky conjecture implies that there are infinitely many of these;
(2) the Generalized Bunyakovsky conjecture also implies that there are infinitely many `j` such that
`14*j + 3`, `28*j^2 + 18*j + 3`, `7*j + 2` and `196*j^2 + 154*j + 31` are all prime, which implies
that both `k = 14*j + 4` and `k + 1` are terms of the sequence.
We state, assuming the conjecture: infinitely many primes `p` with `4*p^2 + 6*p + 3` prime;
infinitely many such `j`; and infinitely many `k` with both `k` and `k + 1` in the sequence.

Conventions: the Generalized Bunyakovsky conjecture (for several polynomials; this is Schinzel's
Hypothesis H) is: for finitely many irreducible polynomials `f i` over `ℤ` with positive leading
coefficients, such that no prime divides `∏ f i (m)` for every integer `m`, there are infinitely many
natural `m` at which all `f i (m)` are (positive) primes. Triprime: `Ω(n) = 3`, i.e.
`n.primeFactorsList.length = 3`.
-/

namespace OMA.S_oeis_a386915

/-- The Generalized Bunyakovsky conjecture (Schinzel's Hypothesis H). -/
def GenBunyakovsky : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- The terms of A386915: `k` such that `k^3 - 1` is a triprime. -/
def InSeq (k : ℕ) : Prop := (k ^ 3 - 1).primeFactorsList.length = 3

theorem main : GenBunyakovsky →
    Set.Infinite {p : ℕ | p.Prime ∧ (4 * p ^ 2 + 6 * p + 3).Prime} ∧
    Set.Infinite {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
      (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} ∧
    Set.Infinite {k : ℕ | InSeq k ∧ InSeq (k + 1)} := by
  sorry

end OMA.S_oeis_a386915
