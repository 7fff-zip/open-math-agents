import Mathlib

/-!
# A090780: a(n) = n*Product_{p prime, p|n} (p - 1)/2.

Source: https://oeis.org/A090780
Credit: @xor2k

Comment of A090780 (unsigned; entry by Benoit Cloitre, Feb 12 2004):
  a(2n+1) is the conjectured value of the length of period of sequence of Genocchi number of
  first kind read modulo (2n + 1) (cf. A001469).

REVIEW FLAG: this conjecture is FALSE (see the disproof). For 2n+1 = 21 the Genocchi numbers
of the first kind modulo 21 have period 21 (3 is a period modulo 3, 21 is a period modulo 7),
while a(21) = 21 * (3-1)/2 * (7-1)/2 = 63. Numerically (Python, as for the sibling A092305,
whose DATA is this formula on odd arguments) the true eventual period differs from a(2n+1)
for the moduli 21, 39, 55, 57, 63, 65, 85, 91, 93 (whenever the prime-power periods of 2n+1
are not pairwise coprime) and agrees for every other odd modulus up to 101 (sibling run).
The proof file proves unconditionally that the period modulo 21 divides 21, so it is not 63.

Conventions:
* a is A090780 (offset 1) defined by its name: n times the product over the prime divisors p
  of n of (p - 1)/2, the factors taken in ℚ (so a(2) = 1, a(6) = 3 as in DATA). a 0 is not a
  term of the entry and is not used (2n+1 ≥ 1).
* Genocchi numbers of the first kind are A001469 (offset 1), signed, defined by the entry's
  formula A001469(k) = 2*(1-4^k)*B_(2k) with Mathlib's Bernoulli numbers (only even indices are
  used, so the sign convention for B_1 is irrelevant); the values are integers (-1, 1, -3, 17,
  -155, ...), here taken in ℚ. Congruence modulo m of these rational values is
  `AddCommGroup.ModEq` with modulus (m : ℚ), i.e. the difference is an integer multiple of m.
  The index k = 0 (value 0, not a term of A001469) never matters since periods are eventual.
* Length of period: t is a period modulo m if the residues are eventually periodic with period
  t (there is k₀ with G(k+t) ≡ G(k) for all k ≥ k₀); the residues are not always purely
  periodic (modulo 9 the preperiod is 1, period 9 = a(9)), so the eventual reading is used.
  The length is the least positive period (sInf; the set is nonempty for every m by the known
  periodicity of Genocchi numbers modulo m, otherwise sInf would give 0; the disproof does not
  use this). This is the same definition as in the merged sibling statement oeis-a092305.
* Readings checked numerically: only the signed, even-index (A001469) reading gives period 3
  modulo 3 and 21 modulo 7 (= a(3), a(7)); unsigned values and the all-index Genocchi numbers
  give 6 and 42. Modulo 21 the period is 21 (signed) or 42 (other readings), never 63, so the
  claim fails under every reading.
* The claim is stated for all n ≥ 0 (moduli 1, 3, 5, ...), equality in ℚ.

Numerical check (Python): a(1..63) from the definition above, compared with DATA: identical for
all 63 terms; first terms 1, 1, 3, 2, 10, 3, 21, 4, 9, 10, 55, 6, 78, 21, 30, 8, 136, 9, 171, 20.
True eventual periods of A001469 modulo 2n+1 (n = 0..39, rerun here) computed with a Seidel triangle checked
against the Bernoulli formula; they differ from a(2n+1) at 2n+1 = 21, 39, 55, 57, 63, 65.
-/

namespace OMA.S_oeis_a090780

/-- A090780: a(n) = n * Product_{p prime, p | n} (p - 1)/2 (in ℚ). -/
noncomputable def a (n : ℕ) : ℚ := (n : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) / 2

/-- Genocchi numbers of the first kind A001469(k) = 2*(1-4^k)*B_(2k) (integers, in ℚ). -/
noncomputable def genocchi (k : ℕ) : ℚ := 2 * (1 - 4 ^ k) * bernoulli (2 * k)

/-- t is an (eventual) period of the Genocchi numbers read modulo m. -/
def IsPeriod (m t : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, genocchi (k + t) ≡ genocchi k [PMOD (m : ℚ)]

/-- The length of the period of the Genocchi numbers of the first kind read modulo m. -/
noncomputable def periodLength (m : ℕ) : ℕ := sInf {t : ℕ | 0 < t ∧ IsPeriod m t}

/-- The comment of A090780: a(2n+1) is the length of the period modulo 2n+1. -/
theorem main : ∀ n : ℕ, (periodLength (2 * n + 1) : ℚ) = a (2 * n + 1) := by
  sorry

end OMA.S_oeis_a090780
