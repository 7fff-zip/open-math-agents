import Mathlib

/-!
# A385124: Numbers k such that there are exactly 7 primes between 30*k and 30*k+30.

Source: https://oeis.org/A385124
Credit: @luciusacarr

The entry (offset 1, data 1, 2, 49, 62, 79, 89, 188, 6627, ...) records: It appears that this
sequence has infinitely many terms. This follows from Dickson's conjecture.

Reading of the source:
* The terms are the `k` such that exactly 7 primes lie strictly between `30 * k` and
  `30 * k + 30`. The endpoints are never prime (they are multiples of 30), so this is the same as
  the count of primes in the closed interval used by the PARI program of the entry.
* Dickson's conjecture is taken in its usual form: if finitely many linear forms `c i + d i * n`
  with `d i ≥ 1` are admissible (for every prime `p` some `n` makes every value prime to `p`),
  then there are infinitely many `n` for which all values are simultaneously prime. It is stated
  here for forms with natural number constant terms `c i`; this is a special case of the integer
  version, so assuming it is weaker and the implication below is (formally) at least as strong
  as the one with the general version.
* The claim formalized is the stated implication: Dickson's conjecture implies that the sequence
  has infinitely many terms.
-/

namespace OMA.S_oeis_a385124

/-- Dickson's conjecture: an admissible finite family of linear forms `c i + d i * n` with
positive coefficients `d i` takes simultaneously prime values for infinitely many `n`. -/
def DicksonConjecture : Prop :=
  ∀ (m : ℕ) (c d : Fin m → ℕ), (∀ i, 0 < d i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ c i + d i * n) →
    {n : ℕ | ∀ i, (c i + d i * n).Prime}.Infinite

/-- A385124: numbers `k` such that there are exactly 7 primes between `30 * k` and
`30 * k + 30`. -/
def A385124 : Set ℕ :=
  {k | ((Finset.Ioo (30 * k) (30 * k + 30)).filter Nat.Prime).card = 7}

/-- Dickson's conjecture implies that A385124 is infinite. -/
theorem main : DicksonConjecture → A385124.Infinite := by
  sorry

end OMA.S_oeis_a385124
