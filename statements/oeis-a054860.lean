import Mathlib

/-!
# OEIS A054860: ways of writing 2n+1 as p + q + r with primes p ≤ q ≤ r

Source: https://oeis.org/A054860
Credit: @max-otc

The claim is that a(n) > 0 for every n > 2, i.e. every odd number at least 7 is a sum of three primes (not necessarily odd).
Conventions: offset 0, a(n) counts triples (p, q, r) of primes with p ≤ q ≤ r and p + q + r = 2n + 1.
This is stated for all n > 2, which also covers the 'sufficiently large' Vinogradov form.
Not stated here: the historical remarks (Vinogradov 1937, Helfgott) are not formalized.
-/

namespace OMA.S_oeis_a054860

/-- Number of triples of primes `p ≤ q ≤ r` with `p + q + r = 2n + 1`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2)).filter
    (fun t : ℕ × ℕ × ℕ =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 + t.2.1 + t.2.2 = 2 * n + 1)).card

theorem main : ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a054860
