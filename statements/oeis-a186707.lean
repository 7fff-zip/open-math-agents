import Mathlib

/-!
# OEIS A186707: Partial sums of the hcp crystal ball sequence

Source: https://oeis.org/A186707
Credit: Sudharsan Rajendiran

A186707 is the sequence of partial sums of A007202 (crystal ball sequence for hexagonal
close-packing), with closed form `a(n) = 7n(n^3 + 4n^2 + 6n + 4)/8 + (15 + (-1)^n)/16` (offset 0;
R. J. Mathar, T. D. Noe, C. R. Greathouse IV). Charles R Greathouse IV notes (Aug 21 2011) that the
sequence is a quasipolynomial, so under the Bunyakovsky conjecture there are infinitely many primes in
this sequence. We state this implication.

Conventions: `a` is given by the closed form, written as the exact integer division
`(14n(n^3 + 4n^2 + 6n + 4) + 15 + (-1)^n) / 16`. The Bunyakovsky conjecture is stated as: every
irreducible `f ∈ ℤ[X]` with positive leading coefficient such that no prime divides all values
`f(n)`, `n ∈ ℕ`, takes prime values at infinitely many `n ∈ ℕ`.
-/

namespace OMA.S_oeis_a186707

/-- A186707(n), by its closed form. -/
def a (n : ℕ) : ℤ :=
  (14 * (n : ℤ) * ((n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 + 6 * n + 4) + 15 + (-1) ^ n) / 16

/-- The Bunyakovsky conjecture. -/
def Bunyakovsky : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 0 < f.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
      Set.Infinite {n : ℕ | ∃ q : ℕ, q.Prime ∧ f.eval (n : ℤ) = q}

theorem main :
    Bunyakovsky → Set.Infinite {n : ℕ | ∃ q : ℕ, q.Prime ∧ a n = q} := by
  sorry

end OMA.S_oeis_a186707
