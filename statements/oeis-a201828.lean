import Mathlib

/-!
# OEIS A201828: an analog of A195871 for primes p with p - 2 not prime

Source: https://oeis.org/A201828
Credit: Sudharsan Rajendiran

Let `A` be the set of primes `p` for which `p - 2` is not prime (2, 3, 11, 17, 23, 29, 37, ...).
A201828(n) (offset 2) is the smallest `A(m)` such that the open interval `(A(m) n, A(m+1) n)`
contains exactly one element of `A`, where `A(m+1)` is the next element of `A` after `A(m)`.
Vladimir Shevelev and Peter J. C. Moses conjectured (Jan 2013) that for `n ≥ 13`, every `a(n)` is
the lesser of a pair of cousin primes `p, p + 4`. We state: for all `n ≥ 13`, `a n` and `a n + 4`
are both prime.

Conventions: `inA p` means `p` is prime and `p - 2` (natural subtraction) is not prime;
`nextA p` is the least element of `A` greater than `p`; `a n` is the least `p ∈ A` whose interval
`(p n, (nextA p) n)` contains exactly one element of `A` (as `sInf`, so `0` if none exists, and
`0 + 4` is not prime).
-/

namespace OMA.S_oeis_a201828

/-- Membership in `A`: `p` is prime and `p - 2` is not prime. -/
abbrev inA (p : ℕ) : Prop := p.Prime ∧ ¬ (p - 2).Prime

/-- The next element of `A` after `p`. -/
noncomputable def nextA (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ inA q}

/-- A201828(n): the smallest `p ∈ A` such that the open interval `(p n, (nextA p) n)` contains
exactly one element of `A`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | inA p ∧ ((Finset.Ioo (p * n) (nextA p * n)).filter inA).card = 1}

theorem main : ∀ n : ℕ, 13 ≤ n → (a n).Prime ∧ (a n + 4).Prime := by
  sorry

end OMA.S_oeis_a201828
