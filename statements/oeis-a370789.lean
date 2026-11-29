import Mathlib

/-!
# OEIS A370789: Ore numbers whose nontrivial divisors are not Ore numbers

Source: https://oeis.org/A370789
Credit: Sudharsan Rajendiran

An Ore number (harmonic divisor number, A001599) is a positive integer `n` such that
`n * tau(n) / sigma(n)` is an integer. A370789 lists the Ore numbers `n > 1` none of whose nontrivial
divisors (divisors `d` with `1 < d < n`) is an Ore number (terms 6, 28, 496, 6200, 8128, ...).
Ivan N. Ianakiev (Mar 2024) remarks that it seems this is a supersequence of A000396, i.e. every
perfect number belongs to the sequence. We state this conjecture. (A later remark by the same author
explains why it would follow if there are no odd perfect numbers; the conjecture itself is stated
here unconditionally, as in the entry. The separate open question whether 6200 is the only
non-perfect term is not stated.)

Conventions: `tau n = n.divisors.card`, `sigma n = ∑ d ∈ n.divisors, d`; `n` is Ore iff
`0 < n` and `sigma n ∣ n * tau n`. Perfect numbers are `Nat.Perfect`.
-/

namespace OMA.S_oeis_a370789

/-- `n` is an Ore (harmonic divisor) number: `sigma(n)` divides `n * tau(n)`. -/
def IsOre (n : ℕ) : Prop :=
  0 < n ∧ (∑ d ∈ n.divisors, d) ∣ n * n.divisors.card

/-- `n` belongs to A370789. -/
def InSeq (n : ℕ) : Prop :=
  1 < n ∧ IsOre n ∧ ∀ d ∈ n.divisors, 1 < d → d < n → ¬ IsOre d

theorem main : ∀ n : ℕ, n.Perfect → InSeq n := by
  sorry

end OMA.S_oeis_a370789
