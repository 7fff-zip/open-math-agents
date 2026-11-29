import Mathlib

/-!
# OEIS A247308

Layer counting sequence in the order-5 cubic honeycomb.

Conjecture (Eryk Kopczynski, Jul 04 2020):
`a(d+17) = 3*a(d+16) + 2*a(d+15) + 7*a(d+14) + a(d+13) - 5*a(d+12) + 3*a(d+11) - 2*a(d+10) - 18*a(d+9) + 18*a(d+8) + 2*a(d+7) - 3*a(d+6) + 5*a(d+5) - a(d+4) - 7*a(d+3) - 2*a(d+2) - 3*a(d+1) + a(d)`.
-/

namespace OMA.S_oeis_a247308

/-- Initial terms a(0..16) of A247308. -/
def seed : List ℤ :=
  [1, 7, 37, 163, 661, 2643, 10497, 41511, 164073, 648495, 2562749, 10127291,
    40020845, 158152811, 624980489, 2469769903, 9759926065]

/-- Next term from the reversed list of earlier terms (most recent first). -/
def nextTerm (acc : List ℤ) : ℤ :=
  if acc.length < 17 then seed.getD acc.length 0 else
    3 * acc.getD 0 0 + 2 * acc.getD 1 0 + 7 * acc.getD 2 0 + acc.getD 3 0
      - 5 * acc.getD 4 0 + 3 * acc.getD 5 0 - 2 * acc.getD 6 0 - 18 * acc.getD 7 0
      + 18 * acc.getD 8 0 + 2 * acc.getD 9 0 - 3 * acc.getD 10 0 + 5 * acc.getD 11 0
      - acc.getD 12 0 - 7 * acc.getD 13 0 - 2 * acc.getD 14 0 - 3 * acc.getD 15 0
      + acc.getD 16 0

/-- The reversed list of the first `n` terms. -/
def terms : ℕ → List ℤ
  | 0 => []
  | n + 1 => nextTerm (terms n) :: terms n

/-- A247308 with the seed terms and the conjectured recurrence. -/
def a (n : ℕ) : ℤ := nextTerm (terms n)

theorem main : ∀ d : ℕ, a (d + 17) = 3 * a (d + 16) + 2 * a (d + 15) + 7 * a (d + 14)
    + a (d + 13) - 5 * a (d + 12) + 3 * a (d + 11) - 2 * a (d + 10) - 18 * a (d + 9)
    + 18 * a (d + 8) + 2 * a (d + 7) - 3 * a (d + 6) + 5 * a (d + 5) - a (d + 4)
    - 7 * a (d + 3) - 2 * a (d + 2) - 3 * a (d + 1) + a d := by
  sorry

end OMA.S_oeis_a247308
