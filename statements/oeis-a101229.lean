import Mathlib

/-!
# A101229: Perfect inverse 3x+1 conjecture (See comments for rules).

Source: https://oeis.org/A101229
Credit: @Aryan-Poonacha

Rules of the entry (Alexandre Wajnberg, 2005): rule 1: multiply n by 2 to give n' = 2n. rule 2: when n' = 3x+1, do
n'' = (n'-1)/3 (n'' integer). Additional rule: rule 2 is applied once for any number n' (otherwise, the sequence
beginning with 1 would be the cycle 1 2 4 1 2 4 ...); then apply rule 1.
Claim of the entry: the perfect inverse 3x+1 conjecture falls rapidly into the sequence 3 6 12 24 48 96 ... which
will never give a number to which apply the 2nd rule.

Reading. The sequence starts with a(1) = 1 (offset 1, as in the entry). A term n' made by rule 1 is followed by
(n'-1)/3 when n' is of the form 3x+1 and rule 2 has not yet been applied to the number n'; every other term n is
followed by 2n (after rule 2, and at the start, rule 1 applies). The state of the process is the current term, whether
it was made by rule 1, and the set of numbers rule 2 has been applied to. This gives the data of the entry:
1, 2, 4, 1, 2, 4, 8, 16, 5, 10, 3, 6, 12, ...
The claim is stated as: from some index N on, the terms are 3, 6, 12, 24, ..., that is a(N+k) = 3*2^k, and no
number 3*2^k has the form 3x+1, so rule 2 never applies again.
-/

namespace OMA.S_oeis_a101229

/-- One step of the process on (current term, made by rule 1, numbers rule 2 was applied to). -/
def step (s : ℕ × Bool × Finset ℕ) : ℕ × Bool × Finset ℕ :=
  if s.2.1 = true ∧ s.1 % 3 = 1 ∧ s.1 ∉ s.2.2 then ((s.1 - 1) / 3, false, insert s.1 s.2.2)
  else (2 * s.1, true, s.2.2)

/-- The start: the term 1, not made by rule 1, rule 2 not yet applied to any number. -/
def start : ℕ × Bool × Finset ℕ := (1, false, ∅)

/-- a(n) for n >= 1: a(1) = 1, and each later term comes from one step of the rules. -/
def a (n : ℕ) : ℕ := (step^[n - 1] start).1

theorem main :
    ∃ N : ℕ, (∀ k : ℕ, a (N + k) = 3 * 2 ^ k) ∧ ∀ k x : ℕ, 3 * 2 ^ k ≠ 3 * x + 1 := by
  sorry

end OMA.S_oeis_a101229
