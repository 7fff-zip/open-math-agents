import Mathlib

/-!
# The Heraclitus transform of the Fibonacci numbers (OEIS A377092)

Source: https://oeis.org/A377092
Credit: @jarrettbranch

A377092: *a(0) = 0, and for any n > 0, a(n) is the least integer (in absolute value) not yet in the
sequence such that the absolute difference of a(n-1) and a(n) is a Fibonacci number; in case of a
tie, preference is given to the positive value.* It begins `0, 1, -1, 2, 3, -2, -3, -4, 4, 5, …`.
Whether every integer appears is open; the comments: *I conjecture that the answer is Yes.*

Conventions:
* Candidates are enumerated in the order of preference `0, 1, -1, 2, -2, …` by `decode c` for
  `c ∈ ℕ`; the next term is `decode` of the least admissible code (`sInf`).
* Fibonacci numbers are `Nat.fib i`, `i ≥ 0`.
* `pre n` is the list of the first `n` terms and `a n = next (pre n)`, so `a 0 = 0` as in OEIS.
* `main` states that every integer occurs.
-/

namespace OMA.S_oeis_a377092

/-- The candidates in order of preference: `0, 1, -1, 2, -2, …`. -/
def decode (c : ℕ) : ℤ := if c % 2 = 1 then ((c + 1) / 2 : ℕ) else -((c / 2 : ℕ) : ℤ)

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℤ) : ℤ :=
  if l = [] then 0 else
    decode (sInf {c | decode c ∉ l ∧ ∃ i, (Nat.fib i : ℤ) = |l.getLastD 0 - decode c|})

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℤ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence. -/
noncomputable def a (n : ℕ) : ℤ := next (pre n)

/-- The conjecture of A377092: every integer appears. -/
theorem main : ∀ k : ℤ, ∃ n : ℕ, a n = k := by
  sorry

end OMA.S_oeis_a377092
