import Mathlib

/-!
# Every finite {0, 1, -1} pattern occurs as a run of consecutive Moebius values

Source: https://mathoverflow.net/questions/353742
Credit: @xor2k

The question (cheng, MathOverflow 353742, 28 February 2020), titled 'Funny questions about
Moebius Function'. The text below was taken from a locally stored catalogue copy of the
question (the page itself was not fetched); the posing sentence of sub-question (1), existence
part, is fully visible in that copy:
  (1) Given a finite $\{0, 1, -1\}$ sequence (e.g.$\{0,0,1,-1,0,-1,\cdots\,1\}$), can we find
  a consecutive natural number sequence such that values of Moebius function of this natural
  number sequence is the given $\{0, 1, -1\}$ sequence ? (existence)

What is stated: only the existence part of sub-question (1), which the post poses as a question
of its own; the uniqueness part, the non-consecutive variant and sub-questions (2), (3) are not
stated. The positive claim as asked: every finite {0, 1, -1} sequence is the sequence of
Moebius values of some run of consecutive natural numbers.

Reading choices:
* A finite sequence of length k is a function e : Fin k → ℤ with values in {-1, 0, 1}; k is any
  natural number.
* A consecutive natural number sequence of length k is n, n+1, ..., n+k-1 for some n : ℕ.
  Weakest reading: n = 0 is also allowed (Mathlib's convention μ 0 = 0); this only makes the
  existence claim weaker.
* μ is Mathlib's ArithmeticFunction.moebius, with values in ℤ.

Numeric check: no four consecutive n < 10^5 have all Moebius values nonzero (one of any four
consecutive integers is divisible by 4).

Disclosure: no answers of the page were available to us (only the question text in the
catalogue copy); we do not know whether an answer on the page settles it.
-/

namespace OMA.S_mo_353742

open ArithmeticFunction

/-- Every finite {0, 1, -1} sequence is a run of consecutive Moebius values. -/
theorem main : ∀ (k : ℕ) (e : Fin k → ℤ), (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) →
    ∃ n : ℕ, ∀ i : Fin k, moebius (n + (i : ℕ)) = e i := by
  sorry

end OMA.S_mo_353742
