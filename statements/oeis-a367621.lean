import Mathlib

/-!
# A367621: the base-3 comma-child path down-up-down-up-... is infinite

Source: https://oeis.org/A367621

Name (from the entry): The lexicographically earliest infinite sequence of positive numbers
in which each term is a comma-child of the previous term in base 3.

Conjecture (from the comment section of the entry by Michael S. Branicky and
N. J. A. Sloane, Dec 20 2023):
We conjecture that choosing down-up-down-up-... is an infinite path, visiting the base-3
terms 1 2^{1+4*j} then 2 0^{2+4*j} for j in 0..oo, where ^ denotes repeated concatenation.
This has been tested empirically up to j = 4300.

Formalization notes.
* Comma-child in base 3 (A367338, A367619): a positive number y is a comma-child of x when
  y - x = 3 * (last base-3 digit of x) + (first base-3 digit of y), i.e. the comma between
  x and y, read as the two-digit base-3 number formed by the last digit of x and the first
  digit of y, equals the difference y - x. The last base-3 digit of x is x % 3, and the
  leading base-3 digit of y is y / 3 ^ (Nat.log 3 y).
* The comma-child graph starting at 1 is a tree (the comment says so); an infinite path in
  it is a sequence f with f 0 = 1 in which every term is a comma-child of the previous one.
* The base-3 term 1 2^{1+4j} (a digit 1 followed by 1+4j digits 2) is
  Nat.ofDigits 3 (List.replicate (1 + 4 * j) 2 ++ [1]), since Nat.ofDigits lists digits
  least significant first; likewise 2 0^{2+4j} is
  Nat.ofDigits 3 (List.replicate (2 + 4 * j) 0 ++ [2]). (In decimal these are
  2 * 3^(1+4j) - 1 and 2 * 3^(2+4j).)
* The conjecture is stated as: there is an infinite comma-child path from 1 which, for every
  j >= 0, visits the term 1 2^{1+4j} and later the term 2 0^{2+4j}. The choice rule
  down-up-down-up-... at the branch points is what singles out this path; the statement
  asserts the existence of the infinite path through all the listed terms.
* Literature: Angelini, Branicky, Resta, Sloane and Wilson, The Comma Sequence: A Simple
  Sequence With Bizarre Properties, arXiv:2401.14346 (2024), Theorem 10.1, state that
  there is a unique infinite path from 1 in the base-3 child graph, obtained by choosing
  alternately the lower and the higher alternative at the branch points.
-/

namespace OMA.S_oeis_a367621

/-- `y` is a comma-child of `x` in base 3: `y` is positive and
`y - x = 3 * (last base-3 digit of x) + (leading base-3 digit of y)`. -/
def commaChild (x y : ℕ) : Prop :=
  0 < y ∧ y = x + 3 * (x % 3) + y / 3 ^ Nat.log 3 y

theorem main : ∃ f : ℕ → ℕ, f 0 = 1 ∧ (∀ n, commaChild (f n) (f (n + 1))) ∧
    ∀ j : ℕ, ∃ a b : ℕ, a < b ∧
      f a = Nat.ofDigits 3 (List.replicate (1 + 4 * j) 2 ++ [1]) ∧
      f b = Nat.ofDigits 3 (List.replicate (2 + 4 * j) 0 ++ [2]) := by
  sorry

end OMA.S_oeis_a367621
