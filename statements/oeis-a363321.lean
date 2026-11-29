import Mathlib

/-!
# A363321: Farey fractions that coincide with equally spaced fractions

Source: https://oeis.org/A363321

Name (from the entry): Number of fractions of the Farey sequence of order n, F_n, that
coincide with those of the sequence of the #{F_n} equally distributed fractions between
0 and 1.

Conjecture (from the formula section of the entry, Andres Cicuttin, May 27 2023):
Conjecture: lim_{n->infinity} a(n)/A005728(n) = 0.

Example from the entry: F_5 = {0, 1/5, 1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5, 1} has
11 terms, the equally spaced sequence is S_5 = {x/10 : 0 <= x <= 10}, and the two agree in
the 5 positions of 0, 2/5, 1/2, 3/5, 1, so a(5) = 5.

Formalization notes.
* `fareySet n` is the set of rationals p/q with 1 <= q <= n and 0 <= p <= q, i.e. the
  fractions of F_n, and `farey n` lists them in increasing order (the Farey sequence of
  order n). A005728(n), the number of fractions in the Farey series of order n, is the
  length of this list.
* With L = #F_n, the equally distributed sequence is x/(L-1) for x = 0, ..., L-1 (as in the
  Mathematica program of the entry: Range[0, len - 1]/(len - 1)). `a n` counts the
  positions i (0-based, 0 <= i < L) at which the i-th Farey fraction equals i/(L-1).
  This reproduces the data of the entry (offset 1: 2, 3, 3, 5, 5, 7, ...).
* The limit is taken over n -> infinity in the reals; the value at n = 0 (where F_0 is
  empty) is irrelevant to the limit.
-/

namespace OMA.S_oeis_a363321

/-- The fractions of the Farey sequence of order n: p/q with 1 <= q <= n, 0 <= p <= q. -/
def fareySet (n : ℕ) : Finset ℚ :=
  (Finset.Icc 1 n).biUnion fun q : ℕ => (Finset.range (q + 1)).image fun p : ℕ => (p : ℚ) / q

/-- The Farey sequence of order n, in increasing order. -/
def farey (n : ℕ) : List ℚ :=
  (fareySet n).sort (· ≤ ·)

/-- A005728(n): number of fractions in the Farey series of order n. -/
def A005728 (n : ℕ) : ℕ :=
  (farey n).length

/-- A363321(n): number of positions i with F_n(i) = i/(#F_n - 1). -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (farey n).length).filter fun i : ℕ =>
    (farey n)[i]? = some ((i : ℚ) / (((farey n).length : ℚ) - 1))).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (A005728 n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a363321
