import Mathlib

/-!
# A055186: Cumulative counting sequence: method A (adjective-before-noun)-pairs with first term 0.

Source: https://oeis.org/A055186
Credit: @JeremyDevs

Formalizes the conjectures recorded in the FORMULA section of OEIS A055186 (Benoit Cloitre,
Jan 28 2003): Conjectures: a(n) < 2*sqrt(n); limit as n goes to infinity
Max( a(k) : 1<=k<=n)/sqrt(n) exist = 2.

Conventions:
* The sequence has offset 1 (data 0, 1, 0, 2, 0, 1, 1, 3, 0, 3, 1, 1, 2, 4, 0, 5, ...). Following
  the comments and the Mathematica program of the entry, one starts with the list [0]; at each
  step one appends, for every integer k = 0, 1, ..., max of the list so far, in increasing order,
  the pair (number of occurrences of k in the list so far, k). This is `step` below (the counts
  are taken in the list before the step, as in the Mathematica program, and a count may be 0).
* Each step only appends to the list and adds at least two terms, so after n steps the list has
  more than n terms, and its first n terms are the terms a(1), ..., a(n) of the sequence. So
  a(n) is the entry of index n - 1 (0-based) of the list obtained after n steps.
* The first conjecture is read as `a n < 2 * √n` for every n ≥ 1, as a real inequality. The
  second one is read as: (max of a(k) over 1 ≤ k ≤ n) / √n tends to 2 as n tends to infinity.
  The theorem states the conjunction of the two conjectures.
-/

namespace OMA.S_oeis_a055186

/-- One step of the cumulative counting: append the pairs (count of k, k) for
k = 0, 1, ..., max of the list. -/
def step (s : List ℕ) : List ℕ :=
  s ++ (List.range (s.foldr max 0 + 1)).flatMap (fun k => [s.count k, k])

/-- A055186 (offset 1): the term of index n - 1 of the list after n steps. -/
def a (n : ℕ) : ℕ :=
  (step^[n] [0]).getD (n - 1) 0

/-- The two conjectures of Benoit Cloitre: a(n) < 2 √n for all n ≥ 1, and
max(a(k) : 1 ≤ k ≤ n) / √n tends to 2. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) < 2 * Real.sqrt n) ∧
    Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).sup a : ℕ) : ℝ) / Real.sqrt n)
      Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a055186
