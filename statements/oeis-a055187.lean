import Mathlib

/-!
# A055187: Cumulative counting sequence: method A (adjective-before-noun)-pairs with first term 1.

Source: https://oeis.org/A055187
Credit: @JeremyDevs

Formalizes the conjectures recorded in the COMMENTS of OEIS A055187 (Benoit Cloitre,
Jan 30 2003): Conjectures: limit as n goes to infinity of max {a(k) : 1<=k<=n}/sqrt(n) = 2;
-3 < a(n) - 2*sqrt(n) < 3 for all n; there are infinitely many n such that a(n)=a(n+1).

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4, 8, ...). Following
  the comments, the example and the Mathematica program of the entry, one starts with the list
  [1]; at each step one appends, for every integer k occurring in the list so far, in increasing
  order of k, the pair (number of occurrences of k in the list so far, k). This is `step` below:
  the integers occurring in the list are listed as the elements of 0, 1, ..., max of the list
  that occur in it (the Mathematica program uses `Union[s]`), and the counts are taken in the
  list before the step.
* Each step only appends to the list and adds at least two terms, so after n steps the list has
  more than n terms, and its first n terms are the terms a(1), ..., a(n) of the sequence. So
  a(n) is the entry of index n - 1 (0-based) of the list obtained after n steps.
* The first conjecture is read as: (max of a(k) over 1 ≤ k ≤ n) / √n tends to 2 as n tends to
  infinity. The second one is read as the real inequalities -3 < a(n) - 2 √n < 3 for every
  n ≥ 1 (the offset). The third one is read as: the set of n ≥ 1 with a(n) = a(n+1) is
  infinite. The theorem states the conjunction of the three conjectures.
-/

namespace OMA.S_oeis_a055187

/-- One step of the cumulative counting: append the pairs (count of k, k) for the integers k
occurring in the list, in increasing order. -/
def step (s : List ℕ) : List ℕ :=
  s ++ ((List.range (s.foldr max 0 + 1)).filter (fun k => k ∈ s)).flatMap
    (fun k => [s.count k, k])

/-- A055187 (offset 1): the term of index n - 1 of the list after n steps. -/
def a (n : ℕ) : ℕ :=
  (step^[n] [1]).getD (n - 1) 0

/-- The three conjectures of Benoit Cloitre. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).sup a : ℕ) : ℝ) / Real.sqrt n)
      Filter.atTop (nhds 2) ∧
    (∀ n : ℕ, 1 ≤ n → -3 < (a n : ℝ) - 2 * Real.sqrt n ∧ (a n : ℝ) - 2 * Real.sqrt n < 3) ∧
    {n : ℕ | 1 ≤ n ∧ a n = a (n + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a055187
