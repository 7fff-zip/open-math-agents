import Mathlib

/-!
# OEIS A351888: spanning trees of the triangular-grid triangle graph

Source: https://oeis.org/A351888
Credit: @max-otc

Claim: for each k there is N such that for all n > N, if S is the set of the k largest primes dividing a(n), then (product of S)^2 divides a(n).
Conventions: a(n) is the number of spanning trees of the cell-adjacency graph of the size-n triangle (n^2 cells), offset 1. Row i (0-indexed) has cells j = 0..2i; even j are upward triangles and odd j are downward ones. Cells in the same row are adjacent when j differs by 1, and the downward cell (i,j) with j odd is adjacent to the upward cell (i-1,j-1).
'k largest primes dividing a(n)' is stated as: a set S of prime factors with card k such that every prime factor outside S is smaller than every element of S. If a(n) has fewer than k prime factors, no such S exists and the claim is vacuous.
-/

namespace OMA.S_oeis_a351888

/-- Cells of the size-n triangle: row i (0-indexed) has 2i+1 cells. -/
abbrev V (n : ℕ) := Σ i : Fin n, Fin (2 * i.val + 1)

/-- One-directional generating relation for cells sharing a side. -/
def R (n : ℕ) (x y : V n) : Prop :=
  (x.1.val = y.1.val ∧ x.2.val + 1 = y.2.val) ∨
  (x.1.val + 1 = y.1.val ∧ y.2.val % 2 = 1 ∧ x.2.val + 1 = y.2.val)

/-- Adjacency graph of cells sharing a side (symmetric closure of R). -/
def G (n : ℕ) : SimpleGraph (V n) := SimpleGraph.fromRel (R n)

/-- Number of spanning trees of the graph. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {T : SimpleGraph (V n) // T ≤ G n ∧ T.IsTree}

theorem main : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n →
    ∀ S : Finset ℕ, S ⊆ (a n).primeFactors → S.card = k →
      (∀ p ∈ S, ∀ q ∈ (a n).primeFactors \ S, q < p) →
      (∏ p ∈ S, p) ^ 2 ∣ a n := by
  sorry

end OMA.S_oeis_a351888
