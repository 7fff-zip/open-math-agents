import Mathlib

/-!
# Digraphs with excess one do not exist

Source: https://arxiv.org/abs/2109.14488

Credit: @max-otc

Conjecture: for all d, k ≥ 2 there is no k-geodetic digraph with minimum out-degree d and order M(d,k)+1, where M(d,k) = 1+d+...+d^k.
Conventions: a digraph on Fin n is a ℕ-valued adjacency matrix A. The number of walks of length l from u to v is (A^l) u v. Geodetic means that for all u, v (not necessarily distinct) the number of walks of length at most k is at most 1. Min out-degree d is stated as every out-degree being ≥ d, which is equivalent here since a larger minimum would force order above M(d,k)+1.
-/

namespace OMA.S_arxiv_2109_14488

/-- The directed Moore bound M(d,k) = 1 + d + ... + d^k. -/
def moore (d k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), d ^ i

/-- A digraph given by adjacency matrix A is k-geodetic: for all u, v at most one walk
of length at most k from u to v. -/
def IsGeodetic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) : Prop :=
  ∀ u v, ∑ l ∈ Finset.range (k + 1), (A ^ l) u v ≤ 1

theorem main : ∀ d k : ℕ, 2 ≤ d → 2 ≤ k →
    ¬ ∃ A : Matrix (Fin (moore d k + 1)) (Fin (moore d k + 1)) ℕ,
      (∀ u, d ≤ ∑ v, A u v) ∧ IsGeodetic A k := by
  sorry

end OMA.S_arxiv_2109_14488
