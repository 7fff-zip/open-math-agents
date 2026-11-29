import Mathlib

/-!
# OEIS A392363: smallest polyiamond containing all free n-iamonds

Source: https://oeis.org/A392363
Credit: @max-otc

Claim: lim a(n)/n^2 = 1/5, and for 1 ≤ n ≤ 14, a(n) ≤ ceil((n^2+2n)/5), with equality for n ≤ 8 and n = 10, and a(n) 1 to 3 less for n = 9, 11, 12, 13, 14.
Conventions: cells of the triangular lattice are points of ℤ×ℤ. The cell (r,c) is adjacent to (r,c±1), and to (r+1,c) if r+c is even, or to (r-1,c) if r+c is odd. Free equivalence is given by graph automorphisms of this adjacency graph, which is the full symmetry group of the lattice. a(n) is the least size of a connected finite cell set containing an image of every connected n-cell set. Offset 1.
Not stated here: the remark that a(n)/n^2 is monotonically decreasing for n from 10 to 14 (a descriptive observation, not a conjecture).
-/

namespace OMA.S_oeis_a392363

/-- Adjacency graph of triangular-lattice cells in ℤ×ℤ. -/
def G : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q =>
    (p.1 = q.1 ∧ q.2 = p.2 + 1) ∨ (p.2 = q.2 ∧ Even (p.1 + p.2) ∧ q.1 = p.1 + 1)

/-- A finite set of cells is a polyiamond: it is connected in the induced graph. -/
def IsPoly (S : Finset (ℤ × ℤ)) : Prop := (G.induce (S : Set (ℤ × ℤ))).Connected

/-- a(n): least size of a polyiamond containing a copy of every n-iamond. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (ℤ × ℤ), S.card = k ∧ IsPoly S ∧
    ∀ P : Finset (ℤ × ℤ), P.card = n → IsPoly P → ∃ f : G ≃g G, ∀ x ∈ P, f x ∈ S}

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds (1 / 5)) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 14 →
      a n ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      ((n ≤ 8 ∨ n = 10) → a n = (n ^ 2 + 2 * n + 4) / 5) ∧
      ((n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) →
        ((n ^ 2 + 2 * n + 4) / 5 ≤ a n + 3 ∧ a n + 1 ≤ (n ^ 2 + 2 * n + 4) / 5)) := by
  sorry

end OMA.S_oeis_a392363
