import Mathlib

namespace OMA.S_arxiv_2209_07847

/-- A squarefree monomial is encoded by the binary mask of its support. -/
def supportUnion (p : List ℕ) : ℕ := p.foldl (· ||| ·) 0

def subsetsOfSize : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: t => ((subsetsOfSize k t).map (a :: ·)) ++ subsetsOfSize (k+1) t

/-- Generators of the k-th squarefree power. A product is squarefree precisely when
the supports of its factors are pairwise disjoint. -/
def squarePower (G : List ℕ) (k : ℕ) : List ℕ :=
  (((subsetsOfSize k G).filter fun p =>
    decide (p.Pairwise fun a b => a &&& b = 0)).map supportUnion).eraseDups

def minDegree (n : ℕ) (G : List ℕ) : ℕ :=
  ((G.map fun a => ((List.range n).filter fun i => a.testBit i).length).min?).getD 0

/-- Taylor basis in homological degree i and squarefree multidegree u. -/
def basisAt (G : List ℕ) (i u : ℕ) : List (List ℕ) :=
  (subsetsOfSize i G).filter fun b => supportUnion b == u

/-- Entry of the residue-field Taylor differential within one multidegree. -/
def entry (K : Type*) [Field K] (a b : List ℕ) : K :=
  ((List.range b.length).map fun j =>
    if b.eraseIdx j = a then (-1 : K)^j else 0).sum

/-- Nonzero multigraded Taylor homology, detected by a cycle and a linear
functional annihilating boundaries which pairs nontrivially with that cycle. -/
def hasTor (K : Type*) [Field K] (G : List ℕ) (i : ℕ) : Prop :=
  ∃ u : ℕ, ∃ z y : List ℕ → K,
    (∀ a ∈ basisAt G (i-1) u,
      ((basisAt G i u).map fun b => entry K a b * z b).sum = 0) ∧
    (∀ c ∈ basisAt G (i+1) u,
      ((basisAt G i u).map fun b => y b * entry K b c).sum = 0) ∧
    ((basisAt G i u).map fun b => y b * z b).sum ≠ 0

noncomputable def projDim (K : Type*) [Field K] (G : List ℕ) : ℕ := by
  classical
  exact ((Finset.range (G.length+1)).filter (hasTor K G)).sup id

/-- Auslander–Buchsbaum gives depth as n minus the last degree of nonzero Tor. -/
noncomputable def normalized (K : Type*) [Field K] (n : ℕ) (G : List ℕ) (k : ℕ) : ℤ :=
  let J := squarePower G k
  (n : ℤ) - (projDim K J : ℤ) - ((minDegree n J : ℤ) - 1)

theorem main : ∀ (K : Type*) [Field K] (n : ℕ) (G : List ℕ),
    (∀ a ∈ G, 0 < a ∧ a < 2^n) →
    G.Pairwise (fun a b => a &&& b ≠ a ∧ a &&& b ≠ b) →
    ∀ k : ℕ, 1 ≤ k → squarePower G (k+1) ≠ [] →
      normalized K n G (k+1) ≤ normalized K n G k := by
  sorry

end OMA.S_arxiv_2209_07847
