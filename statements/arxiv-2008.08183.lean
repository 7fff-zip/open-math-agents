import Mathlib

/-!
# The toughness of Kneser graphs

Source: https://arxiv.org/abs/2008.08183 (D. Park, A. Ostuni, N. Hayes, A. Banerjee, T. Wakhare,
W. Wong, S. Cioabă, The toughness of Kneser graphs, 2020)
Credit: Sudharsan Rajendiran

The paper determines the toughness of the Kneser graph `K(n, k)` for `k ∈ {3, 4}` and
`n ≥ 2k + 1`, and for `k ≥ 5` and `n` sufficiently large. Conjecture 4 of the paper: for
`k ≥ 5` and `n ≥ 2k + 1`, the toughness of `K(n, k)` is `n / k - 1`, and every vertex set `S`
attaining the toughness is the complement of a maximum independent set. We state both parts.

Conventions:
- The vertices of `K(n, k)` are the `k`-element subsets of `Fin n`; two are adjacent iff they
  are distinct and disjoint.
- For a vertex set `S`, `c(S)` is the number of connected components of the subgraph induced on
  the complement of `S`. A vertex cut is a set `S` with `c(S) ≥ 2`. The toughness is
  `t = min |S| / c(S)` over vertex cuts `S` (taken as `sInf` in `ℝ`; for `n ≥ 2k + 1` the set
  of values is finite and nonempty).
- A maximum independent set is an independent set of largest possible cardinality.
-/

namespace OMA.S_arxiv_2008_08183

/-- The vertices of the Kneser graph `K(n, k)`: the `k`-subsets of `Fin n`. -/
abbrev V (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The Kneser graph `K(n, k)`: distinct `k`-subsets are adjacent iff they are disjoint. -/
def kneser (n k : ℕ) : SimpleGraph (V n k) :=
  SimpleGraph.fromRel fun A B => Disjoint A.1 B.1

/-- The number of connected components of `K(n, k)` after deleting the vertex set `S`. -/
noncomputable def comps (n k : ℕ) (S : Set (V n k)) : ℕ :=
  Nat.card ((kneser n k).induce Sᶜ).ConnectedComponent

/-- The toughness of `K(n, k)`: the least value of `|S| / c(S)` over vertex cuts `S`. -/
noncomputable def toughness (n k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ S : Set (V n k), 2 ≤ comps n k S ∧ r = (S.ncard : ℝ) / (comps n k S : ℝ)}

/-- `I` is a maximum independent set of `K(n, k)`. -/
def IsMaxIndep (n k : ℕ) (I : Set (V n k)) : Prop :=
  (kneser n k).IsIndepSet I ∧
    ∀ J : Set (V n k), (kneser n k).IsIndepSet J → J.ncard ≤ I.ncard

/-- Conjecture 4: for `k ≥ 5` and `n ≥ 2k + 1`, `t(K(n, k)) = n / k - 1`, and every vertex cut
attaining the toughness is the complement of a maximum independent set. -/
theorem main : ∀ n k : ℕ, 5 ≤ k → 2 * k + 1 ≤ n →
    toughness n k = (n : ℝ) / k - 1 ∧
      ∀ S : Set (V n k), 2 ≤ comps n k S →
        (S.ncard : ℝ) / (comps n k S : ℝ) = toughness n k → IsMaxIndep n k Sᶜ := by
  sorry

end OMA.S_arxiv_2008_08183
