import Mathlib

/-!
A bipartite graph is its set of retained edges. Inclusion-exclusion over
size-k matchings counts every graph containing a matching of at least k edges.
For a perfect matching the bound also excludes every graph missing a given row.
Source: https://mathoverflow.net/q/354796
-/

namespace OMA.S_mo_354796

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def matchings (n k : ℕ) : Finset (Edges n) :=
  Finset.univ.filter fun m => m.card = k ∧ (m.image Prod.fst).card = k ∧
    (m.image Prod.snd).card = k

def graphs (n k : ℕ) : Finset (Edges n) :=
  (matchings n k).biUnion fun m => Finset.Icc m Finset.univ

theorem main : (∀ n k : ℕ, k ≤ n → ((graphs n k).card : ℤ) =
    ∑ t : {s // s ∈ (matchings n k).powerset.filter Finset.Nonempty},
      (-1 : ℤ) ^ (t.val.card+1) * 2 ^ (n*n - (t.val.biUnion id).card)) ∧
    ∀ m : ℕ, let n := m+1
             (graphs n n).card ≤ 2^(n*n) - 2^(m*n) := by sorry

end OMA.S_mo_354796
