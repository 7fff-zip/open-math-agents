import Mathlib

/-!
# Algebraic connectivity of a tree: multiplicity of the second Laplacian eigenvalue

Source: https://mathoverflow.net/questions/289732

Credit: @max-otc

Claim: if a tree T on n vertices has the second smallest Laplacian eigenvalue μ₂ with multiplicity greater than n/4, then T is the star K_{1,n-1}.
Conventions: n ≥ 2 (so that μ₂ exists). Eigenvalues are the real roots of the characteristic polynomial of the Laplacian matrix, counted with multiplicity.
Since a tree is connected, 0 is a simple eigenvalue, so μ₂ is the smallest positive eigenvalue; this is how `mu2` is defined.
The multiplicity condition is stated as n < 4 * multiplicity, which is equivalent to multiplicity > n/4.
The star is stated as: there is a center c, and the edges are exactly the pairs of distinct vertices with one of them equal to c.
-/

namespace OMA.S_mo_289732

/-- The second smallest Laplacian eigenvalue of a graph, taken as the smallest positive root of the
characteristic polynomial (valid for connected graphs, where 0 is a simple eigenvalue). -/
noncomputable def mu2 {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] : ℝ :=
  sInf {x : ℝ | x ∈ (T.lapMatrix ℝ).charpoly.roots ∧ 0 < x}

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    n < 4 * (T.lapMatrix ℝ).charpoly.roots.count (mu2 T) →
    ∃ c : Fin n, ∀ u v : Fin n, T.Adj u v ↔ ((u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) := by
  sorry

end OMA.S_mo_289732
