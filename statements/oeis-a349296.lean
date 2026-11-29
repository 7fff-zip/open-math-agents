import Mathlib

/-!
# OEIS A349296: ratio of ordered to unordered tetrahedra tends to 24

Source: https://oeis.org/A349296

Credit: @max-otc

Conjecture: a(n) / A097125(n) tends to 24 as n tends to infinity, where a(n) is A349296(n), the number of ordered 6-tuples of edge lengths in {1..n} with some entry equal to n that are the edge lengths of a nondegenerate tetrahedron, and A097125(n) is the number of noncongruent integer-sided tetrahedra with largest side n.
Conventions: an edge-length assignment is a function on Sym2 (Fin 4) that is 0 on diagonal pairs.
A tetrahedron exists iff the Cayley-Menger determinant is positive.
The count does not depend on how positions are matched to edges.
A097125(n) is the number of orbits of such assignments under vertex permutations (S4). Offset 1.
Not stated here: the numerical remark that the ratio is 23.9936919 at n = 254.
-/

namespace OMA.S_oeis_a349296

/-- Cayley-Menger matrix of an edge-length assignment, indexed by Option (Fin 4). -/
def cm (f : Sym2 (Fin 4) → ℕ) : Matrix (Option (Fin 4)) (Option (Fin 4)) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => ((f s(i, j) : ℕ) : ℤ) ^ 2

/-- A nondegenerate tetrahedron with these edge lengths exists (positive Cayley-Menger determinant). -/
def IsTetra (f : Sym2 (Fin 4) → ℕ) : Prop := 0 < (cm f).det

/-- Edge assignments with lengths in 1..n, max equal to n, forming a tetrahedron; zero on diagonal. -/
def Tn (n : ℕ) : Set (Sym2 (Fin 4) → ℕ) :=
  {f | (∀ e : Sym2 (Fin 4), e.IsDiag → f e = 0) ∧
       (∀ e : Sym2 (Fin 4), ¬ e.IsDiag → 1 ≤ f e ∧ f e ≤ n) ∧
       (∃ e : Sym2 (Fin 4), ¬ e.IsDiag ∧ f e = n) ∧ IsTetra f}

/-- A349296: number of ordered edge-length tuples. -/
noncomputable def a (n : ℕ) : ℕ := (Tn n).ncard

/-- A097125: number of orbits under vertex permutations (congruence classes). -/
noncomputable def b (n : ℕ) : ℕ :=
  ((fun f : Sym2 (Fin 4) → ℕ =>
      {g : Sym2 (Fin 4) → ℕ | ∃ σ : Equiv.Perm (Fin 4), ∀ e, g (e.map σ) = f e}) '' Tn n).ncard

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 24) := by
  sorry

end OMA.S_oeis_a349296
