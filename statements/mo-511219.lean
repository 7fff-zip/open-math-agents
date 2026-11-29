import Mathlib

/-!
# MathOverflow 511219: is the distance sequence of an associahedron log-concave?

Source: https://mathoverflow.net/questions/511219
Credit: Sudharsan Rajendiran

For a connected graph `G` and vertex `v`, the distance sequence is
`s_k(v) = |{u : d(u, v) = k}|`. `G` is called log-concave if this sequence is log-concave for
every vertex. The question asks whether the associahedron graph (the flip graph of
triangulations of a convex `n`-gon) is always log-concave; it holds computationally up to
`n = 14`. We state the positive answer.

Conventions: the convex `n`-gon has vertices `Fin n` in cyclic order. A diagonal is a pair
`(a, b)` with `a + 2 ≤ b` and `(a, b) ≠ (0, n-1)`; diagonals `(a, b)` and `(c, d)` cross iff
`a < c < b < d` or `c < a < d < b`. A triangulation is a set of pairwise non-crossing diagonals
that is maximal (every other diagonal crosses one of its members). Two distinct triangulations
are adjacent (a flip) iff one has exactly one diagonal not in the other (`SimpleGraph.fromRel`
symmetrizes this; all triangulations have `n - 3` diagonals). Log-concavity of `s` means
`s_{k-1} s_{k+1} ≤ s_k^2` for all `k ≥ 1`. We take `n ≥ 3`.
-/

namespace OMA.S_mo_511219

/-- `d = (a, b)` is a diagonal of the convex `n`-gon with vertices `Fin n`. -/
def IsDiag (n : ℕ) (d : Fin n × Fin n) : Prop :=
  d.1.val + 2 ≤ d.2.val ∧ ¬ (d.1.val = 0 ∧ d.2.val + 1 = n)

/-- The diagonals `d` and `e` cross in their interiors. -/
def Crosses {n : ℕ} (d e : Fin n × Fin n) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

/-- `T` is a triangulation: a maximal set of pairwise non-crossing diagonals. -/
def IsTriangulation (n : ℕ) (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ d ∈ T, IsDiag n d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬ Crosses d e) ∧
    ∀ d, IsDiag n d → d ∉ T → ∃ e ∈ T, Crosses d e

/-- The triangulations of the convex `n`-gon. -/
def Tri (n : ℕ) := {T : Finset (Fin n × Fin n) // IsTriangulation n T}

/-- The associahedron graph: triangulations related by a single flip. -/
def assoc (n : ℕ) : SimpleGraph (Tri n) :=
  SimpleGraph.fromRel fun T U => (T.1 \ U.1).card = 1

/-- The distance sequence `s_k(T)` of the associahedron graph at `T`. -/
noncomputable def s (n : ℕ) (T : Tri n) (k : ℕ) : ℕ :=
  Set.ncard {U : Tri n | (assoc n).Reachable T U ∧ (assoc n).dist T U = k}

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ T : Tri n, ∀ k : ℕ, 1 ≤ k →
      s n T (k - 1) * s n T (k + 1) ≤ s n T k ^ 2 := by
  sorry

end OMA.S_mo_511219
