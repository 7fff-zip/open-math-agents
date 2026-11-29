import Mathlib

namespace OMA.S_arxiv_2601_00727

noncomputable def apex (α : ℝ) (k : ℕ) (a b : ℂ) : ℂ :=
  let h := Real.tan ((Real.pi - α) / 2) / 2
  let signedHeight := if Even k then -h else h
  a + (b - a) * ((1 : ℂ) / 2 + (signedHeight : ℂ) * Complex.I)

noncomputable def vertices (α : ℝ) : ℕ → List ℂ
  | 0 => [0, 1]
  | n + 1 =>
      let P := vertices α n
      ((P.zip (P.drop 1)).zipIdx).flatMap
        (fun (edge, k) => [edge.1, apex α k edge.1 edge.2]) ++ [1]

def AvoidsIntersections (P : List ℂ) : Prop :=
  let edges := P.zip (P.drop 1)
  ∀ i j : Fin edges.length, i < j →
    let e := edges.get i
    let f := edges.get j
    segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 =
      if i.val + 1 = j.val then {e.2} else ∅

/-- Theorem 1 for every finite paperfolding polygon in the stated angle range. -/
theorem main :
    ∀ (α : ℝ) (n : ℕ),
      (98195 : ℝ) / 1000 * Real.pi / 180 ≤ α → α ≤ 108 * Real.pi / 180 →
      AvoidsIntersections (vertices α n) := by
  sorry

end OMA.S_arxiv_2601_00727
