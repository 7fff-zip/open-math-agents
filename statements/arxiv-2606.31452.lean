import Mathlib

open scoped BigOperators
open MvPolynomial

namespace OMA.S_arxiv_2606_31452

abbrev Coordinates := Fin 3
abbrev PlanePolynomial := MvPolynomial Coordinates ℂ
abbrev Arrangement := Fin 3 → PlanePolynomial
abbrev AffinePoint := Fin 2 → ℂ

noncomputable def arrangementOne : Arrangement :=
  let x : PlanePolynomial := X 0
  let y : PlanePolynomial := X 1
  let z : PlanePolynomial := X 2
  ![x ^ 2 + 2 * y ^ 2 - 3 * z ^ 2, x ^ 2 + y ^ 2 - 2 * z ^ 2,
    x ^ 2 + y * z - 2 * z ^ 2]

noncomputable def arrangementTwo : Arrangement :=
  let x : PlanePolynomial := X 0
  let y : PlanePolynomial := X 1
  let z : PlanePolynomial := X 2
  ![x ^ 2 + 2 * y ^ 2 - 3 * z ^ 2, x ^ 2 + y ^ 2 - 2 * z ^ 2,
    x ^ 2 + 2 * x * z + 2 * y * z - z ^ 2]

noncomputable def affEval (f : PlanePolynomial) (p : AffinePoint) : ℂ :=
  eval (![p 0, p 1, 1] : Coordinates → ℂ) f

def Incident (A : Arrangement) (p : AffinePoint) (i : Fin 3) : Prop :=
  affEval (A i) p = 0

abbrev SingularPoint (A : Arrangement) :=
  {p : AffinePoint // ∃ i j : Fin 3, i ≠ j ∧ Incident A p i ∧ Incident A p j}

def SmoothAndTransverse (A : Arrangement) : Prop :=
  (∀ (v : Coordinates → ℂ) (i : Fin 3), v ≠ 0 → eval v (A i) = 0 →
    ∃ k : Coordinates, eval v (pderiv k (A i)) ≠ 0) ∧
  (∀ (x y : ℂ) (i j : Fin 3), (x ≠ 0 ∨ y ≠ 0) → i ≠ j →
    ¬ (eval (![x, y, 0] : Coordinates → ℂ) (A i) = 0 ∧
      eval (![x, y, 0] : Coordinates → ℂ) (A j) = 0)) ∧
  (∀ (p : AffinePoint) (i j : Fin 3), i ≠ j → Incident A p i → Incident A p j →
    affEval (pderiv 0 (A i)) p * affEval (pderiv 1 (A j)) p -
      affEval (pderiv 1 (A i)) p * affEval (pderiv 0 (A j)) p ≠ 0)

noncomputable def relationMap (A : Arrangement) (d : ℕ) :
    (Coordinates → homogeneousSubmodule Coordinates ℂ d) →ₗ[ℂ] PlanePolynomial where
  toFun g := ∑ i : Coordinates, (g i : PlanePolynomial) * pderiv i (∏ j : Fin 3, A j)
  map_add' a b := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    simp [Finset.smul_sum]

/-- The first strong Ziegler pair of Proposition 5.8, with a degree-three distinction. -/
theorem main :
    SmoothAndTransverse arrangementOne ∧ SmoothAndTransverse arrangementTwo ∧
    (∃ (σ : Equiv.Perm (Fin 3))
        (e : SingularPoint arrangementOne ≃ SingularPoint arrangementTwo),
      ∀ (p : SingularPoint arrangementOne) (i : Fin 3),
        Incident arrangementOne p.val i ↔ Incident arrangementTwo (e p).val (σ i)) ∧
    Module.finrank ℂ (relationMap arrangementOne 3).ker = 1 ∧
    Module.finrank ℂ (relationMap arrangementTwo 3).ker = 0 := by
  sorry

end OMA.S_arxiv_2606_31452
