import OMAReductions.R_Erdos101_erdos_101_R20

-- Reduction Erdos101.erdos_101.R20.H2.R2 of step Erdos101.erdos_101.R20.H2
-- Credit: @ubuwaits

/-!
# Erdős 101, R20.H2 through unique quadratic interpolation

A height assigns a real value to each mark. A height is locally quadratic when its restriction to
each four-point line agrees with a polynomial of degree at most two. Unique global interpolation
means that each such height is given on the whole set by exactly one bivariate quadratic of degree
at most two. Applying uniqueness to the zero height also gives independence of the six monomials.

The first step constructs a new set with this interpolation property. It preserves the absolute
lower bound on degrees and controls the cardinality increase. The second step asks whether sets
with unique global interpolation can have positive relative minimum degree at arbitrarily large
cardinalities.
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Normalize a bounded-rank core while preserving its lower bound on absolute four-line degree. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ (D : ℝ) (T : Finset ℝ²), 1 ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
      (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
      D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0) →
    ∃ U : Finset ℝ², T.card ≤ U.card ∧ η * (U.card : ℝ) ≤ C * T.card ∧
      NonCollinearFor 5 (U : Set ℝ²) ∧
      (∀ p ∈ U, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      ∀ f : ℝ² → ℝ,
        (∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ U, p ∈ L → f p = MvPolynomial.eval (fun i => p i) Q) →
        ∃! Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ U, f p = MvPolynomial.eval (fun i => p i) Q

/-- Bound the size of positive-minimum-degree cores admitting unique global interpolation. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ M : ℕ, ∀ U : Finset ℝ², M ≤ U.card →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ p ∈ U, ∃ A : Finset (AffineSubspace ℝ ℝ²), θ * (U.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    ¬ (∀ f : ℝ² → ℝ,
      (∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ U, p ∈ L → f p = MvPolynomial.eval (fun i => p i) Q) →
      ∃! Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ U, f p = MvPolynomial.eval (fun i => p i) Q)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20.H2 := by
  rintro ⟨C, hC, normalize⟩ sparse η hη D
  obtain ⟨M, exclude⟩ := sparse (η * (η / C)) (mul_pos hη (div_pos hη hC))
  refine ⟨max 1 M, ?_⟩
  intro T hT cap degree rank
  obtain ⟨U, lower, upper, capU, degreeU, uniqueU⟩ :=
    normalize η hη D T ((le_max_left ..).trans hT) cap degree rank
  refine exclude U ((le_max_right ..).trans (hT.trans lower)) capU ?_ uniqueU
  intro p hp
  obtain ⟨A, hA, lines⟩ := degreeU p hp
  refine ⟨A, ?_, lines⟩
  have scale : η * (U.card : ℝ) / C ≤ T.card :=
    (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using upper)
  calc
    (η * (η / C)) * (U.card : ℝ) = η * (η * (U.card : ℝ) / C) := by ring
    _ ≤ η * (T.card : ℝ) := mul_le_mul_of_nonneg_left scale hη.le
    _ ≤ (A.card : ℝ) := hA

/-- In two variables there are six monomials of total degree at most two. -/
theorem quadratic_finrank : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) = 6 := by
  let B := {w : Fin 3 × Fin 3 // (w.1 : ℕ) + (w.2 : ℕ) ≤ 2}
  have cardB : Fintype.card B = 6 := by decide
  classical
  let A : Set (Fin 2 →₀ ℕ) := {s | s.sum (fun _ e => e) ≤ 2}
  have total (s : Fin 2 →₀ ℕ) : s.sum (fun _ e => e) = s 0 + s 1 := by
    rw [s.sum_fintype (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
  have small (z : A) : z.val 0 + z.val 1 ≤ 2 := (total z.val) ▸ z.property
  let pm (w : B) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![(w.val.1 : ℕ), (w.val.2 : ℕ)]
  let e : A ≃ B := {
    toFun := fun z => ⟨(⟨z.val 0, by have := small z; omega⟩,
      ⟨z.val 1, by have := small z; omega⟩), small z⟩
    invFun := fun w => ⟨pm w, by change (pm w).sum _ ≤ 2; rw [total]; exact w.property⟩
    left_inv := by intro z; apply Subtype.ext; ext i; fin_cases i <;> rfl
    right_inv := by intro w; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl }
  exact (Module.finrank_eq_card_basis ((MvPolynomial.basisRestrictSupport ℝ A).reindex e)).trans cardB

/-- The parent size bound already excludes these exact cores at its fixed rank parameter six. -/
theorem exact_case_of_parent (sparse : OMA.R_Erdos101_erdos_101_R20.H2) : H2 := by
  classical
  intro θ hθ
  let V := MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2
  obtain ⟨M, exclude⟩ := sparse θ hθ 6
  refine ⟨M, ?_⟩
  intro U hU cap degree interpolate
  apply exclude U hU cap degree
  intro m F hF hm
  choose q hq using fun j => (interpolate (F j) (hF j)).exists
  let v : Fin m → V := fun j => ⟨q j, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hq j).1⟩
  have hd : ¬ LinearIndependent ℝ v := by
    intro independent
    have low : m ≤ Module.finrank ℝ V := by simpa using independent.fintype_card_le_finrank
    rw [show Module.finrank ℝ V = 6 from quadratic_finrank] at low
    exact (not_lt_of_ge (by exact_mod_cast low)) hm
  obtain ⟨a, relation, i, nonzero⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨a, fun ha => nonzero (congrFun ha i), ?_⟩
  intro p hp
  let ev : V →ₗ[ℝ] ℝ := (MvPolynomial.aeval (fun i => p i)).toLinearMap.comp V.subtype
  have h := congrArg ev relation
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ((hq j).2 p hp)).trans h

/-- Normalization makes the exact size exclusion equivalent to the original size exclusion. -/
theorem exact_case_iff (normalize : H1) : OMA.R_Erdos101_erdos_101_R20.H2 ↔ H2 :=
  ⟨exact_case_of_parent, main normalize⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R2
