import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1

/-!
# Reduction of step H1 of `Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R1`

The target is the dense-rectangle energy estimate: a positive multiple of `|S|⁴`
balanced pairs on a dense family of four-point lines.  We split on whether the
barycentric coefficient function `b` is globally constant.

H1 is the target with one substantive extra premise, `¬ ∃ t, ∀ p q, b p q = t`:
the coefficient function is not constant.  Deleting that premise recovers the
target verbatim.  H2 is the proved complementary bridge: when `b` is constant
every matrix entry has the same value, the balanced-rectangle filter keeps all
of `A`, the energy is `|A|²`, and the quadratic density assumption closes the
bound with `c = ρ²`.  `main` composes the two branches by `by_cases`, taking the
minimum of the two constants and the maximum of the two thresholds.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R1.H1.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R1.H1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- The open part: the coefficient function is not globally constant. -/
def H1 : Prop :=
∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S V0 V1 V2 V3 : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S → [V0, V1, V2, V3].Pairwise Disjoint →
  ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (x y z : AffineSubspace ℝ ℝ² → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
      (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0) →
  ∀ b : ℝ² → ℝ² → ℝ,
    (∀ L ∈ A, z L = (1 - b (y L) (z L)) • x L + b (y L) (z L) • y L) →
    (∀ p q, (¬ ∃ L ∈ A, y L = p ∧ z L = q) → b p q = 0) →
    (¬ ∃ t : ℝ, ∀ p q : ℝ², b p q = t) →
    c * (S.card : ℝ) ^ 4 ≤
      ((∑ D ∈ A, (A.filter (fun L =>
        b (y L) (z L) * b (y D) (z D) = b (y L) (z D) * b (y D) (z L))).card : ℕ) : ℝ)

/-- Proved bridge: constant coefficient makes every rectangle balanced. -/
def H2 : Prop :=
∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S V0 V1 V2 V3 : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S → [V0, V1, V2, V3].Pairwise Disjoint →
  ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (x y z : AffineSubspace ℝ ℝ² → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
      (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0) →
  ∀ b : ℝ² → ℝ² → ℝ,
    (∀ L ∈ A, z L = (1 - b (y L) (z L)) • x L + b (y L) (z L) • y L) →
    (∀ p q, (¬ ∃ L ∈ A, y L = p ∧ z L = q) → b p q = 0) →
    (∃ t : ℝ, ∀ p q : ℝ², b p q = t) →
    c * (S.card : ℝ) ^ 4 ≤
      ((∑ D ∈ A, (A.filter (fun L =>
        b (y L) (z L) * b (y D) (z D) = b (y L) (z D) * b (y D) (z L))).card : ℕ) : ℝ)

lemma constant_coefficient_bridge : H2 := by
  intro ρ hρ
  refine ⟨ρ ^ 2, sq_pos_of_pos hρ, 0, ?_⟩
  intro S V0 V1 V2 V3 hN hcap hsub hdis A x y z hAcard hgeom b hparam hzero hconst
  obtain ⟨t, ht⟩ := hconst
  have hfilter : ∀ D ∈ A, (A.filter (fun L =>
        b (y L) (z L) * b (y D) (z D) = b (y L) (z D) * b (y D) (z L))) = A := by
    intro D hD
    apply Finset.filter_eq_self.mpr
    intro L hL
    rw [ht (y L) (z L), ht (y D) (z D), ht (y L) (z D), ht (y D) (z L)]
  have hsum : (∑ D ∈ A, (A.filter (fun L =>
        b (y L) (z L) * b (y D) (z D) = b (y L) (z D) * b (y D) (z L))).card : ℕ)
      = A.card * A.card := by
    calc
      _ = ∑ D ∈ A, A.card := by
        apply Finset.sum_congr rfl
        intro D hD
        rw [hfilter D hD]
      _ = A.card * A.card := by simp
  rw [hsum]
  have hnonneg : 0 ≤ ρ * (S.card : ℝ) ^ 2 :=
    mul_nonneg (le_of_lt hρ) (sq_nonneg _)
  have hmul : (ρ * (S.card : ℝ) ^ 2) * (ρ * (S.card : ℝ) ^ 2)
      ≤ (A.card : ℝ) * (A.card : ℝ) :=
    mul_le_mul hAcard hAcard hnonneg (Nat.cast_nonneg _)
  calc
    ρ ^ 2 * (S.card : ℝ) ^ 4 = (ρ * (S.card : ℝ) ^ 2) * (ρ * (S.card : ℝ) ^ 2) := by ring
    _ ≤ (A.card : ℝ) * (A.card : ℝ) := hmul
    _ = ((A.card * A.card : ℕ) : ℝ) := by norm_num

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro h1 h2
  intro ρ hρ
  obtain ⟨c1, hc1, N1, hb1⟩ := h1 ρ hρ
  obtain ⟨c2, hc2, N2, hb2⟩ := h2 ρ hρ
  refine ⟨min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro S V0 V1 V2 V3 hN hcap hsub hdis A x y z hAcard hgeom b hparam hzero
  have hN1 : N1 ≤ S.card := le_trans (Nat.le_max_left _ _) hN
  have hN2 : N2 ≤ S.card := le_trans (Nat.le_max_right _ _) hN
  by_cases hconst : ∃ t : ℝ, ∀ p q : ℝ², b p q = t
  · have hineq := hb2 S V0 V1 V2 V3 hN2 hcap hsub hdis A x y z hAcard hgeom b hparam hzero hconst
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c1 c2) (by positivity)) hineq
  · have hineq := hb1 S V0 V1 V2 V3 hN1 hcap hsub hdis A x y z hAcard hgeom b hparam hzero hconst
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c1 c2) (by positivity)) hineq

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H1_R1
