import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2
-- Credit: @proxical

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2

open EuclideanGeometry Finset
open scoped Classical

/-- Prune all positive degrees below `d`, losing at most `d` lines per point. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (d : ℝ), 0 ≤ d →
    ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ C.card ∧
      ∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card →
        d ≤ ((C.filter (fun L => p ∈ L)).card : ℝ)

/-- The ratio conclusion for a line family with a pointwise lower bound on positive degrees. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ V0 V1 V2 V3 : Finset ℝ²,
  V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
  Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
  Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  δ * (S.card : ℝ) ≤ V0.card →
  δ * (S.card : ℝ) ≤ V1.card →
  δ * (S.card : ℝ) ≤ V2.card →
  δ * (S.card : ℝ) ≤ V3.card →
  ∀ C : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ C.card →
  (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (V0.filter (fun p => p ∈ L)).card = 1 ∧
    (V1.filter (fun p => p ∈ L)).card = 1 ∧
    (V2.filter (fun p => p ∈ L)).card = 1 ∧
    (V3.filter (fun p => p ∈ L)).card = 1) →
  (∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card →
    δ * (S.card : ℝ) ≤ ((C.filter (fun L => p ∈ L)).card : ℝ)) →
  ∃ B ⊆ C, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧
  ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
  ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
  x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
  x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
  w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
  ∀ t1 t2 t3 : ℝ,
  w1 = (1 - t1) • x + t1 • y →
  z = (1 - t2) • x + t2 • w2 →
  z = (1 - t3) • w3 + t3 • y →
  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3.H3 := by
  intro hprune hregular hincidence hroots ρ hρ
  obtain ⟨k, η, hη, N, hN⟩ := hregular hincidence hroots (ρ / 2) (by linarith)
  refine ⟨k, η, hη, N, ?_⟩
  intro S hNS hcol V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23
    hρ0 hρ1 hρ2 hρ3 A hAcard hAL _ _ _ _
  have hhalf : (ρ / 2) * (S.card : ℝ) ≤ ρ * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  obtain ⟨C, hCA, hCloss, hCdegree⟩ :=
    hprune S A ((ρ / 2) * (S.card : ℝ)) (by positivity)
  have hCcard : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ C.card := by
    calc
      (ρ / 2) * (S.card : ℝ) ^ 2 =
          ρ * (S.card : ℝ) ^ 2 - ((ρ / 2) * (S.card : ℝ)) * (S.card : ℝ) := by ring
      _ ≤ (A.card : ℝ) - ((ρ / 2) * (S.card : ℝ)) * (S.card : ℝ) :=
        sub_le_sub_right hAcard _
      _ ≤ C.card := hCloss
  obtain ⟨B, hBC, hBcard, hK⟩ :=
    hN S hNS hcol V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23
      (hhalf.trans hρ0) (hhalf.trans hρ1) (hhalf.trans hρ2) (hhalf.trans hρ3)
      C hCcard (fun L hL => hAL L (hCA hL)) hCdegree
  exact ⟨B, fun _ hL => hCA (hBC hL), hBcard, hK⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2
