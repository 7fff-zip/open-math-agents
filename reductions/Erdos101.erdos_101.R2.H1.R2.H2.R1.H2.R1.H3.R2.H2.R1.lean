import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R1_H3_R2

/-!
# Reduction of Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R1.H3.R2.H2

We prove three unconditional consequences and split `A''` by slope sign:
1. `12 * ρ < 1`: because `A'' ⊆ linesWithPointsFor 4 (S : Set ℝ²)` and
   `12 * |L₄(S)| ≤ S.card * (S.card - 1) < S.card ^ 2`, closing `1 / 12 ≤ ρ`.
2. `ρ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard`: from Melchior's premise.
3. Linear lower bounds `ρ * S.card ≤ V0.card`, `V1.card`, `V2.card`, `V3.card`: each pair of
   distinct parts `(Vi, Vj)` uniquely determines every line `L ∈ A''`, so `A''.card ≤ Vi.card * Vj.card ≤ Vi.card * S.card`.
4. Splits `A'' = Apos ∪ Aneg` by whether the unique `x ∈ V0 ∩ L`, `y ∈ V1 ∩ L` satisfy
   `0 < (y 1 - x 1) * (y 0 - x 0)` (`H1`, positive slope) or
   `(y 1 - x 1) * (y 0 - x 0) < 0` (`H2`, negative slope), passing to the larger half with density `ρ / 2`.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R1.H3.R2.H2.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R1.H3.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R1_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma linesWithPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma linesWithPointsFor_filter_card {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = k := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_eq_of_mem_mem {p q x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hpq : p ≠ q) (hL : line[ℝ, p, q] = L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hdir_le : (line[ℝ, x, y]).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin2 : Module.finrank ℝ L.direction = 1 := by
    rw [← hL, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

private lemma twelve_mul_four_le (S : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := by
  have hfin := linesWithPointsFor_finite 4 S
  let Ls := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Ls.card := by
    rw [← Set.ncard_coe_finset]; simp [Ls]
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hncard, ← hoff]
  have hbi : (Ls.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)) ⊆ S.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hmem⟩
    rw [Finset.mem_offDiag] at hmem ⊢
    exact ⟨(Finset.mem_filter.mp hmem.1).1, (Finset.mem_filter.mp hmem.2.1).1, hmem.2.2⟩
  have hdisj : (Ls : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun p => p ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    rcases (hfin.mem_toFinset.mp hL₁).1 with ⟨p₁, _, q₁, _, hpq₁, he₁⟩
    rcases (hfin.mem_toFinset.mp hL₂).1 with ⟨p₂, _, q₂, _, hpq₂, he₂⟩
    have e1 := line_eq_of_mem_mem hpq₁ he₁ h1.2.2
      (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2.1).2
    have e2 := line_eq_of_mem_mem hpq₂ he₂ h1.2.2
      (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2.1).2
    exact hne (e1.symm.trans e2)
  have hcard : (Ls.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)).card = 12 * Ls.card := by
    rw [Finset.card_biUnion hdisj]
    have h12 : ∀ L ∈ Ls, ((S.filter (fun p => p ∈ L)).offDiag).card = 12 := by
      intro L hL
      rw [Finset.offDiag_card, linesWithPointsFor_filter_card (hfin.mem_toFinset.mp hL)]
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hbi

private lemma card_A_le_mul_parts {S U W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint U W)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ U.card * W.card := by
  have hsub : A ⊆ (U ×ˢ W).image (fun xy => line[ℝ, xy.1, xy.2]) := by
    intro L hL
    obtain ⟨hL4, hLU, hLW⟩ := hA L hL
    rcases hL4.1 with ⟨p, _, q, _, hpq, he⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hLU
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hLW
    have hx' : x ∈ U.filter (fun z => z ∈ L) := by rw [hx]; exact Finset.mem_singleton_self x
    have hy' : y ∈ W.filter (fun z => z ∈ L) := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hxU, hxL⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hyW, hyL⟩ := Finset.mem_filter.mp hy'
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hxU (h ▸ hyW)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxU, hyW⟩,
      line_eq_of_mem_mem hpq he hxy hxL hyL⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))

private lemma part_card_ge {ρ : ℝ} {S U W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hSpos : 1 ≤ S.card) (hWS : W ⊆ S) (hdisj : Disjoint U W)
    (hAcard : ρ * (S.card : ℝ) ^ 2 ≤ A.card)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1) :
    ρ * (S.card : ℝ) ≤ U.card := by
  have h1 : A.card ≤ U.card * S.card :=
    (card_A_le_mul_parts hdisj hA).trans (Nat.mul_le_mul_left U.card (Finset.card_le_card hWS))
  have h1R : (A.card : ℝ) ≤ (U.card : ℝ) * (S.card : ℝ) := by exact_mod_cast h1
  have hS_R : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  nlinarith

/-- Positive-slope half: `0 < (y 1 - x 1) * (y 0 - x 0)` on `(V0 ∩ L) × (V1 ∩ L)`, with
`12 * ρ < 1`, Melchior bound, and linear lower bounds on `V0, V1, V2, V3`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → 12 * ρ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ρ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A'' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A''.card →
        (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A'', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → 0 < (y 1 - x 1) * (y 0 - x 0)) →
        (∀ L ∈ A'', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
          p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1) →
        ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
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

/-- Negative-slope half: `(y 1 - x 1) * (y 0 - x 0) < 0` on `(V0 ∩ L) × (V1 ∩ L)`, with
`12 * ρ < 1`, Melchior bound, and linear lower bounds on `V0, V1, V2, V3`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → 12 * ρ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ρ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A'' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A''.card →
        (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A'', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → (y 1 - x 1) * (y 0 - x 0) < 0) →
        (∀ L ∈ A'', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
          p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1) →
        ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 ρ hρ
  by_cases h12 : 12 * ρ < 1
  · have hhalf : 0 < ρ / 2 := by linarith
    have h12' : 12 * (ρ / 2) < 1 := by linarith
    obtain ⟨k₁, η₁, hη₁, N₁, hN₁⟩ := h1 (ρ / 2) hhalf h12'
    obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 (ρ / 2) hhalf h12'
    refine ⟨max k₁ k₂, min η₁ η₂, lt_min hη₁ hη₂, max (max N₁ N₂) 5, ?_⟩
    intro S hS hnc hmel V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23 A'' hA'' hparts hslope
    have hS5 : 5 ≤ S.card := le_trans (le_max_right _ _) hS
    have hS1 : 1 ≤ S.card := by omega
    have hfin4 := linesWithPointsFor_finite 4 S
    have hA4 : A''.card ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
      have hnc4 : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = hfin4.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hnc4]
      exact Finset.card_le_card (fun L hL => hfin4.mem_toFinset.mpr (hparts L hL).1)
    have h2le : A''.card ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := hA4.trans (hmel hS5)
    have h2_R : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
      have h2' : (A''.card : ℝ) ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by exact_mod_cast h2le
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hV0_ge : (ρ / 2) * (S.card : ℝ) ≤ V0.card := by
      have h := part_card_ge hS1 h1S hd01 hA'' (fun L hL => ⟨(hparts L hL).1, (hparts L hL).2.1, (hparts L hL).2.2.1⟩)
      have : (0 : ℝ) ≤ S.card := by positivity
      nlinarith
    have hV1_ge : (ρ / 2) * (S.card : ℝ) ≤ V1.card := by
      have h := part_card_ge hS1 h0S hd01.symm hA'' (fun L hL => ⟨(hparts L hL).1, (hparts L hL).2.2.1, (hparts L hL).2.1⟩)
      have : (0 : ℝ) ≤ S.card := by positivity
      nlinarith
    have hV2_ge : (ρ / 2) * (S.card : ℝ) ≤ V2.card := by
      have h := part_card_ge hS1 h0S hd02.symm hA'' (fun L hL => ⟨(hparts L hL).1, (hparts L hL).2.2.2.1, (hparts L hL).2.1⟩)
      have : (0 : ℝ) ≤ S.card := by positivity
      nlinarith
    have hV3_ge : (ρ / 2) * (S.card : ℝ) ≤ V3.card := by
      have h := part_card_ge hS1 h0S hd03.symm hA'' (fun L hL => ⟨(hparts L hL).1, (hparts L hL).2.2.2.2, (hparts L hL).2.1⟩)
      have : (0 : ℝ) ≤ S.card := by positivity
      nlinarith
    let Apos := A''.filter (fun L => ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → 0 < (y 1 - x 1) * (y 0 - x 0))
    let Aneg := A''.filter (fun L => ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → (y 1 - x 1) * (y 0 - x 0) < 0)
    have hunion : A'' ⊆ Apos ∪ Aneg := by
      intro L hL
      rw [Finset.mem_union]
      obtain ⟨_, hL0, hL1, _, _⟩ := hparts L hL
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hL0
      obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp hL1
      have hx0_mem : x0 ∈ V0.filter (fun p => p ∈ L) := by rw [hx0]; exact Finset.mem_singleton_self x0
      have hy0_mem : y0 ∈ V1.filter (fun p => p ∈ L) := by rw [hy0]; exact Finset.mem_singleton_self y0
      obtain ⟨hx0V0, hx0L⟩ := Finset.mem_filter.mp hx0_mem
      obtain ⟨hy0V1, hy0L⟩ := Finset.mem_filter.mp hy0_mem
      have hne : x0 ≠ y0 := fun h => Finset.disjoint_left.mp hd01 hx0V0 (h ▸ hy0V1)
      have hsl := hslope L hL x0 (h0S hx0V0) y0 (h1S hy0V1) hx0L hy0L hne
      have hprod_ne : (y0 1 - x0 1) * (y0 0 - x0 0) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hsl.2.1.symm) (sub_ne_zero.mpr hsl.1.symm)
      rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
      · right
        refine Finset.mem_filter.mpr ⟨hL, fun x hx y hy hxL hyL => ?_⟩
        have hx_eq : x = x0 := by
          have : x ∈ ({x0} : Finset ℝ²) := by rw [← hx0]; exact Finset.mem_filter.mpr ⟨hx, hxL⟩
          exact Finset.mem_singleton.mp this
        have hy_eq : y = y0 := by
          have : y ∈ ({y0} : Finset ℝ²) := by rw [← hy0]; exact Finset.mem_filter.mpr ⟨hy, hyL⟩
          exact Finset.mem_singleton.mp this
        subst hx_eq; subst hy_eq; exact hlt
      · left
        refine Finset.mem_filter.mpr ⟨hL, fun x hx y hy hxL hyL => ?_⟩
        have hx_eq : x = x0 := by
          have : x ∈ ({x0} : Finset ℝ²) := by rw [← hx0]; exact Finset.mem_filter.mpr ⟨hx, hxL⟩
          exact Finset.mem_singleton.mp this
        have hy_eq : y = y0 := by
          have : y ∈ ({y0} : Finset ℝ²) := by rw [← hy0]; exact Finset.mem_filter.mpr ⟨hy, hyL⟩
          exact Finset.mem_singleton.mp this
        subst hx_eq; subst hy_eq; exact hgt
    have hsum : (A''.card : ℝ) ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
      have := (Finset.card_le_card hunion).trans (Finset.card_union_le Apos Aneg)
      exact_mod_cast this
    by_cases hpos : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ Apos.card
    · have hsub : Apos ⊆ A'' := Finset.filter_subset _ _
      obtain ⟨B, hBApos, hBcard, K, hKcard, hKmem⟩ :=
        hN₁ S (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS) hnc h2_R
          V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
          hV0_ge hV1_ge hV2_ge hV3_ge Apos hpos
          (fun L hL => hparts L (hsub hL)) (fun L hL => (Finset.mem_filter.mp hL).2)
          (fun L hL => hslope L (hsub hL))
      refine ⟨B, hBApos.trans hsub, ?_, K, hKcard.trans (le_max_left _ _), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hBcard
    · have hneg : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ Aneg.card := by linarith
      have hsub : Aneg ⊆ A'' := Finset.filter_subset _ _
      obtain ⟨B, hBAneg, hBcard, K, hKcard, hKmem⟩ :=
        hN₂ S (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS) hnc h2_R
          V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
          hV0_ge hV1_ge hV2_ge hV3_ge Aneg hneg
          (fun L hL => hparts L (hsub hL)) (fun L hL => (Finset.mem_filter.mp hL).2)
          (fun L hL => hslope L (hsub hL))
      refine ⟨B, hBAneg.trans hsub, ?_, K, hKcard.trans (le_max_right _ _), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hBcard
  · refine ⟨0, 1, by norm_num, 5, ?_⟩
    intro S hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A'' hA'' hparts _
    exfalso
    have hfin4 := linesWithPointsFor_finite 4 S
    have hA4 : A''.card ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
      have hnc4 : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = hfin4.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hnc4]
      exact Finset.card_le_card (fun L hL => hfin4.mem_toFinset.mpr (hparts L hL).1)
    have h12S := twelve_mul_four_le S
    have hnat : 12 * A''.card ≤ S.card * (S.card - 1) :=
      (Nat.mul_le_mul_left 12 hA4).trans h12S
    have hlt : S.card * (S.card - 1) < S.card ^ 2 := by
      have : S.card * (S.card - 1) + S.card = S.card ^ 2 := by
        have h1 : S.card * (S.card - 1) + S.card * 1 = S.card * ((S.card - 1) + 1) :=
          (Nat.mul_add _ _ _).symm
        rw [mul_one, Nat.sub_add_cancel (by omega), ← sq] at h1
        exact h1
      omega
    have h12lt : 12 * (A''.card : ℝ) < (S.card : ℝ) ^ 2 := by
      have : 12 * A''.card < S.card ^ 2 := lt_of_le_of_lt hnat hlt
      exact_mod_cast this
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
      positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R1_H3_R2_H2_R1
