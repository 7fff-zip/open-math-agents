import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R1

/-!
# Reduction of Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R1.H2

We prove three unconditional consequences and split the non-axis-aligned lines of `A` by slope sign:
1. `7 * ρ < 1`: because `A.card ≤ V0.card * V1.card` and `V0.card + V1.card ≤ (1 - 2 * ρ) * S.card`
   by disjointness, AM-GM gives `4 * ρ ≤ (1 - 2 * ρ) ^ 2`, closing `1 / 7 ≤ ρ`.
2. Axis-aligned elimination: at most `V0.card ≤ S.card` lines in `A` are vertical (`x 0 = y 0`)
   and at most `V0.card ≤ S.card` are horizontal (`x 1 = y 1`). For `4 / ρ ≤ S.card`, removing
   both leaves a subset `A' ⊆ A` of size `≥ (ρ / 2) * S.card ^ 2` with `x 0 ≠ y 0 ∧ x 1 ≠ y 1`.
3. Combining Melchior's premise on `S` with `A ⊆ L₄(S)` gives
   `(ρ / 4) * S.card ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard`.
4. Splits `A' = Apos ∪ Aneg` by whether `0 < (y 1 - x 1) * (y 0 - x 0)` (`H1`, positive slope)
   or `(y 1 - x 1) * (y 0 - x 0) < 0` (`H2`, negative slope), passing to the larger half with
   density `ρ / 4` and re-deriving all four Cauchy-Schwarz second-moment bounds on `V0..V3`.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R1_H2_R1

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

private lemma linesWithPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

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

private lemma seven_mul_rho_lt_one {ρ : ℝ} (hρ : 0 < ρ)
    {S V0 V1 V2 V3 : Finset ℝ²} (hSpos : 1 ≤ S.card)
    (h0S : V0 ⊆ S) (h1S : V1 ⊆ S) (h2S : V2 ⊆ S) (h3S : V3 ⊆ S)
    (hd01 : Disjoint V0 V1) (hd02 : Disjoint V0 V2) (hd03 : Disjoint V0 V3)
    (hd12 : Disjoint V1 V2) (hd13 : Disjoint V1 V3) (hd23 : Disjoint V2 V3)
    (h0 : ρ * (S.card : ℝ) ≤ V0.card) (h1 : ρ * (S.card : ℝ) ≤ V1.card)
    (h2 : ρ * (S.card : ℝ) ≤ V2.card) (h3 : ρ * (S.card : ℝ) ≤ V3.card)
    {A : Finset (AffineSubspace ℝ ℝ²)} (hA : ρ * (S.card : ℝ) ^ 2 ≤ A.card)
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1) :
    7 * ρ < 1 := by
  have hA_sub : A ⊆ (V0 ×ˢ V1).image (fun xy => line[ℝ, xy.1, xy.2]) := by
    intro L hL
    obtain ⟨hL4, hL0, hL1, _, _⟩ := hA4 L hL
    rcases hL4.1 with ⟨p, _, q, _, hpq, he⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hL0
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hL1
    have hx' : x ∈ V0.filter (fun z => z ∈ L) := by rw [hx]; exact Finset.mem_singleton_self x
    have hy' : y ∈ V1.filter (fun z => z ∈ L) := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hx0, hxL⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hy1, hyL⟩ := Finset.mem_filter.mp hy'
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd01 hx0 (h ▸ hy1)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx0, hy1⟩,
      line_eq_of_mem_mem hpq he hxy hxL hyL⟩
  have hA_le : A.card ≤ V0.card * V1.card :=
    (Finset.card_le_card hA_sub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
  have hsum_le : V0.card + V1.card + V2.card + V3.card ≤ S.card := by
    have h01 : (V0 ∪ V1).card = V0.card + V1.card := Finset.card_union_of_disjoint hd01
    have h012 : ((V0 ∪ V1) ∪ V2).card = (V0 ∪ V1).card + V2.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    have h0123 : (((V0 ∪ V1) ∪ V2) ∪ V3).card = ((V0 ∪ V1) ∪ V2).card + V3.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩)
    have hu : (((V0 ∪ V1) ∪ V2) ∪ V3) ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset h0S h1S) h2S) h3S
    have := Finset.card_le_card hu
    omega
  have hn_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hsum_R : (V0.card : ℝ) + V1.card + V2.card + V3.card ≤ S.card := by exact_mod_cast hsum_le
  have hA_R : (A.card : ℝ) ≤ (V0.card : ℝ) * V1.card := by exact_mod_cast hA_le
  have h4ρ : 4 * ρ ≤ 1 := by nlinarith
  have hquad : 4 * ρ ≤ (1 - 2 * ρ) ^ 2 := by
    have hab : (V0.card : ℝ) + V1.card ≤ (1 - 2 * ρ) * S.card := by linarith
    have h4ab : 4 * ((V0.card : ℝ) * V1.card) ≤ ((V0.card : ℝ) + V1.card) ^ 2 := by
      nlinarith [sq_nonneg ((V0.card : ℝ) - V1.card)]
    have hsq : ((V0.card : ℝ) + V1.card) ^ 2 ≤ ((1 - 2 * ρ) * S.card) ^ 2 := by
      have h0le : (0 : ℝ) ≤ (V0.card : ℝ) + V1.card := by positivity
      nlinarith
    have hfin : 4 * ρ * (S.card : ℝ) ^ 2 ≤ (1 - 2 * ρ) ^ 2 * (S.card : ℝ) ^ 2 := by nlinarith
    have hn2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  by_contra h7
  push Not at h7
  have hprod : (4 * ρ - 1) * (7 * ρ - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

private lemma vert_line_eq {x₁ y₁ x₂ y₂ : ℝ²} {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (h1 : line[ℝ, x₁, y₁] = L₁) (h2 : line[ℝ, x₂, y₂] = L₂)
    (hne1 : x₁ ≠ y₁) (hne2 : x₂ ≠ y₂)
    (hc1 : x₁ 0 = y₁ 0) (hc2 : x₂ 0 = y₂ 0) (hc : x₁ 0 = x₂ 0) :
    L₁ = L₂ := by
  have hy1 : y₁ 1 - x₁ 1 ≠ 0 := by
    intro h0
    apply hne1
    ext i; fin_cases i
    · exact hc1
    · dsimp; linarith
  have hmem : ∀ z : ℝ², z 0 = x₁ 0 → z ∈ L₁ := by
    intro z hz0
    rw [← h1]
    have hlm : AffineMap.lineMap x₁ y₁ ((z 1 - x₁ 1) / (y₁ 1 - x₁ 1)) = z := by
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply_module, hz0, hc1]; ring
      · simp [AffineMap.lineMap_apply_module]
        field_simp [hy1]
        ring
    rw [← hlm]
    exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ x₁ y₁) (right_mem_affineSpan_pair ℝ x₁ y₁)
  exact (line_eq_of_mem_mem hne1 h1 hne2 (hmem x₂ hc.symm) (hmem y₂ (hc2.symm.trans hc.symm))).symm.trans h2

private lemma horiz_line_eq {x₁ y₁ x₂ y₂ : ℝ²} {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (h1 : line[ℝ, x₁, y₁] = L₁) (h2 : line[ℝ, x₂, y₂] = L₂)
    (hne1 : x₁ ≠ y₁) (hne2 : x₂ ≠ y₂)
    (hc1 : x₁ 1 = y₁ 1) (hc2 : x₂ 1 = y₂ 1) (hc : x₁ 1 = x₂ 1) :
    L₁ = L₂ := by
  have hx1 : y₁ 0 - x₁ 0 ≠ 0 := by
    intro h0
    apply hne1
    ext i; fin_cases i
    · dsimp; linarith
    · exact hc1
  have hmem : ∀ z : ℝ², z 1 = x₁ 1 → z ∈ L₁ := by
    intro z hz1
    rw [← h1]
    have hlm : AffineMap.lineMap x₁ y₁ ((z 0 - x₁ 0) / (y₁ 0 - x₁ 0)) = z := by
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply_module]
        field_simp [hx1]
        ring
      · simp [AffineMap.lineMap_apply_module, hz1, hc1]; ring
    rw [← hlm]
    exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ x₁ y₁) (right_mem_affineSpan_pair ℝ x₁ y₁)
  exact (line_eq_of_mem_mem hne1 h1 hne2 (hmem x₂ hc.symm) (hmem y₂ (hc2.symm.trans hc.symm))).symm.trans h2

private lemma axis_aligned_card_le {S V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (h0S : V0 ⊆ S) (hd01 : Disjoint V0 V1)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1) :
    (A.filter (fun L => ∃ x ∈ V0, ∃ y ∈ V1, x ∈ L ∧ y ∈ L ∧ (x 0 = y 0 ∨ x 1 = y 1))).card ≤
      2 * S.card := by
  let Avert := A.filter (fun L => ∃ x ∈ V0, ∃ y ∈ V1, x ∈ L ∧ y ∈ L ∧ x 0 = y 0)
  let Ahor := A.filter (fun L => ∃ x ∈ V0, ∃ y ∈ V1, x ∈ L ∧ y ∈ L ∧ x 1 = y 1)
  have hsub : A.filter (fun L => ∃ x ∈ V0, ∃ y ∈ V1, x ∈ L ∧ y ∈ L ∧ (x 0 = y 0 ∨ x 1 = y 1)) ⊆
      Avert ∪ Ahor := by
    intro L hL
    obtain ⟨hLA, x, hx, y, hy, hxL, hyL, hxy⟩ := Finset.mem_filter.mp hL
    rw [Finset.mem_union]
    rcases hxy with h0 | h1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hLA, x, hx, y, hy, hxL, hyL, h0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hLA, x, hx, y, hy, hxL, hyL, h1⟩)
  have hvert : Avert.card ≤ S.card := by
    let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
      if h : L ∈ Avert then (Classical.choose (Finset.mem_filter.mp h).2) 0 else 0
    have hf_sub : Avert.image f ⊆ S.image (fun p : ℝ² => p 0) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨L, hL, rfl⟩
      simp only [f, dif_pos hL]
      have hx := Classical.choose_spec (Finset.mem_filter.mp hL).2
      exact Finset.mem_image.mpr ⟨_, h0S hx.1, rfl⟩
    have hf_inj : (Avert : Set (AffineSubspace ℝ ℝ²)).InjOn f := by
      intro L₁ hL₁ L₂ hL₂ hfeq
      have hL₁' : L₁ ∈ Avert := Finset.mem_coe.mp hL₁
      have hL₂' : L₂ ∈ Avert := Finset.mem_coe.mp hL₂
      simp only [f, dif_pos hL₁', dif_pos hL₂'] at hfeq
      set x₁ := Classical.choose (Finset.mem_filter.mp hL₁').2
      obtain ⟨hx₁V0, y₁, hy₁V1, hx₁L₁, hy₁L₁, hxy₁0⟩ := Classical.choose_spec (Finset.mem_filter.mp hL₁').2
      set x₂ := Classical.choose (Finset.mem_filter.mp hL₂').2
      obtain ⟨hx₂V0, y₂, hy₂V1, hx₂L₂, hy₂L₂, hxy₂0⟩ := Classical.choose_spec (Finset.mem_filter.mp hL₂').2
      have hne1 : x₁ ≠ y₁ := fun h => Finset.disjoint_left.mp hd01 (show x₁ ∈ V0 from hx₁V0) (h ▸ hy₁V1)
      have hne2 : x₂ ≠ y₂ := fun h => Finset.disjoint_left.mp hd01 (show x₂ ∈ V0 from hx₂V0) (h ▸ hy₂V1)
      rcases (hA L₁ (Finset.mem_filter.mp hL₁').1).1.1 with ⟨p₁, _, q₁, _, hpq₁, he₁⟩
      rcases (hA L₂ (Finset.mem_filter.mp hL₂').1).1.1 with ⟨p₂, _, q₂, _, hpq₂, he₂⟩
      exact vert_line_eq (line_eq_of_mem_mem hpq₁ he₁ hne1 hx₁L₁ hy₁L₁)
        (line_eq_of_mem_mem hpq₂ he₂ hne2 hx₂L₂ hy₂L₂) hne1 hne2 hxy₁0 hxy₂0 hfeq
    calc Avert.card = (Avert.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (S.image (fun p : ℝ² => p 0)).card := Finset.card_le_card hf_sub
      _ ≤ S.card := Finset.card_image_le
  have hhor : Ahor.card ≤ S.card := by
    let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
      if h : L ∈ Ahor then (Classical.choose (Finset.mem_filter.mp h).2) 1 else 0
    have hf_sub : Ahor.image f ⊆ S.image (fun p : ℝ² => p 1) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨L, hL, rfl⟩
      simp only [f, dif_pos hL]
      have hx := Classical.choose_spec (Finset.mem_filter.mp hL).2
      exact Finset.mem_image.mpr ⟨_, h0S hx.1, rfl⟩
    have hf_inj : (Ahor : Set (AffineSubspace ℝ ℝ²)).InjOn f := by
      intro L₁ hL₁ L₂ hL₂ hfeq
      have hL₁' : L₁ ∈ Ahor := Finset.mem_coe.mp hL₁
      have hL₂' : L₂ ∈ Ahor := Finset.mem_coe.mp hL₂
      simp only [f, dif_pos hL₁', dif_pos hL₂'] at hfeq
      set x₁ := Classical.choose (Finset.mem_filter.mp hL₁').2
      obtain ⟨hx₁V0, y₁, hy₁V1, hx₁L₁, hy₁L₁, hxy₁1⟩ := Classical.choose_spec (Finset.mem_filter.mp hL₁').2
      set x₂ := Classical.choose (Finset.mem_filter.mp hL₂').2
      obtain ⟨hx₂V0, y₂, hy₂V1, hx₂L₂, hy₂L₂, hxy₂1⟩ := Classical.choose_spec (Finset.mem_filter.mp hL₂').2
      have hne1 : x₁ ≠ y₁ := fun h => Finset.disjoint_left.mp hd01 (show x₁ ∈ V0 from hx₁V0) (h ▸ hy₁V1)
      have hne2 : x₂ ≠ y₂ := fun h => Finset.disjoint_left.mp hd01 (show x₂ ∈ V0 from hx₂V0) (h ▸ hy₂V1)
      rcases (hA L₁ (Finset.mem_filter.mp hL₁').1).1.1 with ⟨p₁, _, q₁, _, hpq₁, he₁⟩
      rcases (hA L₂ (Finset.mem_filter.mp hL₂').1).1.1 with ⟨p₂, _, q₂, _, hpq₂, he₂⟩
      exact horiz_line_eq (line_eq_of_mem_mem hpq₁ he₁ hne1 hx₁L₁ hy₁L₁)
        (line_eq_of_mem_mem hpq₂ he₂ hne2 hx₂L₂ hy₂L₂) hne1 hne2 hxy₁1 hxy₂1 hfeq
    calc Ahor.card = (Ahor.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (S.image (fun p : ℝ² => p 1)).card := Finset.card_le_card hf_sub
      _ ≤ S.card := Finset.card_image_le
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le Avert Ahor)
  omega

/-- Positive-slope half (`0 < (y 1 - x 1) * (y 0 - x 0)`), with `7 * ρ < 1` and Melchior bound. -/
def H1 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)), (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d → ∀ (p₀ v : ℝ²) (t₀ : ℝ),
    eval (fun i => p₀ i + t₀ * v i) F ≠ 0 → ∀ R : Finset ℝ,
    (R.filter (fun t : ℝ => eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ ρ : ℝ, 0 < ρ → 7 * ρ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ρ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ V0 V1 V2 V3 : Finset ℝ², V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (· ∈ L)).card = 1 ∧ (V1.filter (· ∈ L)).card = 1 ∧
          (V2.filter (· ∈ L)).card = 1 ∧ (V3.filter (· ∈ L)).card = 1) →
        (∀ L ∈ A, ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → 0 < (y 1 - x 1) * (y 0 - x 0)) →
        ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
            ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
              x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 → w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
              ∀ t1 t2 t3 : ℝ, w1 = (1 - t1) • x + t1 • y → z = (1 - t2) • x + t2 • w2 →
                z = (1 - t3) • w3 + t3 • y → ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

/-- Negative-slope half (`(y 1 - x 1) * (y 0 - x 0) < 0`), with `7 * ρ < 1` and Melchior bound. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)), (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d → ∀ (p₀ v : ℝ²) (t₀ : ℝ),
    eval (fun i => p₀ i + t₀ * v i) F ≠ 0 → ∀ R : Finset ℝ,
    (R.filter (fun t : ℝ => eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ ρ : ℝ, 0 < ρ → 7 * ρ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ρ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ V0 V1 V2 V3 : Finset ℝ², V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (· ∈ L)).card = 1 ∧ (V1.filter (· ∈ L)).card = 1 ∧
          (V2.filter (· ∈ L)).card = 1 ∧ (V3.filter (· ∈ L)).card = 1) →
        (∀ L ∈ A, ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → (y 1 - x 1) * (y 0 - x 0) < 0) →
        ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
            ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
              x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 → w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
              ∀ t1 t2 t3 : ℝ, w1 = (1 - t1) • x + t1 • y → z = (1 - t2) • x + t2 • w2 →
                z = (1 - t3) • w3 + t3 • y → ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 hBbound hpoly ρ hρ
  by_cases h7 : 7 * ρ < 1
  · have hq : 0 < ρ / 4 := by linarith
    have h7' : 7 * (ρ / 4) < 1 := by linarith
    obtain ⟨k₁, η₁, hη₁, N₁, hN₁⟩ := h1 hBbound hpoly (ρ / 4) hq h7'
    obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 hBbound hpoly (ρ / 4) hq h7'
    let M0 : ℕ := max 5 (Nat.ceil (4 / ρ))
    refine ⟨max k₁ k₂, min η₁ η₂, lt_min hη₁ hη₂, max (max N₁ N₂) M0, ?_⟩
    intro S hS hnc hmel V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
      h0 h1' h2' h3' A hA hA4 _ _ _ _
    have hS5 : 5 ≤ S.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS
    have hSbig : 4 / ρ ≤ S.card := by
      have hceil : Nat.ceil (4 / ρ) ≤ S.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hfin4 := linesWithPointsFor_finite 4 S
    have hA_le_4 : A.card ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
      have hnc4 : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = hfin4.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hnc4]
      exact Finset.card_le_card (fun L hL => hfin4.mem_toFinset.mpr (hA4 L hL).1)
    have h2_R : (ρ / 4) * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
      have h2' : (A.card : ℝ) ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
        exact_mod_cast hA_le_4.trans (hmel hS5)
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hV0' : (ρ / 4) * (S.card : ℝ) ≤ V0.card := by nlinarith
    have hV1' : (ρ / 4) * (S.card : ℝ) ≤ V1.card := by nlinarith
    have hV2' : (ρ / 4) * (S.card : ℝ) ≤ V2.card := by nlinarith
    have hV3' : (ρ / 4) * (S.card : ℝ) ≤ V3.card := by nlinarith
    let Aaxis := A.filter (fun L => ∃ x ∈ V0, ∃ y ∈ V1, x ∈ L ∧ y ∈ L ∧ (x 0 = y 0 ∨ x 1 = y 1))
    let Apos := A.filter (fun L => ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → 0 < (y 1 - x 1) * (y 0 - x 0))
    let Aneg := A.filter (fun L => ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L → (y 1 - x 1) * (y 0 - x 0) < 0)
    have hunion : A ⊆ Aaxis ∪ (Apos ∪ Aneg) := by
      intro L hL
      rw [Finset.mem_union, Finset.mem_union]
      obtain ⟨_, hL0, hL1, _, _⟩ := hA4 L hL
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hL0
      obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp hL1
      have hx0_mem : x0 ∈ V0.filter (fun p => p ∈ L) := by rw [hx0]; exact Finset.mem_singleton_self x0
      have hy0_mem : y0 ∈ V1.filter (fun p => p ∈ L) := by rw [hy0]; exact Finset.mem_singleton_self y0
      obtain ⟨hx0V0, hx0L⟩ := Finset.mem_filter.mp hx0_mem
      obtain ⟨hy0V1, hy0L⟩ := Finset.mem_filter.mp hy0_mem
      by_cases hax : x0 0 = y0 0 ∨ x0 1 = y0 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hL, x0, hx0V0, y0, hy0V1, hx0L, hy0L, hax⟩)
      · right
        push Not at hax
        have hprod_ne : (y0 1 - x0 1) * (y0 0 - x0 0) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr hax.2.symm) (sub_ne_zero.mpr hax.1.symm)
        rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
        · right
          refine Finset.mem_filter.mpr ⟨hL, fun x hx y hy hxL hyL => ?_⟩
          have hx_eq : x = x0 := Finset.mem_singleton.mp (hx0 ▸ Finset.mem_filter.mpr ⟨hx, hxL⟩)
          have hy_eq : y = y0 := Finset.mem_singleton.mp (hy0 ▸ Finset.mem_filter.mpr ⟨hy, hyL⟩)
          subst hx_eq; subst hy_eq; exact hlt
        · left
          refine Finset.mem_filter.mpr ⟨hL, fun x hx y hy hxL hyL => ?_⟩
          have hx_eq : x = x0 := Finset.mem_singleton.mp (hx0 ▸ Finset.mem_filter.mpr ⟨hx, hxL⟩)
          have hy_eq : y = y0 := Finset.mem_singleton.mp (hy0 ▸ Finset.mem_filter.mpr ⟨hy, hyL⟩)
          subst hx_eq; subst hy_eq; exact hgt
    have hax_le : Aaxis.card ≤ 2 * S.card :=
      axis_aligned_card_le h0S hd01 (fun L hL => ⟨(hA4 L hL).1, (hA4 L hL).2.1, (hA4 L hL).2.2.1⟩)
    have hsum_R : (A.card : ℝ) ≤ 2 * (S.card : ℝ) + (Apos.card : ℝ) + (Aneg.card : ℝ) := by
      have h1 := (Finset.card_le_card hunion).trans (Finset.card_union_le Aaxis (Apos ∪ Aneg))
      have h2 := Finset.card_union_le Apos Aneg
      have htot : A.card ≤ 2 * S.card + Apos.card + Aneg.card := by omega
      exact_mod_cast htot
    have h2S_le : 2 * (S.card : ℝ) ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
      have h4le : 4 ≤ (S.card : ℝ) * ρ := (div_le_iff₀ hρ).mp hSbig
      have hSpos : (0 : ℝ) ≤ S.card := by positivity
      nlinarith
    by_cases hpos : (ρ / 4) * (S.card : ℝ) ^ 2 ≤ Apos.card
    · have hsub : Apos ⊆ A := Finset.filter_subset _ _
      obtain ⟨B, hBApos, hBcard, K, hKcard, hKmem⟩ :=
        hN₁ S (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS) hnc h2_R
          V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
          hV0' hV1' hV2' hV3' Apos hpos (fun L hL => hA4 L (hsub hL))
          (fun L hL => (Finset.mem_filter.mp hL).2)
      refine ⟨B, hBApos.trans hsub, ?_, K, hKcard.trans (le_max_left _ _), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hBcard
    · have hneg : (ρ / 4) * (S.card : ℝ) ^ 2 ≤ Aneg.card := by linarith
      have hsub : Aneg ⊆ A := Finset.filter_subset _ _
      obtain ⟨B, hBAneg, hBcard, K, hKcard, hKmem⟩ :=
        hN₂ S (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS) hnc h2_R
          V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
          hV0' hV1' hV2' hV3' Aneg hneg (fun L hL => hA4 L (hsub hL))
          (fun L hL => (Finset.mem_filter.mp hL).2)
      refine ⟨B, hBAneg.trans hsub, ?_, K, hKcard.trans (le_max_right _ _), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hBcard
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S hS _ _ V0 V1 V2 V3 h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
      h0 h1' h2' h3' A hA hA4 _ _ _ _
    exact absurd (seven_mul_rho_lt_one hρ hS h0S h1S h2S h3S hd01 hd02 hd03 hd12 hd13 hd23
      h0 h1' h2' h3' hA hA4) h7

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R1_H2_R1
