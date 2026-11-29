import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1

/-!
Eliminate vertical and horizontal lines from `L`, bound `(T \ B) \ U` from below, and split
`Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H1` by the slope sign of oblique lines:

1. For `N ≥ 64 * C`, `B.card ^ 2 ≤ C * T.card` forces `8 * B.card ≤ T.card`, and combined with
   `4 * U.card ≤ 3 * T.card` and `Disjoint U B`, at least `T.card / 8` points of `T \ B` lie
   outside `U` (`T.card ≤ 8 * ((T \ B) \ U).card`).
2. Vertical lines in `L` inject into `U.image (· 0)` and horizontal lines in `L` inject into
   `U.image (· 1)`, so at most `2 * U.card ≤ 2 * T.card` lines of `L` are vertical or horizontal.
3. Every remaining oblique line `l ∈ L` has constant nonzero slope sign across all pairs of
   distinct points on `l` (`(q 1 - p 1) * (q 0 - p 0) = (t₂ - t₁) ^ 2 * ((q₀ 1 - p₀ 1) * (q₀ 0 - p₀ 0))`).
4. For `N ≥ 32 * s`, `8 * T.card ≤ L.card`, so removing vertical and horizontal lines leaves at
   least `3 * L.card / 4` oblique lines, and either the positive-slope (`H1`) or negative-slope
   (`H2`) subcollection `L' ⊆ L` satisfies `3 * T.card ^ 2 ≤ 32 * s * L'.card`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

private lemma vert_line_eq {p q p' q' : ℝ²}
    (hpq : p 1 ≠ q 1) (hpq' : p' 1 ≠ q' 1)
    (hx1 : p 0 = q 0) (hx2 : p' 0 = q' 0) (hx : p 0 = p' 0) :
    line[ℝ, p, q] = line[ℝ, p', q'] := by
  have hchar : ∀ a b : ℝ², a 1 ≠ b 1 → a 0 = b 0 →
      ∀ x : ℝ², x ∈ line[ℝ, a, b] ↔ x 0 = a 0 := by
    intro a b hab hax x
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module, hax]; ring
    · intro hxx
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 1 - a 1) / (b 1 - a 1)) * a 0 + (x 1 - a 1) / (b 1 - a 1) * b 0 = x 0
        rw [← hax, hxx]; ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 1 - a 1) / (b 1 - a 1)) * a 1 + (x 1 - a 1) / (b 1 - a 1) * b 1 = x 1
        have hne : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp [hne]; ring
  ext x
  rw [hchar p q hpq hx1 x, hchar p' q' hpq' hx2 x, hx]

private lemma horiz_line_eq {p q p' q' : ℝ²}
    (hpq : p 0 ≠ q 0) (hpq' : p' 0 ≠ q' 0)
    (hy1 : p 1 = q 1) (hy2 : p' 1 = q' 1) (hy : p 1 = p' 1) :
    line[ℝ, p, q] = line[ℝ, p', q'] := by
  have hchar : ∀ a b : ℝ², a 0 ≠ b 0 → a 1 = b 1 →
      ∀ x : ℝ², x ∈ line[ℝ, a, b] ↔ x 1 = a 1 := by
    intro a b hab hay x
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module, hay]; ring
    · intro hxy
      refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 0 - a 0) / (b 0 - a 0)) * a 0 + (x 0 - a 0) / (b 0 - a 0) * b 0 = x 0
        have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp [hne]; ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 0 - a 0) / (b 0 - a 0)) * a 1 + (x 0 - a 0) / (b 0 - a 0) * b 1 = x 1
        rw [← hay, hxy]; ring
  ext x
  rw [hchar p q hpq hy1 x, hchar p' q' hpq' hy2 x, hy]

private lemma line_slope_sign {p₀ q₀ : ℝ²} (h0 : p₀ 0 ≠ q₀ 0) (h1 : p₀ 1 ≠ q₀ 1) :
    (∀ p ∈ line[ℝ, p₀, q₀], ∀ q ∈ line[ℝ, p₀, q₀], p ≠ q →
      0 < (q 1 - p 1) * (q 0 - p 0)) ∨
    (∀ p ∈ line[ℝ, p₀, q₀], ∀ q ∈ line[ℝ, p₀, q₀], p ≠ q →
      (q 1 - p 1) * (q 0 - p 0) < 0) := by
  have hprod : ∀ p ∈ line[ℝ, p₀, q₀], ∀ q ∈ line[ℝ, p₀, q₀], p ≠ q →
      ∃ c : ℝ, 0 < c ∧ (q 1 - p 1) * (q 0 - p 0) = c * ((q₀ 1 - p₀ 1) * (q₀ 0 - p₀ 0)) := by
    intro p hp q hq hpq
    obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    have ht_ne : t₂ - t₁ ≠ 0 := by
      intro heq
      have ht : t₁ = t₂ := by linarith
      rw [ht] at ht₁
      exact hpq (ht₁.symm.trans ht₂)
    have hp0 : p 0 = (1 - t₁) * p₀ 0 + t₁ * q₀ 0 := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (· 0) ht₁.symm
    have hp1 : p 1 = (1 - t₁) * p₀ 1 + t₁ * q₀ 1 := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (· 1) ht₁.symm
    have hq0 : q 0 = (1 - t₂) * p₀ 0 + t₂ * q₀ 0 := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (· 0) ht₂.symm
    have hq1 : q 1 = (1 - t₂) * p₀ 1 + t₂ * q₀ 1 := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (· 1) ht₂.symm
    refine ⟨(t₂ - t₁) ^ 2, sq_pos_of_ne_zero ht_ne, ?_⟩
    rw [hp0, hp1, hq0, hq1]; ring
  have hne : (q₀ 1 - p₀ 1) * (q₀ 0 - p₀ 0) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr h0.symm)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    intro p hp q hq hpq
    obtain ⟨c, hc, heq⟩ := hprod p hp q hq hpq
    rw [heq]; nlinarith
  · left
    intro p hp q hq hpq
    obtain ⟨c, hc, heq⟩ := hprod p hp q hq hpq
    rw [heq]; nlinarith

private lemma line_eq_of_mem_of_ne {p q a b : ℝ²} (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact ha
    · rw [Set.mem_singleton_iff.mp hx]; exact hb
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q -ᵥ p, ?_⟩
    intro x hx
    have hmem : x ∈ line[ℝ, p, q] := by
      rcases hx with hx | hx | hx | hx
      · rw [hx]; exact left_mem_affineSpan_pair ℝ p q
      · rw [hx]; exact right_mem_affineSpan_pair ℝ p q
      · rw [hx]; exact ha
      · rw [Set.mem_singleton_iff.mp hx]; exact hb
    obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    exact ⟨u, hu.symm⟩
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    intro x hx
    have hx4 : x ∈ ({p, q, a, b} : Set ℝ²) := by
      rcases hx with hx | hx
      · simp [hx]
      · simp [Set.mem_singleton_iff.mp hx]
    exact Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) hx4 hab
  exact le_antisymm hle1 hle2

private def BaseSetup (s C : ℕ) (T B U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) : Prop :=
  NonCollinearFor 5 (T : Set ℝ²) ∧ B ⊆ T ∧ 3 ≤ B.card ∧ B.card ^ 2 ≤ C * T.card ∧
  8 * B.card ≤ T.card ∧ T.card ≤ 8 * ((T \ B) \ U).card ∧
  (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
  (∀ G ⊆ B, let U0 := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (∀ l ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ l).filter (fun p => p ∉ U0)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = l) →
    T.card ^ 2 ≤ s * U0.card ^ 2) ∧
  U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧ 4 * U.card ≤ 3 * T.card ∧
  3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧ U.card * T.card ≤ 16 * s * L.card ∧
  ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
  T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
  12 * L.card ≤ U.card * (U.card - 1) ∧
  (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
  (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

def H1 : Prop :=
  ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    ¬ ∃ (U : Finset ℝ²) (L L' : Finset (AffineSubspace ℝ ℝ²)),
      BaseSetup s C T B U L ∧ L' ⊆ L ∧ 3 * T.card ^ 2 ≤ 32 * s * L'.card ∧
      ∀ l ∈ L', ∀ p ∈ l, ∀ q ∈ l, p ≠ q → 0 < (q 1 - p 1) * (q 0 - p 0)

def H2 : Prop :=
  ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    ¬ ∃ (U : Finset ℝ²) (L L' : Finset (AffineSubspace ℝ ℝ²)),
      BaseSetup s C T B U L ∧ L' ⊆ L ∧ 3 * T.card ^ 2 ≤ 32 * s * L'.card ∧
      ∀ l ∈ L', ∀ p ∈ l, ∀ q ∈ l, p ≠ q → (q 1 - p 1) * (q 0 - p 0) < 0

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 s C hs hC
  obtain ⟨N1, hN1⟩ := h1 s C hs hC
  obtain ⟨N2, hN2⟩ := h2 s C hs hC
  refine ⟨max (max (64 * C) (32 * s)) (max N1 N2), ?_⟩
  intro T B hTN hcap hBT hB3 hBC hcov hG
  rintro ⟨U, L, hUT, hdisj, h2U, h4U, h3T, hUTL, hsumL, h4sU, hT2L, h12L, hL4, hdeg⟩
  have hT64 : 64 * C ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTN
  have hT32 : 32 * s ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTN
  have hTN1 : N1 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTN
  have hTN2 : N2 ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTN
  have h8B : 8 * B.card ≤ T.card := by
    have hsq : (8 * B.card) ^ 2 ≤ T.card ^ 2 := by
      calc (8 * B.card) ^ 2 = 64 * B.card ^ 2 := by ring
        _ ≤ 64 * (C * T.card) := Nat.mul_le_mul_left 64 hBC
        _ = (64 * C) * T.card := by ring
        _ ≤ T.card * T.card := Nat.mul_le_mul_right _ hT64
        _ = T.card ^ 2 := by ring
    by_contra hlt
    have : T.card ^ 2 < (8 * B.card) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hrem : T.card ≤ 8 * ((T \ B) \ U).card := by
    have hU_sub : U ⊆ T \ B := Finset.subset_sdiff.mpr ⟨hUT, hdisj⟩
    have hc1 : (T \ B).card = T.card - B.card := card_sdiff_of_subset hBT
    have hc2 : ((T \ B) \ U).card = (T \ B).card - U.card := card_sdiff_of_subset hU_sub
    omega
  have hbase : BaseSetup s C T B U L :=
    ⟨hcap, hBT, hB3, hBC, h8B, hrem, hcov, hG, hUT, hdisj, h2U, h4U, h3T, hUTL, hsumL,
      h4sU, hT2L, h12L, hL4, hdeg⟩
  let Lvert := L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧ p 0 = q 0)
  let Lhoriz := L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧ p 1 = q 1)
  let Lpos := L.filter (fun l => ∀ p ∈ l, ∀ q ∈ l, p ≠ q → 0 < (q 1 - p 1) * (q 0 - p 0))
  let Lneg := L.filter (fun l => ∀ p ∈ l, ∀ q ∈ l, p ≠ q → (q 1 - p 1) * (q 0 - p 0) < 0)
  have hvert_card : Lvert.card ≤ U.card := by
    refine le_trans ?_ (card_image_le (f := fun p : ℝ² => p 0))
    let f : AffineSubspace ℝ ℝ² → ℝ := fun l =>
      if h : l ∈ Lvert then (mem_filter.mp h).2.choose 0 else 0
    apply card_le_card_of_injOn f
    · intro l hl
      have hl' : l ∈ Lvert := mem_coe.mp hl
      dsimp only [f]
      rw [dif_pos hl']
      exact mem_coe.mpr (mem_image.mpr ⟨(mem_filter.mp hl').2.choose,
        (mem_filter.mp hl').2.choose_spec.1, rfl⟩)
    · intro l₁ hl₁ l₂ hl₂ hfeq
      have h1' : l₁ ∈ Lvert := mem_coe.mp hl₁
      have h2' : l₂ ∈ Lvert := mem_coe.mp hl₂
      dsimp only [f] at hfeq
      rw [dif_pos h1', dif_pos h2'] at hfeq
      set p₁ := (mem_filter.mp h1').2.choose
      obtain ⟨_, q₁, _, hne1, hp1, hq1, hx1⟩ := (mem_filter.mp h1').2.choose_spec
      set p₂ := (mem_filter.mp h2').2.choose
      obtain ⟨_, q₂, _, hne2, hp2, hq2, hx2⟩ := (mem_filter.mp h2').2.choose_spec
      have hy1 : p₁ 1 ≠ q₁ 1 := fun hy => hne1 (by ext i; fin_cases i <;> assumption)
      have hy2 : p₂ 1 ≠ q₂ 1 := fun hy => hne2 (by ext i; fin_cases i <;> assumption)
      obtain ⟨⟨a₁, _, b₁, _, _, hl1_eq⟩, _⟩ := (hL4 l₁ (mem_filter.mp h1').1).1
      obtain ⟨⟨a₂, _, b₂, _, _, hl2_eq⟩, _⟩ := (hL4 l₂ (mem_filter.mp h2').1).1
      have hp1' : p₁ ∈ line[ℝ, a₁, b₁] := hl1_eq.symm ▸ hp1
      have hq1' : q₁ ∈ line[ℝ, a₁, b₁] := hl1_eq.symm ▸ hq1
      have hp2' : p₂ ∈ line[ℝ, a₂, b₂] := hl2_eq.symm ▸ hp2
      have hq2' : q₂ ∈ line[ℝ, a₂, b₂] := hl2_eq.symm ▸ hq2
      calc l₁ = line[ℝ, a₁, b₁] := hl1_eq.symm
        _ = line[ℝ, p₁, q₁] := (line_eq_of_mem_of_ne hne1 hp1' hq1').symm
        _ = line[ℝ, p₂, q₂] := vert_line_eq hy1 hy2 hx1 hx2 hfeq
        _ = line[ℝ, a₂, b₂] := line_eq_of_mem_of_ne hne2 hp2' hq2'
        _ = l₂ := hl2_eq
  have hhoriz_card : Lhoriz.card ≤ U.card := by
    refine le_trans ?_ (card_image_le (f := fun p : ℝ² => p 1))
    let f : AffineSubspace ℝ ℝ² → ℝ := fun l =>
      if h : l ∈ Lhoriz then (mem_filter.mp h).2.choose 1 else 0
    apply card_le_card_of_injOn f
    · intro l hl
      have hl' : l ∈ Lhoriz := mem_coe.mp hl
      dsimp only [f]
      rw [dif_pos hl']
      exact mem_coe.mpr (mem_image.mpr ⟨(mem_filter.mp hl').2.choose,
        (mem_filter.mp hl').2.choose_spec.1, rfl⟩)
    · intro l₁ hl₁ l₂ hl₂ hfeq
      have h1' : l₁ ∈ Lhoriz := mem_coe.mp hl₁
      have h2' : l₂ ∈ Lhoriz := mem_coe.mp hl₂
      dsimp only [f] at hfeq
      rw [dif_pos h1', dif_pos h2'] at hfeq
      set p₁ := (mem_filter.mp h1').2.choose
      obtain ⟨_, q₁, _, hne1, hp1, hq1, hy1⟩ := (mem_filter.mp h1').2.choose_spec
      set p₂ := (mem_filter.mp h2').2.choose
      obtain ⟨_, q₂, _, hne2, hp2, hq2, hy2⟩ := (mem_filter.mp h2').2.choose_spec
      have hx1 : p₁ 0 ≠ q₁ 0 := fun hx => hne1 (by ext i; fin_cases i <;> assumption)
      have hx2 : p₂ 0 ≠ q₂ 0 := fun hx => hne2 (by ext i; fin_cases i <;> assumption)
      obtain ⟨⟨a₁, _, b₁, _, _, hl1_eq⟩, _⟩ := (hL4 l₁ (mem_filter.mp h1').1).1
      obtain ⟨⟨a₂, _, b₂, _, _, hl2_eq⟩, _⟩ := (hL4 l₂ (mem_filter.mp h2').1).1
      have hp1' : p₁ ∈ line[ℝ, a₁, b₁] := hl1_eq.symm ▸ hp1
      have hq1' : q₁ ∈ line[ℝ, a₁, b₁] := hl1_eq.symm ▸ hq1
      have hp2' : p₂ ∈ line[ℝ, a₂, b₂] := hl2_eq.symm ▸ hp2
      have hq2' : q₂ ∈ line[ℝ, a₂, b₂] := hl2_eq.symm ▸ hq2
      calc l₁ = line[ℝ, a₁, b₁] := hl1_eq.symm
        _ = line[ℝ, p₁, q₁] := (line_eq_of_mem_of_ne hne1 hp1' hq1').symm
        _ = line[ℝ, p₂, q₂] := horiz_line_eq hx1 hx2 hy1 hy2 hfeq
        _ = line[ℝ, a₂, b₂] := line_eq_of_mem_of_ne hne2 hp2' hq2'
        _ = l₂ := hl2_eq
  have hL_cov : L ⊆ (Lvert ∪ Lhoriz) ∪ (Lpos ∪ Lneg) := by
    intro l hl
    obtain ⟨⟨p₀, hp₀, q₀, hq₀, hpq, hleq⟩, _⟩ := (hL4 l hl).1
    have hp₀U : p₀ ∈ U := mem_coe.mp hp₀
    have hq₀U : q₀ ∈ U := mem_coe.mp hq₀
    have hp₀l : p₀ ∈ l := hleq ▸ left_mem_affineSpan_pair ℝ p₀ q₀
    have hq₀l : q₀ ∈ l := hleq ▸ right_mem_affineSpan_pair ℝ p₀ q₀
    by_cases hx : p₀ 0 = q₀ 0
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl, p₀, hp₀U, q₀, hq₀U, hpq, hp₀l, hq₀l, hx⟩))
    · by_cases hy : p₀ 1 = q₀ 1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl, p₀, hp₀U, q₀, hq₀U, hpq, hp₀l, hq₀l, hy⟩))
      · rcases line_slope_sign hx hy with hpos | hneg
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, hleq ▸ hpos⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl, hleq ▸ hneg⟩))
  have hL_card : L.card ≤ 2 * U.card + Lpos.card + Lneg.card := by
    have h1 := card_le_card hL_cov
    have h2 := card_union_le (Lvert ∪ Lhoriz) (Lpos ∪ Lneg)
    have h3 := card_union_le Lvert Lhoriz
    have h4 := card_union_le Lpos Lneg
    omega
  have h8T_le_L : 8 * T.card ≤ L.card := by
    have h1 : 32 * s * T.card ≤ T.card ^ 2 := by
      calc 32 * s * T.card = (32 * s) * T.card := rfl
        _ ≤ T.card * T.card := Nat.mul_le_mul_right _ hT32
        _ = T.card ^ 2 := by ring
    have h2 : 32 * s * T.card ≤ 4 * s * L.card := h1.trans hT2L
    have hs_pos : 0 < 4 * s := by omega
    apply Nat.le_of_mul_le_mul_left _ hs_pos
    calc 4 * s * (8 * T.card) = 32 * s * T.card := by ring
      _ ≤ 4 * s * L.card := h2
  have hU_le_T : U.card ≤ T.card := card_le_card hUT
  have h3L : 3 * L.card ≤ 4 * (Lpos.card + Lneg.card) := by omega
  by_cases hpos_big : 3 * L.card ≤ 8 * Lpos.card
  · have hTpos : 3 * T.card ^ 2 ≤ 32 * s * Lpos.card := by
      calc 3 * T.card ^ 2 ≤ 3 * (4 * s * L.card) := Nat.mul_le_mul_left 3 hT2L
        _ = 4 * s * (3 * L.card) := by ring
        _ ≤ 4 * s * (8 * Lpos.card) := Nat.mul_le_mul_left _ hpos_big
        _ = 32 * s * Lpos.card := by ring
    exact hN1 T B hTN1 ⟨U, L, Lpos, hbase, filter_subset _ L, hTpos, fun l hl => (mem_filter.mp hl).2⟩
  · have hneg_big : 3 * L.card ≤ 8 * Lneg.card := by omega
    have hTneg : 3 * T.card ^ 2 ≤ 32 * s * Lneg.card := by
      calc 3 * T.card ^ 2 ≤ 3 * (4 * s * L.card) := Nat.mul_le_mul_left 3 hT2L
        _ = 4 * s * (3 * L.card) := by ring
        _ ≤ 4 * s * (8 * Lneg.card) := Nat.mul_le_mul_left _ hneg_big
        _ = 32 * s * Lneg.card := by ring
    exact hN2 T B hTN2 ⟨U, L, Lneg, hbase, filter_subset _ L, hTneg, fun l hl => (mem_filter.mp hl).2⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
