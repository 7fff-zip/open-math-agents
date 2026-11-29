import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3
import Mathlib

/-!
# Oblique Ordered-Quadruple Core & Single-Vertex Projective Ratio Potential (`R2.H1.R1.H1.R3.H2.R1.H2.R3.H2.R1`)

Previously we needed reciprocal affine co-weights `(u, t)` with cross-pair center constancy on an
uncolored, un-ordered non-vertical sixteen-anchor-disjoint four-point line family `A` at arbitrary
positive density `0 < η`.

This file proves unconditionally in Lean:
1. Off-anchor Turán pair-packing ceiling `12 * A.card ≤ (W \ B).card * ((W \ B).card - 1) < W.card ^ 2`,
   unconditionally discharging the entire regime `η ≥ 1 / 12`.
2. Horizontal four-point line cap `4 * Ah.card ≤ W.card`, reducing `A` to a dense strictly oblique
   subfamily `A'` (`p 0 ≠ q 0` and `p 1 ≠ q 1` for distinct collinear points).
3. Canonical strict left-to-right `x`-sorting `q₀ 0 < q₁ 0 < q₂ 0 < q₃ 0` of the four points of
   `W \ B` on each `L ∈ A'` together with permutation of the 16 distinct generating anchors in `B`.
4. Explicit coordinate formula `t(e) = (z₀ - x₀) / (y₀ - x₀)` on `e = (q₀, q₂, q₁)` eliminating the
   existential table `t : (W × W × W) → ℝ`, and lifting of `ExplicitDisjoint` and line-injectivity
   from pairwise line uniqueness.
5. Algebraic sufficiency of a single-vertex ratio potential `m : ℝ² → ℝˣ` satisfying
   `(z₀ - x₀) * u(y) = m(x) * (y₀ - z₀) * u(x)` and
   `(y₀ - x₀) * u(z) = (1 + m(x)) * (y₀ - z₀) * u(x)` for both affine-linearity of `u` and
   cross-pair center-ratio constancy.

It now suffices to prove:
- `H1`: 4-partite rainbow coloring and simultaneous `(μ / 512)` four-slot minimum-degree core
  extraction on `W × W × W × W`.
- `H2`: Single-vertex projective ratio potential extraction on a 4-colored, minimum-degree
  regularized, strictly `x`-ordered oblique 16-anchor quadruple family at `0 < μ < 1 / 12288`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical BigOperators

/-- Four-partite rainbow coloring and simultaneous four-coordinate minimum-degree core extraction
for pairwise-distinct quadruples in `W × W × W × W`. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ (W : Finset ℝ²) (Q : Finset (W × W × W × W)),
    μ * (W.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
    (∀ q ∈ Q, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) →
    ∃ R ⊆ Q, (μ / 512) * (W.card : ℝ) ^ 2 ≤ (R.card : ℝ) ∧
      (∃ χ : W → Fin 4, ∀ q ∈ R, χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3) ∧
      (∀ q ∈ R,
        (μ / 512) * (W.card : ℝ) ≤ ((R.filter (fun r => r.1 = q.1)).card : ℝ) ∧
        (μ / 512) * (W.card : ℝ) ≤ ((R.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
        (μ / 512) * (W.card : ℝ) ≤ ((R.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
        (μ / 512) * (W.card : ℝ) ≤ ((R.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ))

/-- Single-vertex projective ratio potential extraction on a 4-colored, minimum-degree regularized,
strictly `x`-ordered oblique 16-anchor quadruple core at density `0 < μ < 1 / 12288`. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ μ : ℝ, 0 < μ → μ < 1 / 12288 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * (W.card : ℝ) →
  ∀ R : Finset (W × W × W × W), μ * (W.card : ℝ) ^ 2 ≤ (R.card : ℝ) →
  (R : Set (W × W × W × W)).InjOn (fun q => line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)]) →
  (∃ χ : W → Fin 4, ∀ q ∈ R, χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3) →
  (∀ q ∈ R,
    μ * (W.card : ℝ) ≤ ((R.filter (fun r => r.1 = q.1)).card : ℝ) ∧
    μ * (W.card : ℝ) ≤ ((R.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
    μ * (W.card : ℝ) ≤ ((R.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
    μ * (W.card : ℝ) ≤ ((R.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ)) →
  (∀ q ∈ R,
    let L := line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)]
    let P : Fin 4 → ℝ² := fun i =>
      if i = 0 then (q.1 : ℝ²) else if i = 1 then (q.2.1 : ℝ²)
      else if i = 2 then (q.2.2.1 : ℝ²) else (q.2.2.2 : ℝ²)
    L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
    (q.2.1 : ℝ²) ∈ L ∧ (q.2.2.2 : ℝ²) ∈ L ∧
    (q.1 : ℝ²) 0 < (q.2.1 : ℝ²) 0 ∧ (q.2.1 : ℝ²) 0 < (q.2.2.1 : ℝ²) 0 ∧
    (q.2.2.1 : ℝ²) 0 < (q.2.2.2 : ℝ²) 0 ∧
    (∀ p ∈ W, ∀ r ∈ W, p ∈ L → r ∈ L → p ≠ r → p 1 ≠ r 1) ∧
    ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
      (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card = 16 ∧
      ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
        P i ∈ line[ℝ, g i 0, g i 1] ∧ P i ∈ line[ℝ, g i 2, g i 3]) →
  ∃ R' ⊆ R, ρ * (W.card : ℝ) ^ 2 ≤ (R'.card : ℝ) ∧
    ∃ u m : ℝ² → ℝˣ, ∀ q ∈ R',
      ((q.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) * (u (q.2.2.1 : ℝ²) : ℝ) =
        (m (q.1 : ℝ²) : ℝ) * ((q.2.2.1 : ℝ²) 0 - (q.2.1 : ℝ²) 0) * (u (q.1 : ℝ²) : ℝ) ∧
      ((q.2.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) * (u (q.2.1 : ℝ²) : ℝ) =
        (1 + (m (q.1 : ℝ²) : ℝ)) * ((q.2.2.1 : ℝ²) 0 - (q.2.1 : ℝ²) 0) * (u (q.1 : ℝ²) : ℝ)

/- ### Section 1. Off-anchor Turán pair-packing and horizontal line caps -/

lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma off_anchor_slice_eq {W B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hB : ∀ q ∈ B, q ∉ L) :
    (W \ B).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨hpW, _⟩, hpL⟩ => ⟨hpW, hpL⟩,
    fun ⟨hpW, hpL⟩ => ⟨⟨hpW, fun hpB => hB p hpB hpL⟩, hpL⟩⟩

lemma off_anchor_pair_bound {W B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ q ∈ B, q ∉ L) :
    12 * A.card ≤ (W \ B).card * ((W \ B).card - 1) := by
  let S_L : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (W \ B).filter (fun p => p ∈ L)
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S_L L).offDiag
  have hpairs_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) : (pairs L).card = 12 := by
    have h4 : (S_L L).card = 4 := by
      dsimp only [S_L]
      rw [off_anchor_slice_eq (hA4 L hL).2]
      exact OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.four_points (hA4 L hL).1
    rw [Finset.offDiag_card, h4]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hx1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hx2
    have e1 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through (hA4 L₁ hL₁).1
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through (hA4 L₂ hL₂).1
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hsub : A.biUnion pairs ⊆ (W \ B).offDiag := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hxL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩
  calc
    12 * A.card = ∑ L ∈ A, (pairs L).card := by
      rw [Finset.sum_congr rfl hpairs_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (W \ B).offDiag.card := Finset.card_le_card hsub
    _ = (W \ B).card * ((W \ B).card - 1) := by
      rw [Finset.offDiag_card]
      cases (W \ B).card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]

lemma horizontal_coord_eq {p q r : ℝ²} (hpq1 : p 1 = q 1) (hr : r ∈ line[ℝ, p, q]) :
    r 1 = p 1 := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [AffineMap.lineMap_apply_module']
  change s * (q 1 - p 1) + p 1 = p 1
  rw [hpq1]
  ring

lemma mem_horizontal_line {p q r : ℝ²} (hpq : p ≠ q) (hpq1 : p 1 = q 1) (hr1 : r 1 = p 1) :
    r ∈ line[ℝ, p, q] := by
  have hdx : q 0 - p 0 ≠ 0 := by
    intro h0
    exact hpq (r2_ext (by linarith) hpq1)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = r 0
    field_simp [hdx]
    ring
  · change (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = r 1
    rw [← hpq1, hr1]
    ring

lemma horizontal_four_line_cap {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ W.card := by
  let Ah := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let S_W : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => W.filter (fun p => p ∈ L)
  have hdisj : (Ah : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint S_W := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hLA₁, p₁, _, q₁, _, h1L, hq1L, hne1, hy1⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hLA₂, p₂, _, q₂, _, h2L, hq2L, hne2, hy2⟩ := Finset.mem_filter.mp hL₂
    have eL1 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through (hA4 L₁ hLA₁) h1L hq1L hne1
    have eL2 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through (hA4 L₂ hLA₂) h2L hq2L hne2
    apply Finset.disjoint_left.mpr
    intro r hr1 hr2
    have hrL1 : r ∈ line[ℝ, p₁, q₁] := eL1 ▸ (Finset.mem_filter.mp hr1).2
    have hrL2 : r ∈ line[ℝ, p₂, q₂] := eL2 ▸ (Finset.mem_filter.mp hr2).2
    have hrp1 : r 1 = p₁ 1 := horizontal_coord_eq hy1 hrL1
    have hrp2 : r 1 = p₂ 1 := horizontal_coord_eq hy2 hrL2
    have hp2_mem : p₂ ∈ line[ℝ, p₁, q₁] := mem_horizontal_line hne1 hy1 (hrp2.symm.trans hrp1)
    have hq2_mem : q₂ ∈ line[ℝ, p₁, q₁] :=
      mem_horizontal_line hne1 hy1 (hy2.symm.trans (hrp2.symm.trans hrp1))
    have hEq : line[ℝ, p₂, q₂] = line[ℝ, p₁, q₁] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hp2_mem hq2_mem hne2
    exact hne (eL1.symm.trans (hEq.symm.trans eL2))
  have hcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ah) : (S_W L).card = 4 :=
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.four_points (hA4 L (Finset.mem_filter.mp hL).1)
  have hsub : Ah.biUnion S_W ⊆ W := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  calc
    4 * Ah.card = ∑ L ∈ Ah, (S_W L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Ah.biUnion S_W).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := Finset.card_le_card hsub

/- ### Section 2. Canonical strict x-sorting of 4-tuples and anchor permutation -/

lemma card_four_pairwise_ne {p₁ p₂ p₃ p₄ : ℝ²}
    (h4 : ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4) :
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  have c3 (a b c : ℝ²) : ({a, b, c} : Finset ℝ²).card ≤ 3 := by
    calc
      ({a, b, c} : Finset ℝ²).card ≤ ({b, c} : Finset ℝ²).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c} : Finset ℝ²).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; have hsub : ({p₁, p₁, p₃, p₄} : Finset ℝ²) ⊆ {p₁, p₃, p₄} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have := (Finset.card_le_card hsub).trans (c3 p₁ p₃ p₄); omega
  · rintro rfl; have hsub : ({p₁, p₂, p₁, p₄} : Finset ℝ²) ⊆ {p₁, p₂, p₄} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have := (Finset.card_le_card hsub).trans (c3 p₁ p₂ p₄); omega
  · rintro rfl; have hsub : ({p₁, p₂, p₃, p₁} : Finset ℝ²) ⊆ {p₁, p₂, p₃} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have := (Finset.card_le_card hsub).trans (c3 p₁ p₂ p₃); omega
  · rintro rfl; have hsub : ({p₁, p₂, p₂, p₄} : Finset ℝ²) ⊆ {p₁, p₂, p₄} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have := (Finset.card_le_card hsub).trans (c3 p₁ p₂ p₄); omega
  · rintro rfl; have hsub : ({p₁, p₂, p₃, p₂} : Finset ℝ²) ⊆ {p₁, p₂, p₃} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have := (Finset.card_le_card hsub).trans (c3 p₁ p₂ p₃); omega
  · rintro rfl; have hsub : ({p₁, p₂, p₃, p₃} : Finset ℝ²) ⊆ {p₁, p₂, p₃} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have := (Finset.card_le_card hsub).trans (c3 p₁ p₂ p₃); omega

lemma sort_four_x {F : Finset ℝ²} (hcard : F.card = 4)
    (hne0 : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x 0 ≠ y 0) :
    ∃ q₀ q₁ q₂ q₃ : ℝ²,
      q₀ ∈ F ∧ q₁ ∈ F ∧ q₂ ∈ F ∧ q₃ ∈ F ∧
      q₀ 0 < q₁ 0 ∧ q₁ 0 < q₂ 0 ∧ q₂ 0 < q₃ 0 ∧
      ({q₀, q₁, q₂, q₃} : Finset ℝ²) = F := by
  have hneF : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₀, hq₀F, hmin0⟩ := F.exists_min_image (fun p => p 0) hneF
  let F₁ := F.erase q₀
  have hc1 : F₁.card = 3 := by rw [Finset.card_erase_of_mem hq₀F, hcard]
  obtain ⟨q₁, hq₁F₁, hmin1⟩ := F₁.exists_min_image (fun p => p 0) (Finset.card_pos.mp (by omega))
  obtain ⟨hq₁_ne0, hq₁F⟩ := Finset.mem_erase.mp hq₁F₁
  let F₂ := F₁.erase q₁
  have hc2 : F₂.card = 2 := by rw [Finset.card_erase_of_mem hq₁F₁, hc1]
  obtain ⟨q₂, hq₂F₂, hmin2⟩ := F₂.exists_min_image (fun p => p 0) (Finset.card_pos.mp (by omega))
  obtain ⟨hq₂_ne1, hq₂F₁⟩ := Finset.mem_erase.mp hq₂F₂
  obtain ⟨hq₂_ne0, hq₂F⟩ := Finset.mem_erase.mp hq₂F₁
  let F₃ := F₂.erase q₂
  have hc3 : F₃.card = 1 := by rw [Finset.card_erase_of_mem hq₂F₂, hc2]
  obtain ⟨q₃, hq₃F₃⟩ := Finset.card_pos.mp (show 0 < F₃.card by omega)
  obtain ⟨hq₃_ne2, hq₃F₂⟩ := Finset.mem_erase.mp hq₃F₃
  obtain ⟨hq₃_ne1, hq₃F₁⟩ := Finset.mem_erase.mp hq₃F₂
  obtain ⟨hq₃_ne0, hq₃F⟩ := Finset.mem_erase.mp hq₃F₁
  have hlt01 : q₀ 0 < q₁ 0 := lt_of_le_of_ne (hmin0 q₁ hq₁F) (hne0 q₀ hq₀F q₁ hq₁F hq₁_ne0.symm)
  have hlt12 : q₁ 0 < q₂ 0 := lt_of_le_of_ne (hmin1 q₂ hq₂F₁) (hne0 q₁ hq₁F q₂ hq₂F hq₂_ne1.symm)
  have hlt23 : q₂ 0 < q₃ 0 := lt_of_le_of_ne (hmin2 q₃ hq₃F₂) (hne0 q₂ hq₂F q₃ hq₃F hq₃_ne2.symm)
  have hsub : ({q₀, q₁, q₂, q₃} : Finset ℝ²) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hq_card : ({q₀, q₁, q₂, q₃} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hq₁_ne0.symm, hq₂_ne0.symm, hq₃_ne0.symm]),
      Finset.card_insert_of_notMem (by simp [hq₂_ne1.symm, hq₃_ne1.symm]),
      Finset.card_insert_of_notMem (by simp [hq₃_ne2.symm]),
      Finset.card_singleton]
  refine ⟨q₀, q₁, q₂, q₃, hq₀F, hq₁F, hq₂F, hq₃F, hlt01, hlt12, hlt23,
    Finset.eq_of_subset_of_card_le hsub (by omega)⟩

lemma barycentric_of_mem_line {x y z : ℝ²} (hxy0 : x 0 ≠ y 0) (hz : z ∈ line[ℝ, x, y]) :
    let t := (z 0 - x 0) / (y 0 - x 0)
    z = (1 - t) • x + t • y := by
  dsimp only
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module']
  have hs : s = (s * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0) := by
    field_simp [hdx]
    ring
  apply r2_ext
  · change s * (y 0 - x 0) + x 0 =
      (1 - (s * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0)) * x 0 +
        (s * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0) * y 0
    rw [← hs]
    ring
  · change s * (y 1 - x 1) + x 1 =
      (1 - (s * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0)) * x 1 +
        (s * (y 0 - x 0) + x 0 - x 0) / (y 0 - x 0) * y 1
    rw [← hs]
    ring

/- ### Section 3. Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3.H2 := by
  intro hcol hpot C η hη
  by_cases hη_ge : 1 / 12 ≤ η
  · refine ⟨1, zero_lt_one, 1, ?_⟩
    intro W B hW _ _ _ A hAcard _ hA
    exfalso
    have h12 : 12 * A.card ≤ (W \ B).card * ((W \ B).card - 1) :=
      off_anchor_pair_bound (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1⟩)
    have hWB_le : (W \ B).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
    have hlt_sq : 12 * A.card < W.card ^ 2 := by
      rcases Nat.eq_zero_or_pos (W \ B).card with h0 | hpos
      · rw [h0] at h12
        have : A.card = 0 := by omega
        rw [this]
        nlinarith
      · have hsub_lt : (W \ B).card - 1 < W.card := by omega
        have hmul_lt : (W \ B).card * ((W \ B).card - 1) < W.card * W.card := by
          calc
            (W \ B).card * ((W \ B).card - 1) ≤ W.card * ((W \ B).card - 1) :=
              Nat.mul_le_mul_right _ hWB_le
            _ < W.card * W.card := Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
        linarith [show W.card * W.card = W.card ^ 2 by ring]
    have hltR : (12 : ℝ) * (A.card : ℝ) < (W.card : ℝ) ^ 2 := by exact_mod_cast hlt_sq
    nlinarith
  · push Not at hη_ge
    let μ : ℝ := η / 1024
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    have hμ_lt : μ < 1 / 12288 := by dsimp [μ]; linarith
    obtain ⟨ρ, hρ, N₂, hH2⟩ := hpot C μ hμ_pos hμ_lt
    let N₁ : ℕ := max 1 (Nat.ceil (1 / (2 * η)) + 1)
    refine ⟨ρ, hρ, max N₂ N₁, ?_⟩
    intro W B hW h5 hBW hBC A hAcard _hdeg hA
    have hN2 : N₂ ≤ W.card := (le_max_left N₂ N₁).trans hW
    have hN1 : N₁ ≤ W.card := (le_max_right N₂ N₁).trans hW
    have hW1 : 1 ≤ W.card := (le_max_left 1 _).trans hN1
    have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW1
    -- Step 1: Discard horizontal four-point lines (≤ W.card / 4).
    let Ah := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
    let A' := A.filter (fun L => ¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
    have hA_split : A.card = Ah.card + A'.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hAh_cap : 4 * Ah.card ≤ W.card :=
      horizontal_four_line_cap (fun L hL => (hA L hL).1)
    have hAhR : (4 : ℝ) * (Ah.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hAh_cap
    have hceil : 1 / (2 * η) ≤ (W.card : ℝ) := by
      have hc1 : 1 / (2 * η) ≤ (Nat.ceil (1 / (2 * η)) : ℝ) := Nat.le_ceil _
      have hc2 : Nat.ceil (1 / (2 * η)) ≤ W.card :=
        (Nat.le_succ _).trans ((le_max_right 1 _).trans hN1)
      exact hc1.trans (by exact_mod_cast hc2)
    have h1le : 1 ≤ 2 * η * (W.card : ℝ) := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * η)).mp hceil
      linarith
    have hA'_card : (η / 2) * (W.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by
      have hspR : (A.card : ℝ) = (Ah.card : ℝ) + (A'.card : ℝ) := by exact_mod_cast hA_split
      have hW4 : (W.card : ℝ) / 4 ≤ (η / 2) * (W.card : ℝ) ^ 2 := by nlinarith
      linarith
    -- Step 2: Canonical x-sorted quadruple extraction on each L ∈ A'.
    have hex_quad : ∀ L ∈ A', ∃ q : W × W × W × W,
        let P : Fin 4 → ℝ² := fun i =>
          if i = 0 then (q.1 : ℝ²) else if i = 1 then (q.2.1 : ℝ²)
          else if i = 2 then (q.2.2.1 : ℝ²) else (q.2.2.2 : ℝ²)
        line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)] = L ∧
        (q.2.1 : ℝ²) ∈ L ∧ (q.2.2.2 : ℝ²) ∈ L ∧
        (q.1 : ℝ²) 0 < (q.2.1 : ℝ²) 0 ∧ (q.2.1 : ℝ²) 0 < (q.2.2.1 : ℝ²) 0 ∧
        (q.2.2.1 : ℝ²) 0 < (q.2.2.2 : ℝ²) 0 ∧
        (∀ p ∈ W, ∀ r ∈ W, p ∈ L → r ∈ L → p ≠ r → p 1 ≠ r 1) ∧
        ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
          (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card = 16 ∧
          ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
            P i ∈ line[ℝ, g i 0, g i 1] ∧ P i ∈ line[ℝ, g i 2, g i 3] := by
      intro L hLA'
      obtain ⟨hLA, hnh⟩ := Finset.mem_filter.mp hLA'
      obtain ⟨hL4, hLB, hnv, p₁, hp₁WB, p₂, hp₂WB, p₃, hp₃WB, p₄, hp₄WB,
        h4card, hp₁L, hp₂L, hp₃L, hp₄L,
        a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄,
        hancB, h16, hl1, hm1a, hm1c, hl2, hm2a, hm2c, hl3, hm3a, hm3c, hl4, hm4a, hm4c⟩ := hA L hLA
      let F : Finset ℝ² := {p₁, p₂, p₃, p₄}
      have hFW : F ⊆ W := by
        intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hp₁WB).1
        · exact (Finset.mem_sdiff.mp hp₂WB).1
        · exact (Finset.mem_sdiff.mp hp₃WB).1
        · exact (Finset.mem_sdiff.mp hp₄WB).1
      have hFL : ∀ x ∈ F, x ∈ L := by
        intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hne0 : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x 0 ≠ y 0 := by
        intro x hx y hy hxy hx0
        exact hnv ⟨x, hFW hx, y, hFW hy, hFL x hx, hFL y hy, hxy, hx0⟩
      obtain ⟨q₀, q₁, q₂, q₃, hq₀F, hq₁F, hq₂F, hq₃F, h01, h12, h23, hFeq⟩ :=
        sort_four_x h4card hne0
      obtain ⟨hne12, hne13, hne14, hne23, hne24, hne34⟩ := card_four_pairwise_ne h4card
      let q : W × W × W × W :=
        (⟨q₀, hFW hq₀F⟩, ⟨q₁, hFW hq₁F⟩, ⟨q₂, hFW hq₂F⟩, ⟨q₃, hFW hq₃F⟩)
      let row : ℝ² → Fin 4 → ℝ² := fun x j =>
        if x = p₁ then (if j = 0 then a₁ else if j = 1 then b₁ else if j = 2 then c₁ else d₁)
        else if x = p₂ then (if j = 0 then a₂ else if j = 1 then b₂ else if j = 2 then c₂ else d₂)
        else if x = p₃ then (if j = 0 then a₃ else if j = 1 then b₃ else if j = 2 then c₃ else d₃)
        else (if j = 0 then a₄ else if j = 1 then b₄ else if j = 2 then c₄ else d₄)
      let P : Fin 4 → ℝ² := fun i =>
        if i = 0 then q₀ else if i = 1 then q₁ else if i = 2 then q₂ else q₃
      let g : Fin 4 → Fin 4 → ℝ² := fun i j => row (P i) j
      have hrow_spec (x : ℝ²) (hxF : x ∈ F) :
          (∀ j, row x j ∈ B) ∧ line[ℝ, row x 0, row x 1] ≠ line[ℝ, row x 2, row x 3] ∧
          x ∈ line[ℝ, row x 0, row x 1] ∧ x ∈ line[ℝ, row x 2, row x 3] := by
        have hmem16 (u : ℝ²) (hu : u ∈ ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂,
            a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²)) : u ∈ B := hancB hu
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl | rfl
        · refine ⟨fun j => ?_, ?_, ?_, ?_⟩
          · fin_cases j <;> dsimp [row] <;> simp <;> apply hmem16 <;> simp
          · dsimp [row]; simp [hl1]
          · dsimp [row]; simp [hm1a]
          · dsimp [row]; simp [hm1c]
        · refine ⟨fun j => ?_, ?_, ?_, ?_⟩
          · fin_cases j <;> dsimp [row] <;> simp [hne12.symm] <;> apply hmem16 <;> simp
          · dsimp [row]; simp [hne12.symm, hl2]
          · dsimp [row]; simp [hne12.symm, hm2a]
          · dsimp [row]; simp [hne12.symm, hm2c]
        · refine ⟨fun j => ?_, ?_, ?_, ?_⟩
          · fin_cases j <;> dsimp [row] <;> simp [hne13.symm, hne23.symm] <;> apply hmem16 <;> simp
          · dsimp [row]; simp [hne13.symm, hne23.symm, hl3]
          · dsimp [row]; simp [hne13.symm, hne23.symm, hm3a]
          · dsimp [row]; simp [hne13.symm, hne23.symm, hm3c]
        · refine ⟨fun j => ?_, ?_, ?_, ?_⟩
          · fin_cases j <;> dsimp [row] <;> simp [hne14.symm, hne24.symm, hne34.symm] <;> apply hmem16 <;> simp
          · dsimp [row]; simp [hne14.symm, hne24.symm, hne34.symm, hl4]
          · dsimp [row]; simp [hne14.symm, hne24.symm, hne34.symm, hm4a]
          · dsimp [row]; simp [hne14.symm, hne24.symm, hne34.symm, hm4c]
      have hPF (i : Fin 4) : P i ∈ F := by
        rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · exact hq₀F
        · exact hq₁F
        · exact hq₂F
        · exact hq₃F
      have hFP (x : ℝ²) (hx : x ∈ F) : ∃ i : Fin 4, P i = x := by
        have hx' : x ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := hFeq.symm ▸ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      have himg_card : (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card = 16 := by
        have hle : (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card ≤ 16 :=
          Finset.card_image_le.trans (by decide)
        have hsub16 : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂,
            a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆
            Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2) := by
          obtain ⟨i1, hi1⟩ := hFP p₁ (by simp [F])
          obtain ⟨i2, hi2⟩ := hFP p₂ (by simp [F])
          obtain ⟨i3, hi3⟩ := hFP p₃ (by simp [F])
          obtain ⟨i4, hi4⟩ := hFP p₄ (by simp [F])
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨(i1, 0), Finset.mem_univ _, by dsimp [g, row]; simp [hi1]⟩
          · exact Finset.mem_image.mpr ⟨(i1, 1), Finset.mem_univ _, by dsimp [g, row]; simp [hi1]⟩
          · exact Finset.mem_image.mpr ⟨(i1, 2), Finset.mem_univ _, by dsimp [g, row]; simp [hi1]⟩
          · exact Finset.mem_image.mpr ⟨(i1, 3), Finset.mem_univ _, by dsimp [g, row]; simp [hi1]⟩
          · exact Finset.mem_image.mpr ⟨(i2, 0), Finset.mem_univ _, by dsimp [g, row]; simp [hi2, hne12.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i2, 1), Finset.mem_univ _, by dsimp [g, row]; simp [hi2, hne12.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i2, 2), Finset.mem_univ _, by dsimp [g, row]; simp [hi2, hne12.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i2, 3), Finset.mem_univ _, by dsimp [g, row]; simp [hi2, hne12.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i3, 0), Finset.mem_univ _, by dsimp [g, row]; simp [hi3, hne13.symm, hne23.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i3, 1), Finset.mem_univ _, by dsimp [g, row]; simp [hi3, hne13.symm, hne23.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i3, 2), Finset.mem_univ _, by dsimp [g, row]; simp [hi3, hne13.symm, hne23.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i3, 3), Finset.mem_univ _, by dsimp [g, row]; simp [hi3, hne13.symm, hne23.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i4, 0), Finset.mem_univ _, by dsimp [g, row]; simp [hi4, hne14.symm, hne24.symm, hne34.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i4, 1), Finset.mem_univ _, by dsimp [g, row]; simp [hi4, hne14.symm, hne24.symm, hne34.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i4, 2), Finset.mem_univ _, by dsimp [g, row]; simp [hi4, hne14.symm, hne24.symm, hne34.symm]⟩
          · exact Finset.mem_image.mpr ⟨(i4, 3), Finset.mem_univ _, by dsimp [g, row]; simp [hi4, hne14.symm, hne24.symm, hne34.symm]⟩
        have hge : 16 ≤ (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card :=
          h16 ▸ Finset.card_le_card hsub16
        omega
      have hq02_ne : q₀ ≠ q₂ := fun h => (lt_trans h01 h12).ne (congrArg (fun p => p 0) h)
      have hline_eq : line[ℝ, q₀, q₂] = L :=
        OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through hL4 (hFL q₀ hq₀F) (hFL q₂ hq₂F) hq02_ne
      refine ⟨q, hline_eq, hFL q₁ hq₁F, hFL q₃ hq₃F, h01, h12, h23,
        fun p hp r hr hpL hrL hpr hpr1 => hnh ⟨p, hp, r, hr, hpL, hrL, hpr, hpr1⟩,
        g, fun i j => (hrow_spec (P i) (hPF i)).1 j, himg_card,
        fun i => (hrow_spec (P i) (hPF i)).2⟩
    -- Build Q := A'.attach.image choose
    let pick : {L // L ∈ A'} → W × W × W × W := fun x => (hex_quad x.1 x.2).choose
    have hpick_inj : Function.Injective pick := by
      intro x y hxy
      apply Subtype.ext
      have hx := (hex_quad x.1 x.2).choose_spec.1
      have hy := (hex_quad y.1 y.2).choose_spec.1
      change line[ℝ, ((pick x).1 : ℝ²), ((pick x).2.2.1 : ℝ²)] = x.1 at hx
      change line[ℝ, ((pick y).1 : ℝ²), ((pick y).2.2.1 : ℝ²)] = y.1 at hy
      rw [← hx, ← hy, hxy]
    let Q : Finset (W × W × W × W) := A'.attach.image pick
    have hQ_card : Q.card = A'.card := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
    have hQ_dense : (η / 2) * (W.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      rwa [hQ_card]
    have hQ_spec : ∀ q ∈ Q, ∃ L ∈ A',
        let P : Fin 4 → ℝ² := fun i =>
          if i = 0 then (q.1 : ℝ²) else if i = 1 then (q.2.1 : ℝ²)
          else if i = 2 then (q.2.2.1 : ℝ²) else (q.2.2.2 : ℝ²)
        line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)] = L ∧
        (q.2.1 : ℝ²) ∈ L ∧ (q.2.2.2 : ℝ²) ∈ L ∧
        (q.1 : ℝ²) 0 < (q.2.1 : ℝ²) 0 ∧ (q.2.1 : ℝ²) 0 < (q.2.2.1 : ℝ²) 0 ∧
        (q.2.2.1 : ℝ²) 0 < (q.2.2.2 : ℝ²) 0 ∧
        (∀ p ∈ W, ∀ r ∈ W, p ∈ L → r ∈ L → p ≠ r → p 1 ≠ r 1) ∧
        ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
          (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card = 16 ∧
          ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
            P i ∈ line[ℝ, g i 0, g i 1] ∧ P i ∈ line[ℝ, g i 2, g i 3] := by
      intro q hq
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨x.1, x.2, (hex_quad x.1 x.2).choose_spec⟩
    have hQ_inj : (Q : Set (W × W × W × W)).InjOn
        (fun q => line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)]) := by
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
      have hx₁ := (hex_quad x₁.1 x₁.2).choose_spec.1
      have hx₂ := (hex_quad x₂.1 x₂.2).choose_spec.1
      change line[ℝ, ((pick x₁).1 : ℝ²), ((pick x₁).2.2.1 : ℝ²)] = x₁.1 at hx₁
      change line[ℝ, ((pick x₂).1 : ℝ²), ((pick x₂).2.2.1 : ℝ²)] = x₂.1 at hx₂
      have hsub_eq : x₁ = x₂ := Subtype.ext (hx₁.symm.trans (heq.trans hx₂))
      rw [hsub_eq]
    have hQ_dist : ∀ q ∈ Q, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
      intro q hq
      obtain ⟨_, _, _, _, _, h01, h12, h23, _⟩ := hQ_spec q hq
      have ne_of_lt {a b : W} (hlt : (a : ℝ²) 0 < (b : ℝ²) 0) : a ≠ b :=
        fun h => hlt.ne (congrArg (fun u : W => (u : ℝ²) 0) h)
      exact ⟨ne_of_lt h01, ne_of_lt (lt_trans h01 h12),
        ne_of_lt (lt_trans (lt_trans h01 h12) h23),
        ne_of_lt h12, ne_of_lt (lt_trans h12 h23), ne_of_lt h23⟩
    -- Step 3: Apply H1 (rainbow 4-coloring + minimum-degree core) and H2 (single-vertex potential).
    obtain ⟨R, hRQ, hR_card, hR_col, hR_deg⟩ :=
      hcol (η / 2) (by linarith) W Q hQ_dense hQ_dist
    have hμ_eq : (η / 2) / 512 = μ := by dsimp [μ]; ring
    rw [hμ_eq] at hR_card hR_deg
    have hR_inj : (R : Set (W × W × W × W)).InjOn
        (fun q => line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)]) :=
      hQ_inj.mono (Finset.coe_subset.mpr hRQ)
    have hR_geom : ∀ q ∈ R,
        let L := line[ℝ, (q.1 : ℝ²), (q.2.2.1 : ℝ²)]
        let P : Fin 4 → ℝ² := fun i =>
          if i = 0 then (q.1 : ℝ²) else if i = 1 then (q.2.1 : ℝ²)
          else if i = 2 then (q.2.2.1 : ℝ²) else (q.2.2.2 : ℝ²)
        L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        (q.2.1 : ℝ²) ∈ L ∧ (q.2.2.2 : ℝ²) ∈ L ∧
        (q.1 : ℝ²) 0 < (q.2.1 : ℝ²) 0 ∧ (q.2.1 : ℝ²) 0 < (q.2.2.1 : ℝ²) 0 ∧
        (q.2.2.1 : ℝ²) 0 < (q.2.2.2 : ℝ²) 0 ∧
        (∀ p ∈ W, ∀ r ∈ W, p ∈ L → r ∈ L → p ≠ r → p 1 ≠ r 1) ∧
        ∃ g : Fin 4 → Fin 4 → ℝ², (∀ i j, g i j ∈ B) ∧
          (Finset.univ.image (fun p : Fin 4 × Fin 4 => g p.1 p.2)).card = 16 ∧
          ∀ i : Fin 4, line[ℝ, g i 0, g i 1] ≠ line[ℝ, g i 2, g i 3] ∧
            P i ∈ line[ℝ, g i 0, g i 1] ∧ P i ∈ line[ℝ, g i 2, g i 3] := by
      intro q hqR
      obtain ⟨L, hLA', hLeq, hq1L, hq3L, h01, h12, h23, hobl, g, hg⟩ := hQ_spec q (hRQ hqR)
      have hLA := (Finset.mem_filter.mp hLA').1
      dsimp only
      rw [hLeq]
      exact ⟨(hA L hLA).1, (hA L hLA).2.1, hq1L, hq3L, h01, h12, h23, hobl, g, hg⟩
    obtain ⟨R', hR'R, hR'_card, u, m, hm_eq⟩ :=
      hH2 W B hN2 h5 hBW hBC R hR_card hR_inj hR_col hR_deg hR_geom
    have hR'Q : R' ⊆ Q := hR'R.trans hRQ
    -- Step 4: Project R' to interior triples T = {(q.1, q.2.2.1, q.2.1) | q ∈ R'} and verify ExplicitDisjoint & co-weights.
    let proj : W × W × W × W → W × W × W := fun q => (q.1, q.2.2.1, q.2.1)
    have hproj_inj_R' : (R' : Set (W × W × W × W)).InjOn proj := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only [proj] at heq
      rcases Prod.mk.inj heq with ⟨hx, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hy, _⟩
      exact hR_inj (Finset.mem_coe.mpr (hR'R (Finset.mem_coe.mp hq₁)))
        (Finset.mem_coe.mpr (hR'R (Finset.mem_coe.mp hq₂))) (by dsimp only; rw [hx, hy])
    let T : Finset (W × W × W) := R'.image proj
    have hT_card_eq : T.card = R'.card := Finset.card_image_of_injOn hproj_inj_R'
    have hT_dense : ρ * (W.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by rwa [hT_card_eq]
    have hT_ED : ExplicitDisjoint T := by
      refine ⟨?_, ?_, ?_⟩
      · intro x₁ y z x₂ h1 h2
        obtain ⟨q₁, hq₁, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨q₂, hq₂, he2⟩ := Finset.mem_image.mp h2
        dsimp only [proj] at he1 he2
        rcases Prod.mk.inj he1 with ⟨hx1, h1'⟩
        rcases Prod.mk.inj h1' with ⟨hy1, hz1⟩
        rcases Prod.mk.inj he2 with ⟨hx2, h2'⟩
        rcases Prod.mk.inj h2' with ⟨hy2, hz2⟩
        obtain ⟨L₁, hL₁A', hL₁eq, hz1L, _, _, h12_1, _⟩ := hQ_spec q₁ (hR'Q hq₁)
        obtain ⟨L₂, hL₂A', hL₂eq, hz2L, _⟩ := hQ_spec q₂ (hR'Q hq₂)
        have hzy_ne : (z : ℝ²) ≠ (y : ℝ²) := by
          rw [← hz1, ← hy1]; exact fun h => h12_1.ne (congrArg (fun p => p 0) h)
        have e1 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through
          (hA L₁ (Finset.mem_filter.mp hL₁A').1).1
          (hz1 ▸ hz1L) (hy1 ▸ hL₁eq ▸ right_mem_affineSpan_pair ℝ _ _) hzy_ne
        have e2 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through
          (hA L₂ (Finset.mem_filter.mp hL₂A').1).1
          (hz2 ▸ hz2L) (hy2 ▸ hL₂eq ▸ right_mem_affineSpan_pair ℝ _ _) hzy_ne
        have hqq : q₁ = q₂ := hR_inj (Finset.mem_coe.mpr (hR'R hq₁))
          (Finset.mem_coe.mpr (hR'R hq₂)) (by dsimp only; exact hL₁eq.trans (e1.symm.trans (e2.trans hL₂eq.symm)))
        exact hx1.symm.trans ((congrArg Prod.fst hqq).trans hx2)
      · intro x y₁ z y₂ h1 h2
        obtain ⟨q₁, hq₁, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨q₂, hq₂, he2⟩ := Finset.mem_image.mp h2
        dsimp only [proj] at he1 he2
        rcases Prod.mk.inj he1 with ⟨hx1, h1'⟩
        rcases Prod.mk.inj h1' with ⟨hy1, hz1⟩
        rcases Prod.mk.inj he2 with ⟨hx2, h2'⟩
        rcases Prod.mk.inj h2' with ⟨hy2, hz2⟩
        obtain ⟨L₁, hL₁A', hL₁eq, hz1L, _, h01_1, _⟩ := hQ_spec q₁ (hR'Q hq₁)
        obtain ⟨L₂, hL₂A', hL₂eq, hz2L, _⟩ := hQ_spec q₂ (hR'Q hq₂)
        have hxz_ne : (x : ℝ²) ≠ (z : ℝ²) := by
          rw [← hx1, ← hz1]; exact fun h => h01_1.ne (congrArg (fun p => p 0) h)
        have e1 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through
          (hA L₁ (Finset.mem_filter.mp hL₁A').1).1
          (hx1 ▸ hL₁eq ▸ left_mem_affineSpan_pair ℝ _ _) (hz1 ▸ hz1L) hxz_ne
        have e2 := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.line_through
          (hA L₂ (Finset.mem_filter.mp hL₂A').1).1
          (hx2 ▸ hL₂eq ▸ left_mem_affineSpan_pair ℝ _ _) (hz2 ▸ hz2L) hxz_ne
        have hqq : q₁ = q₂ := hR_inj (Finset.mem_coe.mpr (hR'R hq₁))
          (Finset.mem_coe.mpr (hR'R hq₂)) (by dsimp only; exact hL₁eq.trans (e1.symm.trans (e2.trans hL₂eq.symm)))
        exact hy1.symm.trans ((congrArg (fun q => q.2.2.1) hqq).trans hy2)
      · intro x y z₁ z₂ h1 h2
        obtain ⟨q₁, hq₁, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨q₂, hq₂, he2⟩ := Finset.mem_image.mp h2
        dsimp only [proj] at he1 he2
        rcases Prod.mk.inj he1 with ⟨hx1, h1'⟩
        rcases Prod.mk.inj h1' with ⟨hy1, hz1⟩
        rcases Prod.mk.inj he2 with ⟨hx2, h2'⟩
        rcases Prod.mk.inj h2' with ⟨hy2, hz2⟩
        have hqq : q₁ = q₂ := hR_inj (Finset.mem_coe.mpr (hR'R hq₁))
          (Finset.mem_coe.mpr (hR'R hq₂)) (by dsimp only; rw [hx1, hy1, hx2, hy2])
        exact hz1.symm.trans ((congrArg (fun q => q.2.1) hqq).trans hz2)
    have hT_inj : (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
      intro e₁ he₁ e₂ he₂ hline
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      have hqq : q₁ = q₂ := hR_inj (Finset.mem_coe.mpr (hR'R hq₁))
        (Finset.mem_coe.mpr (hR'R hq₂)) hline
      rw [hqq]
    have hT_mem : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h01, h02, _, h12, _, _⟩ := hQ_dist q (hR'Q hq)
      obtain ⟨L, hLA', hLeq, _⟩ := hQ_spec q (hR'Q hq)
      exact ⟨h02, h01, h12.symm, hLeq ▸ (Finset.mem_filter.mp hLA').1⟩
    let t : (W × W × W) → ℝ := fun e =>
      ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0)
    refine ⟨T, hT_ED, hT_dense, hT_inj, hT_mem, u, t, ?_, ?_⟩
    · intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨L, _, hLeq, hq1L, _, h01, h12, _⟩ := hQ_spec q (hR'Q hq)
      have h02 : (q.1 : ℝ²) 0 < (q.2.2.1 : ℝ²) 0 := lt_trans h01 h12
      have hdx : (q.2.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr h02.ne'
      have haff_pt : (q.2.1 : ℝ²) = (1 - t (proj q)) • (q.1 : ℝ²) + t (proj q) • (q.2.2.1 : ℝ²) :=
        barycentric_of_mem_line h02.ne (hLeq ▸ hq1L)
      obtain ⟨heq_y, heq_z⟩ := hm_eq q hq
      refine ⟨haff_pt, ?_⟩
      apply mul_left_cancel₀ hdx
      dsimp only [t, proj]
      have rhs_simp : ((q.2.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) *
          ((1 - ((q.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) / ((q.2.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0)) * (u (q.1 : ℝ²) : ℝ) +
            ((q.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) / ((q.2.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) * (u (q.2.2.1 : ℝ²) : ℝ)) =
          ((q.2.2.1 : ℝ²) 0 - (q.2.1 : ℝ²) 0) * (u (q.1 : ℝ²) : ℝ) +
            ((q.2.1 : ℝ²) 0 - (q.1 : ℝ²) 0) * (u (q.2.2.1 : ℝ²) : ℝ) := by
        field_simp [hdx]
        ring
      rw [rhs_simp, heq_y, heq_z]
      ring
    · intro e₁ he₁ e₂ he₂ hfst
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp he₂
      obtain ⟨_, _, _, _, _, h01_1, h12_1, _⟩ := hQ_spec q₁ (hR'Q hq₁)
      obtain ⟨_, _, _, _, _, h01_2, h12_2, _⟩ := hQ_spec q₂ (hR'Q hq₂)
      have hdx1 : (q₁.2.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0 ≠ 0 :=
        sub_ne_zero.mpr (lt_trans h01_1 h12_1).ne'
      have hdx2 : (q₂.2.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0 ≠ 0 :=
        sub_ne_zero.mpr (lt_trans h01_2 h12_2).ne'
      obtain ⟨heq_y1, heq_z1⟩ := hm_eq q₁ hq₁
      obtain ⟨heq_y2, heq_z2⟩ := hm_eq q₂ hq₂
      have hx0 : (q₁.1 : ℝ²) = (q₂.1 : ℝ²) := congrArg (fun x : W => (x : ℝ²)) hfst
      apply mul_left_cancel₀ (mul_ne_zero hdx1 hdx2)
      dsimp only [t, proj]
      have lhs_simp : (((q₁.2.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0) * ((q₂.2.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0)) *
          (((q₁.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0) / ((q₁.2.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0) *
            (u (q₁.2.2.1 : ℝ²) : ℝ) * (u (q₂.2.1 : ℝ²) : ℝ)) =
          (((q₁.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0) * (u (q₁.2.2.1 : ℝ²) : ℝ)) *
            (((q₂.2.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0) * (u (q₂.2.1 : ℝ²) : ℝ)) := by
        field_simp [hdx1]
      have rhs_simp : (((q₁.2.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0) * ((q₂.2.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0)) *
          (((q₂.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0) / ((q₂.2.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0) *
            (u (q₂.2.2.1 : ℝ²) : ℝ) * (u (q₁.2.1 : ℝ²) : ℝ)) =
          (((q₂.2.1 : ℝ²) 0 - (q₂.1 : ℝ²) 0) * (u (q₂.2.2.1 : ℝ²) : ℝ)) *
            (((q₁.2.2.1 : ℝ²) 0 - (q₁.1 : ℝ²) 0) * (u (q₁.2.1 : ℝ²) : ℝ)) := by
        field_simp [hdx2]
      rw [lhs_simp, rhs_simp, heq_y1, heq_z2, heq_y2, heq_z1, hx0]
      ring

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1
