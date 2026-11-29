import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R7.H2.R1.H2.R3 of step Erdos101.erdos_101.R7.H2.R1.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/12 Pair-Packing Closure, Four-Direction Oblique Pruning, and Complete-4-Line Core Peeling

Reduces `Erdos101.erdos_101.R7.H2.R1.H2` (canonical `(∞, 0, 1, λ)` four-direction sparsity with
pinched `[3, 4]`-fibers) by proving unconditionally:

1. **Sharp universal `1 / 12` pair-packing closure (`four_line_pair_packing`)**: each four-point
   line of `W` contributes `12` ordered distinct pairs in `W.offDiag`, and distinct lines have
   disjoint ordered-pair sets, yielding `12 * |L_4(W)| ≤ |W| * (|W| - 1)`. This unconditionally
   closes every density `1 / 12 ≤ η` with `N = 1`.
2. **Unified four-direction parallel line cap (`parallel_four_lines_card_le`)**: for any nonzero
   linear form `a * x + b * y`, all four-point lines of `W` lying on level sets `a * x + b * y = c`
   have pairwise disjoint 4-point traces in `W`, capping their count by `|W| / 4` per direction
   (hence at most `|W|` lines across all four canonical directions `(∞, 0, 1, λ)`).
3. **Strict 1-point transversality (`oblique_meets_level_le_one`)**: every surviving oblique
   four-point line intersects every vertical, horizontal, slope-`1`, and slope-`λ` line in at most
   one point of `W`.

For `0 < η < 1 / 12` (`ρ = η / 4`), this splits the remaining sub-`1/12` regime into:
- `H1`: iterative complete-4-line minimum-degree hypergraph core peeling (`3 * ρ ↦ 2 * ρ`),
  extracting `(W', L')` with every `L ∈ L'` retaining all 4 points inside `W'`,
  `24 * ρ * |W|^2 ≤ |W'|^2`, `(2 * ρ) * |W|^2 ≤ |L'|`, and `deg_{L'}(p) ≥ ρ * |W|` for every
  `p ∈ W'`;
- `H2`: sparsity of strictly minimum-degree oblique complete-4-line cores `(W', L')` transverse to
  four canonical `(∞, 0, 1, λ)` pinched `[3, 4]`-fiber pencils.
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Iterative complete-4-line minimum-degree core peeling: from a `NonCollinearFor 5` point set
`W ⊆ ℝ²` and a finite family `L` of four-point lines of `W` with `(3 * ρ) * |W|^2 ≤ |L|`
(`0 < ρ ≤ 1 / 12`), extract `W' ⊆ W` and `L' ⊆ L` such that every `l ∈ L'` remains a four-point
line of `W'`, `(2 * ρ) * |W|^2 ≤ |L'|`, `(24 * ρ) * |W|^2 ≤ |W'|^2`, and every point `p ∈ W'`
lies on at least `ρ * |W|` lines of `L'`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 12 →
    ∀ (W : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      NonCollinearFor 5 (W : Set ℝ²) →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      (3 * ρ) * (W.card : ℝ) ^ 2 ≤ (L.card : ℝ) →
      ∃ (W' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        W' ⊆ W ∧ L' ⊆ L ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²)) ∧
        (2 * ρ) * (W.card : ℝ) ^ 2 ≤ (L'.card : ℝ) ∧
        (24 * ρ) * (W.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 ∧
        (∀ p ∈ W', ρ * (W.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ))

/-- Sparsity of strictly minimum-degree oblique complete-4-line cores `(W', L')` inside a canonical
`(∞, 0, 1, λ)` four-direction pinched `[3, 4]`-fiber configuration `(W, lam, Cx, Cy, Cd, Cl)` for
`0 < ρ ≤ 1 / 12`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 12 → ∃ N : ℕ,
    ∀ (W W' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)) (lam : ℝ),
      N ≤ W.card → W' ⊆ W → NonCollinearFor 5 (W : Set ℝ²) →
      lam ≠ 0 → lam ≠ 1 →
      ∀ Cx Cy Cd Cl : Finset ℝ,
        (4 * ρ) * (W.card : ℝ) ≤ Cx.card → 3 * Cx.card ≤ W.card →
        (4 * ρ) * (W.card : ℝ) ≤ Cy.card → 3 * Cy.card ≤ W.card →
        (4 * ρ) * (W.card : ℝ) ≤ Cd.card → 3 * Cd.card ≤ W.card →
        (4 * ρ) * (W.card : ℝ) ≤ Cl.card → 3 * Cl.card ≤ W.card →
        (∀ c ∈ Cx, 3 ≤ (W.filter (fun q => q 0 = c)).card ∧
          (W.filter (fun q => q 0 = c)).card ≤ 4) →
        (∀ c ∈ Cy, 3 ≤ (W.filter (fun q => q 1 = c)).card ∧
          (W.filter (fun q => q 1 = c)).card ≤ 4) →
        (∀ c ∈ Cd, 3 ≤ (W.filter (fun q => q 1 - q 0 = c)).card ∧
          (W.filter (fun q => q 1 - q 0 = c)).card ≤ 4) →
        (∀ c ∈ Cl, 3 ≤ (W.filter (fun q => q 1 - lam * q 0 = c)).card ∧
          (W.filter (fun q => q 1 - lam * q 0 = c)).card ≤ 4) →
        (24 * ρ) * (W.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 →
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²)) →
        (∀ l ∈ L', ∀ c : ℝ,
          (W.filter (fun q => q ∈ l ∧ q 0 = c)).card ≤ 1 ∧
          (W.filter (fun q => q ∈ l ∧ q 1 = c)).card ≤ 1 ∧
          (W.filter (fun q => q ∈ l ∧ q 1 - q 0 = c)).card ≤ 1 ∧
          (W.filter (fun q => q ∈ l ∧ q 1 - lam * q 0 = c)).card ≤ 1) →
        (∀ p ∈ W', ρ * (W.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) →
        (L'.card : ℝ) < (2 * ρ) * (W.card : ℝ) ^ 2

/-- Ordered-pair packing for four-point lines: `12 * |L| ≤ |W| * (|W| - 1)`. -/
theorem four_line_pair_packing {W : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    12 * L.card ≤ W.card * (W.card - 1) := by
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (W.filter (fun q => q ∈ l)).offDiag
  have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro l1 hl1 l2 hl2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := OMA.R_Erdos101_erdos_101_R7.line_through (hL l1 hl1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R7.line_through (hL l2 hl2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hsub : L.biUnion P ⊆ W.offDiag := by
    intro pq hpq
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hcardP : ∀ l ∈ L, (P l).card = 12 := by
    intro l hl
    have h4 := OMA.R_Erdos101_erdos_101_R7.four_points (hL l hl)
    simp only [P, Finset.offDiag_card, h4]
  have hoff : W.offDiag.card = W.card * (W.card - 1) := by
    rw [Finset.offDiag_card]
    cases hW : W.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (P l).card := Finset.sum_congr rfl fun l hl => (hcardP l hl).symm
    _ = (L.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = W.card * (W.card - 1) := hoff

lemma mem_line_of_collinear_triple {p q r : ℝ²} (hpq : p ≠ q)
    (hcol : Collinear ℝ ({p, q, r} : Set ℝ²)) : r ∈ line[ℝ, p, q] := by
  rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨tq, htq⟩ := hv q (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨tr, htr⟩ := hv r
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have htq0 : tq ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_vadd] at htq
    exact hpq htq.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨tr / tq, ?_⟩
  rw [AffineMap.lineMap_apply, htq, htr, vadd_vsub, smul_smul, div_mul_cancel₀ _ htq0]

/-- Distinct four-point lines lying on level lines of the same nonzero linear form
`a * x + b * y` have pairwise disjoint intersections with `W`. -/
lemma linear_parallel_disjoint {W : Finset ℝ²} {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    {l1 l2 : AffineSubspace ℝ ℝ²}
    (hl1 : l1 ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hl2 : l2 ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hne : l1 ≠ l2)
    {c1 c2 : ℝ}
    (hc1 : ∀ r ∈ l1, a * r 0 + b * r 1 = c1)
    (hc2 : ∀ r ∈ l2, a * r 0 + b * r 1 = c2) :
    Disjoint (W.filter (fun q => q ∈ l1)) (W.filter (fun q => q ∈ l2)) := by
  refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
  have hzl1 : z ∈ l1 := (Finset.mem_filter.mp hz1).2
  have hzl2 : z ∈ l2 := (Finset.mem_filter.mp hz2).2
  have hc_eq : c1 = c2 := (hc1 z hzl1).symm.trans (hc2 z hzl2)
  have h41 : 1 < (W.filter (fun q => q ∈ l1)).card := by
    rw [OMA.R_Erdos101_erdos_101_R7.four_points hl1]; decide
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h41
  have hp1 : p ∈ l1 := (Finset.mem_filter.mp hp).2
  have hq1 : q ∈ l1 := (Finset.mem_filter.mp hq).2
  have hl1_eq : line[ℝ, p, q] = l1 := OMA.R_Erdos101_erdos_101_R7.line_through hl1 hp1 hq1 hpq
  have h42 : 1 < (W.filter (fun q => q ∈ l2)).card := by
    rw [OMA.R_Erdos101_erdos_101_R7.four_points hl2]; decide
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h42
  have hmem1 : ∀ r : ℝ², r ∈ l2 → r ∈ l1 := by
    intro r hr2
    have hfp : a * p 0 + b * p 1 = c1 := hc1 p hp1
    have hfq : a * q 0 + b * q 1 = c1 := hc1 q hq1
    have hfr : a * r 0 + b * r 1 = c1 := hc_eq ▸ hc2 r hr2
    have hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
      rcases hab with ha | hb
      · have hmul : a * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
          linear_combination (r 1 - p 1) * (hfq - hfp) - (q 1 - p 1) * (hfr - hfp)
        exact (mul_eq_zero.mp hmul).resolve_left ha
      · have hmul : b * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
          linear_combination (q 0 - p 0) * (hfr - hfp) - (r 0 - p 0) * (hfq - hfp)
        exact (mul_eq_zero.mp hmul).resolve_left hb
    have hcol : Collinear ℝ ({p, q, r} : Set ℝ²) :=
      (OMA.R_Erdos101_erdos_101_R7.collinear_triple_iff_det_zero p q r).mpr hdet
    rw [← hl1_eq]
    exact mem_line_of_collinear_triple hpq hcol
  have hx1 : x ∈ l1 := hmem1 x (Finset.mem_filter.mp hx).2
  have hy1 : y ∈ l1 := hmem1 y (Finset.mem_filter.mp hy).2
  have e1 := OMA.R_Erdos101_erdos_101_R7.line_through hl1 hx1 hy1 hxy
  have e2 := OMA.R_Erdos101_erdos_101_R7.line_through hl2
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  exact hne (e1.symm.trans e2)

/-- Parallel four-point line cap: at most `|W| / 4` four-point lines of `W` lie on level sets
of a given nonzero linear form `a * x + b * y`. -/
theorem parallel_four_lines_card_le {W : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (W : Set ℝ²))
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    4 * (L.filter (fun l => ∃ c : ℝ, ∀ r ∈ l, a * r 0 + b * r 1 = c)).card ≤ W.card := by
  set P := L.filter (fun l => ∃ c : ℝ, ∀ r ∈ l, a * r 0 + b * r 1 = c)
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun l => W.filter (fun q => q ∈ l)) := by
    intro l1 hl1 l2 hl2 hne
    obtain ⟨hl1L, c1, hc1⟩ := Finset.mem_filter.mp hl1
    obtain ⟨hl2L, c2, hc2⟩ := Finset.mem_filter.mp hl2
    exact linear_parallel_disjoint hab (hL l1 hl1L) (hL l2 hl2L) hne hc1 hc2
  have hsub : P.biUnion (fun l => W.filter (fun q => q ∈ l)) ⊆ W := by
    intro q hq
    obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqf).1
  calc
    4 * P.card = ∑ _l ∈ P, 4 := by simp [mul_comm]
    _ = ∑ l ∈ P, (W.filter (fun q => q ∈ l)).card :=
      Finset.sum_congr rfl fun l hl =>
        (OMA.R_Erdos101_erdos_101_R7.four_points (hL l (Finset.mem_filter.mp hl).1)).symm
    _ = (P.biUnion (fun l => W.filter (fun q => q ∈ l))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := Finset.card_le_card hsub

/-- Strict 1-point transversality: any four-point line not lying on a level set of `a * x + b * y`
meets every level set `a * q 0 + b * q 1 = c` in at most one point of `W`. -/
theorem oblique_meets_level_le_one {W : Finset ℝ²} {l : AffineSubspace ℝ ℝ²}
    (hl : l ∈ linesWithPointsFor 4 (W : Set ℝ²)) {a b c : ℝ}
    (hob : ¬ ∃ c0 : ℝ, ∀ r ∈ l, a * r 0 + b * r 1 = c0) :
    (W.filter (fun q => q ∈ l ∧ a * q 0 + b * q 1 = c)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  by_contra hpq
  obtain ⟨_, hpl, hfp⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hql, hfq⟩ := Finset.mem_filter.mp hq
  have hl_eq : line[ℝ, p, q] = l := OMA.R_Erdos101_erdos_101_R7.line_through hl hpl hql hpq
  apply hob
  refine ⟨c, fun r hr => ?_⟩
  rw [← hl_eq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hr
  obtain ⟨t, rfl⟩ := hr
  have hr0 := OMA.R_Erdos101_erdos_101_R7.lineMap_coord p q t 0
  have hr1 := OMA.R_Erdos101_erdos_101_R7.lineMap_coord p q t 1
  rw [hr0, hr1]
  linear_combination t * (hfq - hfp) + hfp

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R1.H2 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun W lam hN h5 hlam0 hlam1 Cx Cy Cd Cl
        hCx1 hCx2 hCy1 hCy2 hCd1 hCd2 hCl1 hCl2 hCx34 hCy34 hCd34 hCl34 => ?_⟩
    have hfin := OMA.R_Erdos101_erdos_101_R7.four_lines_finite W
    set L0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
    have hL0_mem : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun l hl =>
      (Set.Finite.mem_toFinset hfin).mp hl
    have hncard : (linesWithPointsFor 4 (W : Set ℝ²)).ncard = L0.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext l
      exact (Set.Finite.mem_toFinset hfin).symm
    have h12 := four_line_pair_packing hL0_mem
    have hltN : W.card * (W.card - 1) < W.card * W.card := by
      cases hW : W.card with
      | zero => omega
      | succ k =>
        have : (k + 1) * k < (k + 1) * (k + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        exact this
    have h12_lt : 12 * L0.card < W.card ^ 2 := by
      have hsq : W.card ^ 2 = W.card * W.card := sq W.card
      omega
    have h12R : (12 : ℝ) * (L0.card : ℝ) < (W.card : ℝ) ^ 2 := by exact_mod_cast h12_lt
    have hW2_nn : (0 : ℝ) ≤ (W.card : ℝ) ^ 2 := sq_nonneg _
    rw [hncard]
    nlinarith
  · have hlt12 : η < 1 / 12 := not_le.mp hbig
    set ρ : ℝ := η / 4
    have hρpos : 0 < ρ := by positivity
    have hρle : ρ ≤ 1 / 12 := by dsimp only [ρ]; linarith
    obtain ⟨N2, hN2⟩ := h2 ρ hρpos hρle
    let N0 : ℕ := max N2 (max 1 (Nat.ceil (4 / η)))
    refine ⟨N0, fun W lam hN h5 hlam0 hlam1 Cx Cy Cd Cl
        hCx1 hCx2 hCy1 hCy2 hCd1 hCd2 hCl1 hCl2 hCx34 hCy34 hCd34 hCl34 => ?_⟩
    by_contra hge
    push Not at hge
    have hfin := OMA.R_Erdos101_erdos_101_R7.four_lines_finite W
    set L0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
    have hL0_mem : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun l hl =>
      (Set.Finite.mem_toFinset hfin).mp hl
    have hncard : (linesWithPointsFor 4 (W : Set ℝ²)).ncard = L0.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext l
      exact (Set.Finite.mem_toFinset hfin).symm
    rw [hncard] at hge
    set Px := L0.filter (fun l => ∃ c : ℝ, ∀ r ∈ l, 1 * r 0 + 0 * r 1 = c)
    set Py := L0.filter (fun l => ∃ c : ℝ, ∀ r ∈ l, 0 * r 0 + 1 * r 1 = c)
    set Pd := L0.filter (fun l => ∃ c : ℝ, ∀ r ∈ l, (-1) * r 0 + 1 * r 1 = c)
    set Pl := L0.filter (fun l => ∃ c : ℝ, ∀ r ∈ l, (-lam) * r 0 + 1 * r 1 = c)
    set Lob := L0.filter (fun l =>
      (¬ ∃ c : ℝ, ∀ r ∈ l, 1 * r 0 + 0 * r 1 = c) ∧
      (¬ ∃ c : ℝ, ∀ r ∈ l, 0 * r 0 + 1 * r 1 = c) ∧
      (¬ ∃ c : ℝ, ∀ r ∈ l, (-1) * r 0 + 1 * r 1 = c) ∧
      (¬ ∃ c : ℝ, ∀ r ∈ l, (-lam) * r 0 + 1 * r 1 = c))
    have hPx : 4 * Px.card ≤ W.card := parallel_four_lines_card_le hL0_mem (Or.inl one_ne_zero)
    have hPy : 4 * Py.card ≤ W.card := parallel_four_lines_card_le hL0_mem (Or.inr one_ne_zero)
    have hPd : 4 * Pd.card ≤ W.card := parallel_four_lines_card_le hL0_mem (Or.inr one_ne_zero)
    have hPl : 4 * Pl.card ≤ W.card := parallel_four_lines_card_le hL0_mem (Or.inr one_ne_zero)
    have hcov : L0 ⊆ Lob ∪ Px ∪ Py ∪ Pd ∪ Pl := by
      intro l hl
      simp only [Finset.mem_union]
      by_cases hx : ∃ c : ℝ, ∀ r ∈ l, 1 * r 0 + 0 * r 1 = c
      · left; left; left; right; exact Finset.mem_filter.mpr ⟨hl, hx⟩
      · by_cases hy : ∃ c : ℝ, ∀ r ∈ l, 0 * r 0 + 1 * r 1 = c
        · left; left; right; exact Finset.mem_filter.mpr ⟨hl, hy⟩
        · by_cases hd : ∃ c : ℝ, ∀ r ∈ l, (-1) * r 0 + 1 * r 1 = c
          · left; right; exact Finset.mem_filter.mpr ⟨hl, hd⟩
          · by_cases hl' : ∃ c : ℝ, ∀ r ∈ l, (-lam) * r 0 + 1 * r 1 = c
            · right; exact Finset.mem_filter.mpr ⟨hl, hl'⟩
            · left; left; left; left
              exact Finset.mem_filter.mpr ⟨hl, hx, hy, hd, hl'⟩
    have hc_cov : L0.card ≤ Lob.card + Px.card + Py.card + Pd.card + Pl.card := by
      have c1 := Finset.card_le_card hcov
      have c2 := Finset.card_union_le (Lob ∪ Px ∪ Py ∪ Pd) Pl
      have c3 := Finset.card_union_le (Lob ∪ Px ∪ Py) Pd
      have c4 := Finset.card_union_le (Lob ∪ Px) Py
      have c5 := Finset.card_union_le Lob Px
      omega
    have hLob_nat : L0.card ≤ Lob.card + W.card := by omega
    have hLob_R : (L0.card : ℝ) ≤ (Lob.card : ℝ) + (W.card : ℝ) := by exact_mod_cast hLob_nat
    have hW_ge_ceil : (4 / η : ℝ) ≤ (W.card : ℝ) := by
      have h1 : Nat.ceil (4 / η) ≤ W.card :=
        ((le_max_right 1 _).trans (le_max_right N2 _)).trans hN
      exact (Nat.le_ceil (4 / η)).trans (by exact_mod_cast h1)
    have hW_le_q : (W.card : ℝ) ≤ (η / 4) * (W.card : ℝ) ^ 2 := by
      have hWnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      have h4 : (4 : ℝ) ≤ (W.card : ℝ) * η := (div_le_iff₀ hη).mp hW_ge_ceil
      nlinarith
    have hLob_ge : (3 * ρ) * (W.card : ℝ) ^ 2 ≤ (Lob.card : ℝ) := by
      dsimp only [ρ]
      linarith
    have hLob_mem : ∀ l ∈ Lob, l ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun l hl =>
      hL0_mem l (Finset.mem_filter.mp hl).1
    obtain ⟨W', L', hW'sub, hL'sub, hL'4, hL'card, hW'sq, hdeg⟩ :=
      h1 ρ hρpos hρle W Lob h5 hLob_mem hLob_ge
    have h4ρ : 4 * ρ = η := by dsimp only [ρ]; ring
    have hW_ge_N2 : N2 ≤ W.card := (le_max_left N2 _).trans hN
    have htrans : ∀ l ∈ L', ∀ c : ℝ,
        (W.filter (fun q => q ∈ l ∧ q 0 = c)).card ≤ 1 ∧
        (W.filter (fun q => q ∈ l ∧ q 1 = c)).card ≤ 1 ∧
        (W.filter (fun q => q ∈ l ∧ q 1 - q 0 = c)).card ≤ 1 ∧
        (W.filter (fun q => q ∈ l ∧ q 1 - lam * q 0 = c)).card ≤ 1 := by
      intro l hl c
      have hlob := Finset.mem_filter.mp (hL'sub hl)
      have hl4 := hL0_mem l hlob.1
      obtain ⟨hx, hy, hd, hl'⟩ := hlob.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := oblique_meets_level_le_one hl4 (c := c) hx
        simpa only [one_mul, zero_mul, add_zero] using h
      · have h := oblique_meets_level_le_one hl4 (c := c) hy
        simpa only [zero_mul, one_mul, zero_add] using h
      · have h := oblique_meets_level_le_one hl4 (c := c) hd
        have heq : W.filter (fun q => q ∈ l ∧ q 1 - q 0 = c) =
            W.filter (fun q => q ∈ l ∧ (-1) * q 0 + 1 * q 1 = c) := by
          ext q; simp only [Finset.mem_filter]; constructor <;>
            (rintro ⟨hqW, hql, hlin⟩; exact ⟨hqW, hql, by linarith⟩)
        rw [heq]; exact h
      · have h := oblique_meets_level_le_one hl4 (c := c) hl'
        have heq : W.filter (fun q => q ∈ l ∧ q 1 - lam * q 0 = c) =
            W.filter (fun q => q ∈ l ∧ (-lam) * q 0 + 1 * q 1 = c) := by
          ext q; simp only [Finset.mem_filter]; constructor <;>
            (rintro ⟨hqW, hql, hlin⟩; exact ⟨hqW, hql, by linarith⟩)
        rw [heq]; exact h
    have hlt := hN2 W W' L' lam hW_ge_N2 hW'sub h5 hlam0 hlam1 Cx Cy Cd Cl
      (h4ρ ▸ hCx1) hCx2 (h4ρ ▸ hCy1) hCy2 (h4ρ ▸ hCd1) hCd2 (h4ρ ▸ hCl1) hCl2
      hCx34 hCy34 hCd34 hCl34 hW'sq hL'4 htrans hdeg
    linarith

end OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3
