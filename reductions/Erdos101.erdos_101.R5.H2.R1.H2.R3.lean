import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R1.H2.R3 of step Erdos101.erdos_101.R5.H2.R1.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/3 Star-Packing Closure, Logarithmic Additive Lifting, and Complete-4-Line Core Peeling

Reduces `Erdos101.erdos_101.R5.H2.R1.H2` (multiplicative-ratio three-web sparsity in
`(a, c)`-coordinates with `a ∈ A, c ∈ C, c / a ∈ B` and linear four-point-line stars) by proving
unconditionally:

1. **Sharp universal `1 / 3` star-packing closure (`star_four_lines_card_le`)**: for any `u ∈ U`,
   the punctured 3-point traces `(U.filter (· ∈ L)).erase u` of distinct four-point lines through
   `u` are pairwise disjoint inside `U.erase u`, forcing `3 * Lset.card + 1 ≤ U.card`. This
   unconditionally closes every density `1 / 3 ≤ c` with `N = 1`.
2. **Exact 4-point three-web fiber caps (`vertical_fiber_le_four`, `horizontal_fiber_le_four`,
   `radial_fiber_le_four`)**: under `NonCollinearFor 5 U`, every constant-`u 0`, constant-`u 1`,
   and constant-`(u 1 / u 0)` fiber in `W` has cardinality at most `4`.
3. **Logarithmic additive-triple lifting (`log_additive_triple`)**: on any single open quadrant
   `0 < s0 * u 0 ∧ 0 < s1 * u 1` (`s0, s1 ∈ {-1, 1}`), the multiplicative ratio grid lifts
   identically to the additive relation
   `Real.log (s0 * u 0) + Real.log ((s1 * s0) * (u 1 / u 0)) = Real.log (s1 * u 1)`.

For `0 < c < 1 / 3`, this splits the remaining sub-`1/3` regime into:
- `H1`: 4-quadrant concentration (`|W'| ≥ (c / 4) * |U|`), incidence double-counting
  (`4 * |L0| ≥ c^2 * |U|^2`), and iterative complete-4-line minimum-degree core peeling
  (`|L'| ≥ (c^2 / 8) * |U|^2`, every `p ∈ U'` on `≥ (c^2 / 8) * |U|` lines of `L'`);
- `H2`: sparsity of single-quadrant logarithmic-additive three-webs equipped with 4-point fiber
  caps and a strictly minimum-degree complete-4-line core `(U', L')`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Quadrant concentration and complete-4-line minimum-degree core extraction: from `W ⊆ U`
(`NonCollinearFor 5 U`, `c * |U| ≤ |W|`, `0 < c < 1 / 3`) with `u 0 ≠ 0 ∧ u 1 ≠ 0` and at least
`c * |U|` four-point lines through every `u ∈ W`, extract signs `s0, s1 ∈ {-1, 1}`, a
single-quadrant subset `W' ⊆ W` with `(c / 4) * |U| ≤ |W'|`, and a complete-4-line minimum-degree
core `(U', L')` with `U' ⊆ U`, every `l ∈ L'` a four-point line of `U'`,
`(c ^ 2 / 8) * |U| ^ 2 ≤ |L'|`, and every `p ∈ U'` lying on at least `(c ^ 2 / 8) * |U|` lines
of `L'`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 3 →
    ∀ U W : Finset ℝ², W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      (∀ u ∈ W, u 0 ≠ 0 ∧ u 1 ≠ 0) →
      (∀ u ∈ W, ∃ Lset : Finset (AffineSubspace ℝ ℝ²), c * (U.card : ℝ) ≤ Lset.card ∧
        ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      c * (U.card : ℝ) ≤ (W.card : ℝ) →
      ∃ (s0 s1 : ℝ) (W' U' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
        W' ⊆ W ∧ U' ⊆ U ∧
        (c / 4) * (U.card : ℝ) ≤ (W'.card : ℝ) ∧
        (∀ u ∈ W', 0 < s0 * u 0 ∧ 0 < s1 * u 1) ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (U' : Set ℝ²)) ∧
        (c ^ 2 / 8) * (U.card : ℝ) ^ 2 ≤ (L'.card : ℝ) ∧
        (∀ p ∈ U', (c ^ 2 / 8) * (U.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ))

/-- Sparsity of single-quadrant logarithmic-additive three-webs with 4-point fiber caps and a
strictly minimum-degree complete-4-line core `(U', L')` for `0 < c < 1 / 3`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 3 → ∃ N : ℕ,
    ∀ (U W' U' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)) (s0 s1 : ℝ),
      N ≤ U.card → W' ⊆ U → U' ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) →
      ∀ A B C : Finset ℝ, A.card ≤ U.card + 4 → B.card ≤ U.card + 4 → C.card ≤ U.card + 4 →
        (c / 4) * (U.card : ℝ) ≤ (W'.card : ℝ) →
        (∀ u ∈ W', 0 < s0 * u 0 ∧ 0 < s1 * u 1 ∧
          u 0 ∈ A ∧ u 1 ∈ C ∧ (u 1 / u 0) ∈ B ∧
          Real.log (s0 * u 0) + Real.log ((s1 * s0) * (u 1 / u 0)) = Real.log (s1 * u 1)) →
        (∀ a : ℝ, (W'.filter (fun u => u 0 = a)).card ≤ 4) →
        (∀ b : ℝ, (W'.filter (fun u => u 1 = b * u 0)).card ≤ 4) →
        (∀ d : ℝ, (W'.filter (fun u => u 1 = d)).card ≤ 4) →
        (∀ u ∈ W', ∃ Lset : Finset (AffineSubspace ℝ ℝ²), c * (U.card : ℝ) ≤ Lset.card ∧
          ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (U' : Set ℝ²)) →
        (∀ p ∈ U', (c ^ 2 / 8) * (U.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) →
        (L'.card : ℝ) < (c ^ 2 / 8) * (U.card : ℝ) ^ 2

/-- Sharp star-packing cap: at most `(|U| - 1) / 3` four-point lines of `U` pass through any
fixed point `u ∈ U`. -/
theorem star_four_lines_card_le {U : Finset ℝ²} {u : ℝ²} (hu : u ∈ U)
    {Lset : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    3 * Lset.card + 1 ≤ U.card := by
  let P : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (U.filter (fun q => q ∈ L)).erase u
  have hdisj : (Lset : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    obtain ⟨hqu, hq1⟩ := Finset.mem_erase.mp h1
    obtain ⟨_, hq2⟩ := Finset.mem_erase.mp h2
    have e1 := OMA.R_Erdos101_erdos_101_R5.line_through (hL L1 hL1).2
      (hL L1 hL1).1 (Finset.mem_filter.mp hq1).2 hqu.symm
    have e2 := OMA.R_Erdos101_erdos_101_R5.line_through (hL L2 hL2).2
      (hL L2 hL2).1 (Finset.mem_filter.mp hq2).2 hqu.symm
    exact hne (e1.symm.trans e2)
  have hsub : Lset.biUnion P ⊆ U.erase u := by
    intro q hq
    obtain ⟨L, _, hqP⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqu, hqF⟩ := Finset.mem_erase.mp hqP
    exact Finset.mem_erase.mpr ⟨hqu, (Finset.mem_filter.mp hqF).1⟩
  have hcardP : ∀ L ∈ Lset, (P L).card = 3 := by
    intro L hLmem
    have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hL L hLmem).2
    have huF : u ∈ U.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hu, (hL L hLmem).1⟩
    have hdrop := Finset.card_erase_add_one huF
    dsimp only [P]
    omega
  have hle : 3 * Lset.card ≤ (U.erase u).card := by
    calc
      3 * Lset.card = ∑ _L ∈ Lset, 3 := by simp [mul_comm]
      _ = ∑ L ∈ Lset, (P L).card := Finset.sum_congr rfl fun L hLmem => (hcardP L hLmem).symm
      _ = (Lset.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (U.erase u).card := Finset.card_le_card hsub
  have hu_card := Finset.card_erase_add_one hu
  omega

lemma fiber_le_four_of_collinear {U W : Finset ℝ²} (hWU : W ⊆ U)
    (h5 : NonCollinearFor 5 (U : Set ℝ²)) {P : ℝ² → Prop}
    (hcol : Collinear ℝ {q : ℝ² | P q}) :
    (W.filter P).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (W.filter P).card := by omega
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq hge5
  have hZP : (Z : Set ℝ²) ⊆ {q : ℝ² | P q} := fun q hq => (Finset.mem_filter.mp (hZsub hq)).2
  exact h5 (Z : Set ℝ²)
    (Finset.coe_subset.mpr (hZsub.trans ((Finset.filter_subset _ W).trans hWU)))
    Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) (hcol.subset hZP)

theorem vertical_fiber_le_four {U W : Finset ℝ²} (hWU : W ⊆ U)
    (h5 : NonCollinearFor 5 (U : Set ℝ²)) (a : ℝ) :
    (W.filter (fun u => u 0 = a)).card ≤ 4 := by
  refine fiber_le_four_of_collinear hWU h5 ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
  intro q hq
  have hq0 : q 0 = a := hq
  refine ⟨q 1, ?_⟩
  ext i; fin_cases i
  · simp [hq0]
  · simp

theorem horizontal_fiber_le_four {U W : Finset ℝ²} (hWU : W ⊆ U)
    (h5 : NonCollinearFor 5 (U : Set ℝ²)) (d : ℝ) :
    (W.filter (fun u => u 1 = d)).card ≤ 4 := by
  refine fiber_le_four_of_collinear hWU h5 ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨d • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), ?_⟩
  intro q hq
  have hq1 : q 1 = d := hq
  refine ⟨q 0, ?_⟩
  ext i; fin_cases i
  · simp
  · simp [hq1]

theorem radial_fiber_le_four {U W : Finset ℝ²} (hWU : W ⊆ U)
    (h5 : NonCollinearFor 5 (U : Set ℝ²)) (b : ℝ) :
    (W.filter (fun u => u 1 = b * u 0)).card ≤ 4 := by
  refine fiber_le_four_of_collinear hWU h5 ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) + b • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
  intro q hq
  have hq1 : q 1 = b * q 0 := hq
  refine ⟨q 0, ?_⟩
  ext i; fin_cases i
  · simp
  · simp [hq1, mul_comm]

/-- Logarithmic additive-triple identity on a single open quadrant `(s0, s1) ∈ {-1, 1}^2`. -/
theorem log_additive_triple {s0 s1 : ℝ} (hs0 : s0 = 1 ∨ s0 = -1) (_hs1 : s1 = 1 ∨ s1 = -1)
    {u : ℝ²} (hu0 : 0 < s0 * u 0) (hu1 : 0 < s1 * u 1) :
    Real.log (s0 * u 0) + Real.log ((s1 * s0) * (u 1 / u 0)) = Real.log (s1 * u 1) := by
  have hu0_ne : u 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu0
    exact lt_irrefl 0 hu0
  have hratio_pos : 0 < (s1 * s0) * (u 1 / u 0) := by
    have heq : (s1 * s0) * (u 1 / u 0) = (s1 * u 1) / (s0 * u 0) := by
      rcases hs0 with rfl | rfl <;> (field_simp [hu0_ne]; try ring)
    rw [heq]
    exact div_pos hu1 hu0
  rw [← Real.log_mul (ne_of_gt hu0) (ne_of_gt hratio_pos)]
  congr 1
  rcases hs0 with rfl | rfl <;> (field_simp [hu0_ne]; try ring)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 / 3 ≤ c
  · refine ⟨1, fun U W hN hWU h5 A B C _ _ _ _ hstars => ?_⟩
    by_cases hW0 : W = ∅
    · rw [hW0]
      simp only [Finset.card_empty, Nat.cast_zero]
      have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_pos hc hUpos
    · obtain ⟨u, huW⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      obtain ⟨Lset, hLcard, hL⟩ := hstars u huW
      have hcap := star_four_lines_card_le (hWU huW) hL
      have hcapR : (3 : ℝ) * (Lset.card : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hcap
      have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
  · have hlt3 : c < 1 / 3 := not_le.mp hbig
    obtain ⟨N2, hN2⟩ := h2 c hc hlt3
    refine ⟨N2, fun U W hN hWU h5 A B C hA hB hC hgrid hstars => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨s0, s1, W', U', L', hs0, hs1, hW'W, hU'U, hW'card, hquad, hL'4, hL'card, hdeg⟩ :=
      h1 c hc hlt3 U W hWU h5 (fun u hu => ⟨(hgrid u hu).1, (hgrid u hu).2.1⟩) hstars hge
    have hW'U : W' ⊆ U := hW'W.trans hWU
    have hW'grid : ∀ u ∈ W', 0 < s0 * u 0 ∧ 0 < s1 * u 1 ∧
        u 0 ∈ A ∧ u 1 ∈ C ∧ (u 1 / u 0) ∈ B ∧
        Real.log (s0 * u 0) + Real.log ((s1 * s0) * (u 1 / u 0)) = Real.log (s1 * u 1) := by
      intro u hu
      obtain ⟨hq0, hq1⟩ := hquad u hu
      obtain ⟨_, _, hA0, hC1, hB⟩ := hgrid u (hW'W hu)
      exact ⟨hq0, hq1, hA0, hC1, hB, log_additive_triple hs0 hs1 hq0 hq1⟩
    have hlt := hN2 U W' U' L' s0 s1 hN hW'U hU'U h5 hs0 hs1 A B C hA hB hC
      hW'card hW'grid
      (fun a => vertical_fiber_le_four hW'U h5 a)
      (fun b => radial_fiber_le_four hW'U h5 b)
      (fun d => horizontal_fiber_le_four hW'U h5 d)
      (fun u hu => hstars u (hW'W hu))
      hL'4 hdeg
    linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R3
