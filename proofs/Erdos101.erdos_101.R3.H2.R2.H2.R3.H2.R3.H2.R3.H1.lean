import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h1.symm]
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 1 = p 1} := by
  have h0 : p 0 ≠ q 0 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h1]
  · intro hz
    change z 1 = p 1 at hz
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h0.symm]
        ring
      · simp [h1, hz]
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

private lemma axis_line_eq (k : Fin 2) {p q : ℝ²} (hpq : p ≠ q) (hk : p k = q k) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z k = p k} := by
  fin_cases k
  · exact vertical_line_eq hpq hk
  · exact horizontal_line_eq hpq hk

private lemma axis_bounds (k : Fin 2) (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²))
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    4 * (L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)).card ≤ U.card ∧
    ∀ p ∈ U,
      (L.filter (fun l => p ∈ l ∧ ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)).card ≤ 1 := by
  let V := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)
  have hfiber : ∀ l ∈ V, ∃ x : ℝ, (l : Set ℝ²) = {z : ℝ² | z k = x} := by
    intro l hl
    obtain ⟨hlL, a, _, b, _, hal, hbl, hab, hak⟩ := Finset.mem_filter.mp hl
    obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hL l hlL
    exact ⟨a k, (affineSpan_pair_eq_of_mem_of_mem_of_ne hal hbl hab) ▸ axis_line_eq k hab hak⟩
  have hfour : ∀ l ∈ L, (U.filter (fun p => p ∈ l)).card = 4 := fun l hl => by
    simpa [← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using (hL l hl).2
  constructor
  · let pts (l : AffineSubspace ℝ ℝ²) := U.filter (fun p => p ∈ l)
    have hdisj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
      intro l hl m hm hne
      apply Finset.disjoint_left.mpr
      intro z hzl hzm
      obtain ⟨x, hx⟩ := hfiber l hl
      obtain ⟨y, hy⟩ := hfiber m hm
      have hlz : z k = x := by
        have : z ∈ (l : Set ℝ²) := (Finset.mem_filter.mp hzl).2
        rwa [hx] at this
      have hmz : z k = y := by
        have : z ∈ (m : Set ℝ²) := (Finset.mem_filter.mp hzm).2
        rwa [hy] at this
      exact hne (SetLike.coe_injective (hx.trans ((hlz.symm.trans hmz) ▸ hy.symm)))
    calc
      4 * V.card = ∑ _l ∈ V, 4 := by simp [Nat.mul_comm]
      _ = ∑ l ∈ V, (pts l).card := Finset.sum_congr rfl fun l hl =>
            (hfour l (Finset.mem_filter.mp hl).1).symm
      _ = (V.biUnion pts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.card := Finset.card_le_card fun z hz => by
            obtain ⟨l, _, hzl⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hzl).1
  · intro p _hp
    refine Finset.card_le_one.mpr ?_
    intro l hl m hm
    obtain ⟨hlL, hpl, hv_l⟩ := Finset.mem_filter.mp hl
    obtain ⟨hmL, hpm, hv_m⟩ := Finset.mem_filter.mp hm
    obtain ⟨x, hx⟩ := hfiber l (Finset.mem_filter.mpr ⟨hlL, hv_l⟩)
    obtain ⟨y, hy⟩ := hfiber m (Finset.mem_filter.mpr ⟨hmL, hv_m⟩)
    have hpx : p k = x := by
      have : p ∈ (l : Set ℝ²) := hpl
      rwa [hx] at this
    have hpy : p k = y := by
      have : p ∈ (m : Set ℝ²) := hpm
      rwa [hy] at this
    exact SetLike.coe_injective (hx.trans ((hpx.symm.trans hpy) ▸ hy.symm))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3.H1 := by
  intro U L hL
  obtain ⟨hv, hvp⟩ := axis_bounds 0 U L hL
  obtain ⟨hh, hhp⟩ := axis_bounds 1 U L hL
  exact ⟨hv, hh, fun p hp => ⟨hvp p hp, hhp p hp⟩⟩
