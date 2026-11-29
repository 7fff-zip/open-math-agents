import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro δ hδ
  let N : ℕ := max 1 (Nat.ceil (1 / (2 * δ)) + 1)
  refine ⟨N, fun S hN A hAcard hA4 => ?_⟩
  let Ah := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 1 ≠ q 1)
  have hsub : A ⊆ Ah ∪ A' := by
    intro L hL
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hh⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h1
      exact hh ⟨p, hp, q, hq, hpL, hqL, hpq, h1⟩
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hfour : ∀ L ∈ A, (pts L).card = 4 := fun L hL => by
    simpa [pts, ← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using (hA4 L hL).2
  have hfiber : ∀ L ∈ Ah, ∃ y : ℝ, (L : Set ℝ²) = {z : ℝ² | z 1 = y} := by
    intro L hL
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, hp1⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA4 L hLA
    exact ⟨p 1, (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq) ▸ horizontal_line_eq hpq hp1⟩
  have hdisj : (Ah : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨x, hx⟩ := hfiber L hL
    obtain ⟨y, hy⟩ := hfiber M hM
    have hzx : z 1 = x := by
      have : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
      rwa [hx] at this
    have hzy : z 1 = y := by
      have : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
      rwa [hy] at this
    exact hne (SetLike.coe_injective (hx.trans ((hzx.symm.trans hzy) ▸ hy.symm)))
  have hAh : 4 * Ah.card ≤ S.card := by
    calc
      4 * Ah.card = ∑ _L ∈ Ah, 4 := by simp [Nat.mul_comm]
      _ = ∑ L ∈ Ah, (pts L).card := Finset.sum_congr rfl fun L hL =>
            (hfour L (Finset.mem_filter.mp hL).1).symm
      _ = (Ah.biUnion pts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card fun z hz => by
            obtain ⟨L, _, hzL⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hzL).1
  have hcard : (A.card : ℝ) ≤ (Ah.card : ℝ) + (A'.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Ah A')
  have hAhR : 4 * (Ah.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hAh
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < S.card by omega)
  have hs_ge : 1 / (2 * δ) ≤ (S.card : ℝ) := by
    have hc : 1 / (2 * δ) ≤ (Nat.ceil (1 / (2 * δ)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / (2 * δ)) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have h1le : (1 : ℝ) ≤ 2 * δ * (S.card : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hs_ge
    linarith
  have hlin : (S.card : ℝ) / 4 ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  refine ⟨A', Finset.filter_subset _ A, by linarith, fun L hL => (Finset.mem_filter.mp hL).2⟩
