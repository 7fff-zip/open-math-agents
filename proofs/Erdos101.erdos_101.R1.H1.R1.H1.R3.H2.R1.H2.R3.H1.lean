import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3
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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3.H1 := by
  intro η hη
  let N : ℕ := max 1 (Nat.ceil (2 / (3 * η)) + 1)
  refine ⟨N, fun W hN A hAcard hA3 => ?_⟩
  let Ah := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := A.filter (fun L => ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 1 ≠ q 1)
  have hsub : A ⊆ Ah ∪ A' := by
    intro L hL
    by_cases hh : ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hh⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro p hp q hq hpL hqL hpq h1
      exact hh ⟨p, hp, q, hq, hpL, hqL, hpq, h1⟩
  let pts (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  have hge3 : ∀ L ∈ A, 3 ≤ (pts L).card := by
    intro L hL
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩ := hA3 L hL
    have hsub3 : ({p₁, p₂, p₃} : Finset ℝ²) ⊆ pts L := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · rw [hw]; exact Finset.mem_filter.mpr ⟨hp₁, hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂⟩
      · rw [hw]; exact Finset.mem_filter.mpr ⟨hp₂, hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂⟩
      · rw [hw]; exact Finset.mem_filter.mpr ⟨hp₃, hp₃L⟩
    have hcard3 : ({p₁, p₂, p₃} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    exact hcard3 ▸ Finset.card_le_card hsub3
  have hfiber : ∀ L ∈ Ah, ∃ y : ℝ, (L : Set ℝ²) = {z : ℝ² | z 1 = y} := by
    intro L hL
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, hp1⟩ := Finset.mem_filter.mp hL
    obtain ⟨p₁, _, p₂, _, _, _, _, _, _, rfl, _⟩ := hA3 L hLA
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
  have hAh : 3 * Ah.card ≤ W.card := by
    calc
      3 * Ah.card = ∑ _L ∈ Ah, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ L ∈ Ah, (pts L).card := Finset.sum_le_sum fun L hL => hge3 L (Finset.mem_filter.mp hL).1
      _ = (Ah.biUnion pts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card fun z hz => by
            obtain ⟨L, _, hzL⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hzL).1
  have hcard : (A.card : ℝ) ≤ (Ah.card : ℝ) + (A'.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Ah A')
  have hAhR : 3 * (Ah.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hAh
  have hw_pos : (0 : ℝ) < (W.card : ℝ) := by
    have : 1 ≤ W.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < W.card by omega)
  have hw_ge : 2 / (3 * η) ≤ (W.card : ℝ) := by
    have hc : 2 / (3 * η) ≤ (Nat.ceil (2 / (3 * η)) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / (3 * η)) ≤ W.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have h2le : (2 : ℝ) ≤ 3 * η * (W.card : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * η)).mp hw_ge
    linarith
  have hlin : (W.card : ℝ) / 3 ≤ (η / 2) * (W.card : ℝ) ^ 2 := by nlinarith
  refine ⟨A', Finset.filter_subset _ A, by linarith, fun L hL => (Finset.mem_filter.mp hL).2⟩
