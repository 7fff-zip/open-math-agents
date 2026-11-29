import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma diag_line_eq {p q : ℝ²} (hpq : p ≠ q) (hd : p 0 - p 1 = q 0 - q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 - z 1 = p 0 - p 1} := by
  have h0 : p 0 ≠ q 0 := by
    intro he
    apply hpq
    ext i
    fin_cases i
    · exact he
    · change p 1 = q 1; linarith
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    change z 0 - z 1 = p 0 - p 1
    have hz0 : z 0 = t * (p 0 - q 0) + p 0 := by rw [hzp]; rfl
    have hz1 : z 1 = t * (p 1 - q 1) + p 1 := by rw [hzp]; rfl
    rw [hz0, hz1]
    have hdiff : p 0 - q 0 = p 1 - q 1 := by linarith
    rw [hdiff]
    ring
  · intro hz
    change z 0 - z 1 = p 0 - p 1 at hz
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      have hsub_eq : q 1 - p 1 = q 0 - p 0 := by linarith
      have hz_eq : z 1 - p 1 = z 0 - p 0 := by linarith
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h0.symm]
        ring
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        rw [hsub_eq]
        field_simp [sub_ne_zero.mpr h0.symm]
        linarith
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro S B hB
  let Bd := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  have hfiber : ∀ L ∈ Bd, ∃ c : ℝ, (L : Set ℝ²) = {z : ℝ² | z 0 - z 1 = c} := by
    intro L hL
    obtain ⟨hLB, p, _, q, _, hp, hq, hpq, hpd⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, _, y, _, _, _, _, _, _, rfl, _⟩ := hB L hLB
    exact ⟨p 0 - p 1, (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq) ▸ diag_line_eq hpq hpd⟩
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hge3 : ∀ L ∈ B, 3 ≤ (pts L).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hB L hL
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ pts L := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · rw [hw]; exact Finset.mem_filter.mpr ⟨hx, hLxy ▸ left_mem_affineSpan_pair ℝ x y⟩
      · rw [hw]; exact Finset.mem_filter.mpr ⟨hy, hLxy ▸ right_mem_affineSpan_pair ℝ x y⟩
      · rw [hw]; exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    have hcard3 : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hxy, hzx.symm]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hdisj : (Bd : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨x, hx⟩ := hfiber L hL
    obtain ⟨y, hy⟩ := hfiber M hM
    have hzx : z 0 - z 1 = x := by
      have : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
      rwa [hx] at this
    have hzy : z 0 - z 1 = y := by
      have : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
      rwa [hy] at this
    exact hne (SetLike.coe_injective (hx.trans ((hzx.symm.trans hzy) ▸ hy.symm)))
  constructor
  · calc
      3 * Bd.card = ∑ _L ∈ Bd, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ L ∈ Bd, (pts L).card := Finset.sum_le_sum fun L hL => hge3 L (Finset.mem_filter.mp hL).1
      _ = (Bd.biUnion pts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card fun z hz => by
            obtain ⟨L, _, hzL⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hzL).1
  · intro p _hp
    refine Finset.card_le_one.mpr ?_
    intro L hL M hM
    obtain ⟨hLBd, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMBd, hpM⟩ := Finset.mem_filter.mp hM
    obtain ⟨x, hx⟩ := hfiber L hLBd
    obtain ⟨y, hy⟩ := hfiber M hMBd
    have hpx : p 0 - p 1 = x := by
      have : p ∈ (L : Set ℝ²) := hpL
      rwa [hx] at this
    have hpy : p 0 - p 1 = y := by
      have : p ∈ (M : Set ℝ²) := hpM
      rwa [hy] at this
    exact SetLike.coe_injective (hx.trans ((hpx.symm.trans hpy) ▸ hy.symm))
