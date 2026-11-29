import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R3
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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro η hη
  let N : ℕ := max 1 (Nat.ceil (2 / η) + 1)
  refine ⟨N, fun W1 W2 W3 _ _ _ hN T hTcard hTmem hTinj => ?_⟩
  let Th := T.filter (fun e => e.1 1 = e.2.1 1)
  let T' := T.filter (fun e => e.1 1 ≠ e.2.1 1)
  have hsub : T ⊆ Th ∪ T' := by
    intro e he
    by_cases h1 : e.1 1 = e.2.1 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h1⟩)
  have hTh_le : Th.card ≤ (W1 ∪ W2 ∪ W3).card := by
    have hmap : ∀ e ∈ Th, e.1 ∈ W1 ∪ W2 ∪ W3 := fun e he =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (hTmem e (Finset.mem_filter.mp he).1).1)
    have hinj1 : (Th : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => e.1) := by
      intro a ha b hb heq
      dsimp only at heq
      obtain ⟨haT, ha1⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hb1⟩ := Finset.mem_filter.mp hb
      have hane : a.1 ≠ a.2.1 := fun h => (hTmem a haT).2.2.2.2.1 (congrArg (fun x : ℝ² => x 0) h)
      have hbne : b.1 ≠ b.2.1 := fun h => (hTmem b hbT).2.2.2.2.1 (congrArg (fun x : ℝ² => x 0) h)
      have hla := horizontal_line_eq hane ha1
      have hlb := horizontal_line_eq hbne hb1
      have hline : line[ℝ, a.1, a.2.1] = line[ℝ, b.1, b.2.1] :=
        SetLike.coe_injective (by rw [hla, hlb, heq])
      exact hTinj haT hbT hline
    exact Finset.card_le_card_of_injOn (fun e => e.1) hmap hinj1
  have hcard : (T.card : ℝ) ≤ (Th.card : ℝ) + (T'.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Th T')
  have hThR : (Th.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) := by exact_mod_cast hTh_le
  have hm_pos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by
    have : 1 ≤ (W1 ∪ W2 ∪ W3).card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < (W1 ∪ W2 ∪ W3).card by omega)
  have hm_ge : 2 / η ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) := by
    have hc : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / η) ≤ (W1 ∪ W2 ∪ W3).card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have h2le : (2 : ℝ) ≤ η * ((W1 ∪ W2 ∪ W3).card : ℝ) := by
    have := (div_le_iff₀ hη).mp hm_ge
    linarith
  have hlin : ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 := by nlinarith
  refine ⟨T', Finset.filter_subset _ T, by linarith, ?_⟩
  intro e he
  obtain ⟨heT, hne12⟩ := Finset.mem_filter.mp he
  obtain ⟨_, _, _, hcol, hx12, hx13, hx23⟩ := hTmem e heT
  refine ⟨hne12, ?_, ?_⟩
  · intro he13
    have hne : e.1 ≠ e.2.2 := fun h => hx13 (congrArg (fun x : ℝ² => x 0) h)
    have hline : line[ℝ, e.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ e.1 e.2.1) hcol hne
    have hmem : e.2.1 ∈ (line[ℝ, e.1, e.2.2] : Set ℝ²) := hline ▸ right_mem_affineSpan_pair ℝ e.1 e.2.1
    rw [horizontal_line_eq hne he13] at hmem
    exact hne12 hmem.symm
  · intro he23
    have hne : e.2.1 ≠ e.2.2 := fun h => hx23 (congrArg (fun x : ℝ² => x 0) h)
    have hline : line[ℝ, e.2.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ e.1 e.2.1) hcol hne
    have hmem : e.1 ∈ (line[ℝ, e.2.1, e.2.2] : Set ℝ²) := hline ▸ left_mem_affineSpan_pair ℝ e.1 e.2.1
    rw [horizontal_line_eq hne he23] at hmem
    exact hne12 hmem
