import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R3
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

private lemma star_axis_le_one (k : Fin 2) (S : Finset ℝ²) (p : ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (A.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a k = b k)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro L hL M hM
  obtain ⟨hLA, a, _, b, _, haL, hbL, hab, hak⟩ := Finset.mem_filter.mp hL
  obtain ⟨hMA, c, _, d, _, hcM, hdM, hcd, hck⟩ := Finset.mem_filter.mp hM
  obtain ⟨hpL, ⟨u, _, v, _, _, rfl⟩, _⟩ := hA L hLA
  obtain ⟨hpM, ⟨u', _, v', _, _, rfl⟩, _⟩ := hA M hMA
  have hLeq : (line[ℝ, u, v] : Set ℝ²) = {z : ℝ² | z k = a k} :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab) ▸ axis_line_eq k hab hak
  have hMeq : (line[ℝ, u', v'] : Set ℝ²) = {z : ℝ² | z k = c k} :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hcM hdM hcd) ▸ axis_line_eq k hcd hck
  have hpa : p k = a k := by
    have : p ∈ (line[ℝ, u, v] : Set ℝ²) := hpL
    rwa [hLeq] at this
  have hpc : p k = c k := by
    have : p ∈ (line[ℝ, u', v'] : Set ℝ²) := hpM
    rwa [hMeq] at this
  exact SetLike.coe_injective (hLeq.trans ((hpa.symm.trans hpc) ▸ hMeq.symm))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R3.H1 := by
  intro S p A hA
  let Av := A.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a 0 = b 0)
  let Ah := A.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a 1 = b 1)
  let A' := A.filter (fun L => ∀ a ∈ S, ∀ b ∈ S, a ∈ L → b ∈ L → a ≠ b → a 0 ≠ b 0 ∧ a 1 ≠ b 1)
  have hsub : A ⊆ Av ∪ Ah ∪ A' := by
    intro L hL
    by_cases h0 : ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a 0 = b 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h0⟩))
    · by_cases h1 : ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a 1 = b 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h1⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
        intro a ha b hb haL hbL hab
        exact ⟨fun e0 => h0 ⟨a, ha, b, hb, haL, hbL, hab, e0⟩,
          fun e1 => h1 ⟨a, ha, b, hb, haL, hbL, hab, e1⟩⟩
  have hcard : A.card ≤ Av.card + Ah.card + A'.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le (Av ∪ Ah) A').trans (Nat.add_le_add_right (Finset.card_union_le Av Ah) _))
  have hv : Av.card ≤ 1 := star_axis_le_one 0 S p A hA
  have hh : Ah.card ≤ 1 := star_axis_le_one 1 S p A hA
  refine ⟨A', Finset.filter_subset _ A, by omega, fun L hL => (Finset.mem_filter.mp hL).2⟩
