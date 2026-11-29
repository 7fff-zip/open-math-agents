import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3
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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3.H1 := by
  intro S T hInj hnv
  let Td := T.filter (fun t => (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1)
  have hmap : ∀ t ∈ Td, (t.1 : ℝ²) ∈ S := fun t _ => t.1.2
  have hinj1 : (Td : Set (S × S × S)).InjOn (fun t => (t.1 : ℝ²)) := by
    intro a ha b hb heq
    dsimp only at heq
    obtain ⟨haT, had⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hbd⟩ := Finset.mem_filter.mp hb
    have hane : (a.1 : ℝ²) ≠ (a.2.1 : ℝ²) := fun h => hnv a haT (congrArg (fun x : ℝ² => x 0) h)
    have hbne : (b.1 : ℝ²) ≠ (b.2.1 : ℝ²) := fun h => hnv b hbT (congrArg (fun x : ℝ² => x 0) h)
    have hla : (line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] : Set ℝ²) =
        {z : ℝ² | z 0 - z 1 = (a.1 : ℝ²) 0 - (a.1 : ℝ²) 1} := diag_line_eq hane had
    have hlb : (line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] : Set ℝ²) =
        {z : ℝ² | z 0 - z 1 = (b.1 : ℝ²) 0 - (b.1 : ℝ²) 1} := diag_line_eq hbne hbd
    have hline_eq : line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] :=
      SetLike.coe_injective (by rw [hla, hlb, heq])
    exact hInj haT hbT hline_eq
  exact Finset.card_le_card_of_injOn (fun t => (t.1 : ℝ²)) hmap hinj1
