import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R3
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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro S T hInj hnv
  let Th := T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1)
  have hmap : ∀ t ∈ Th, (t.1 : ℝ²) ∈ S := fun t _ => t.1.2
  have hinj1 : (Th : Set (S × S × S)).InjOn (fun t => (t.1 : ℝ²)) := by
    intro a ha b hb heq
    dsimp only at heq
    obtain ⟨haT, ha1⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hb1⟩ := Finset.mem_filter.mp hb
    have hane : (a.1 : ℝ²) ≠ (a.2.1 : ℝ²) := fun h => hnv a haT (congrArg (fun x : ℝ² => x 0) h)
    have hbne : (b.1 : ℝ²) ≠ (b.2.1 : ℝ²) := fun h => hnv b hbT (congrArg (fun x : ℝ² => x 0) h)
    have hla : (line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] : Set ℝ²) = {z : ℝ² | z 1 = (a.1 : ℝ²) 1} :=
      horizontal_line_eq hane ha1
    have hlb : (line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] : Set ℝ²) = {z : ℝ² | z 1 = (b.1 : ℝ²) 1} :=
      horizontal_line_eq hbne hb1
    have hline_eq : line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] :=
      SetLike.coe_injective (by rw [hla, hlb, heq])
    exact hInj haT hbT hline_eq
  exact Finset.card_le_card_of_injOn (fun t => (t.1 : ℝ²)) hmap hinj1
