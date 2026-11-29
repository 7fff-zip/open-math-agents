import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3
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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro ρ hρ
  let N : ℕ := max 1 (Nat.ceil (2 / ρ) + 1)
  refine ⟨N, fun S hN T hTcard hTinj hnv => ?_⟩
  let Th := T.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  let T' := T.filter (fun e => (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1)
  have hsub : T ⊆ Th ∪ T' := by
    intro e he
    by_cases h1 : (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h1⟩)
  have hTh_le : Th.card ≤ S.card := by
    have hmap : ∀ e ∈ Th, (e.1 : ℝ²) ∈ S := fun e _ => e.1.2
    have hinj1 : (Th : Set (S × S × S)).InjOn (fun e => (e.1 : ℝ²)) := by
      intro a ha b hb heq
      dsimp only at heq
      obtain ⟨haT, ha1⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hb1⟩ := Finset.mem_filter.mp hb
      have hane : (a.1 : ℝ²) ≠ (a.2.1 : ℝ²) := fun h => hnv a haT (congrArg (fun x : ℝ² => x 0) h)
      have hbne : (b.1 : ℝ²) ≠ (b.2.1 : ℝ²) := fun h => hnv b hbT (congrArg (fun x : ℝ² => x 0) h)
      have hla := horizontal_line_eq hane ha1
      have hlb := horizontal_line_eq hbne hb1
      have hline : line[ℝ, (a.1 : ℝ²), (a.2.1 : ℝ²)] = line[ℝ, (b.1 : ℝ²), (b.2.1 : ℝ²)] :=
        SetLike.coe_injective (by rw [hla, hlb, heq])
      exact hTinj haT hbT hline
    exact Finset.card_le_card_of_injOn (fun e => (e.1 : ℝ²)) hmap hinj1
  have hcard : (T.card : ℝ) ≤ (Th.card : ℝ) + (T'.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Th T')
  have hThR : (Th.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hTh_le
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans hN
    exact_mod_cast (show 0 < S.card by omega)
  have hs_ge : 2 / ρ ≤ (S.card : ℝ) := by
    have hc : 2 / ρ ≤ (Nat.ceil (2 / ρ) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / ρ) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans hN)
    exact hc.trans (by exact_mod_cast hle)
  have h2le : (2 : ℝ) ≤ ρ * (S.card : ℝ) := by
    have := (div_le_iff₀ hρ).mp hs_ge
    linarith
  have hlin : (S.card : ℝ) ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  exact ⟨T', Finset.filter_subset _ T, by linarith, fun e he => (Finset.mem_filter.mp he).2⟩
