import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3
import Mathlib

namespace OMA.P_Erdos101_erdos_101_R10_H2_R3_H1

open Finset
open scoped BigOperators Classical

/- ### 3. Erdos101.R10.H2.R3.H1 (90 pts, #67392) -/

theorem test_101_r10_h2_r3_h1 :
    ∀ U : Finset (Fin 3 → ℝ), 2 ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) ∈ U →
      ∃ lam : ℝ, 0 < lam ∧
        let dil : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u =>
          let x := lam * (u 0 / (1 - u 2))
          let y := lam * (u 1 / (1 - u 2))
          let d := x ^ 2 + y ^ 2 + 1
          ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]
        U.card / 2 ≤ ((U.image dil).filter (fun u => u 2 ≤ 0)).card ∧
        U.card / 2 ≤ ((U.image dil).filter (fun u => 0 ≤ u 2)).card := by
  intro U hU2 hUsph hsouth
  -- Stereographic squared radius rsq(u) = (u 0 / (1 - u 2))^2 + (u 1 / (1 - u 2))^2
  let rsq (u : Fin 3 → ℝ) : ℝ := (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2
  have hrsq_nn : ∀ u, 0 ≤ rsq u := fun u => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrsq_zero_iff : ∀ u ∈ U, rsq u = 0 ↔ u = ![(0 : ℝ), 0, -1] := by
    intro u hu
    obtain ⟨hnorm, hlt1⟩ := hUsph u hu
    have h1u : 1 - u 2 ≠ 0 := by linarith
    constructor
    · intro h0
      have ha : (u 0 / (1 - u 2)) ^ 2 = 0 := by nlinarith [sq_nonneg (u 0 / (1 - u 2)), sq_nonneg (u 1 / (1 - u 2))]
      have hb : (u 1 / (1 - u 2)) ^ 2 = 0 := by nlinarith [sq_nonneg (u 0 / (1 - u 2)), sq_nonneg (u 1 / (1 - u 2))]
      have hu0 : u 0 = 0 := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp ha)).resolve_right h1u
      have hu1 : u 1 = 0 := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hb)).resolve_right h1u
      have hu2 : u 2 = -1 := by
        rw [hu0, hu1] at hnorm
        nlinarith
      ext i; fin_cases i <;> simp [hu0, hu1, hu2]
    · intro heq; subst heq; simp [rsq]
  -- Sort U by rsq ascending via mergeSort
  let L := U.toList.mergeSort (fun a b => decide (rsq a ≤ rsq b))
  have hperm : L.Perm U.toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList U)
  have hlen : L.length = U.card := by rw [hperm.length_eq, Finset.length_toList]
  have hpair : L.Pairwise (fun a b => rsq a ≤ rsq b) := by
    have hs := List.pairwise_mergeSort (le := fun a b => decide (rsq a ≤ rsq b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (rsq a) (rsq b))
      U.toList
    exact hs.imp fun h => of_decide_eq_true h
  let k : ℕ := U.card / 2
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hk_lt : k < L.length := by dsimp [k]; omega
  let umed : Fin 3 → ℝ := L[k]'hk_lt
  have humed_mem : umed ∈ U := by
    have : umed ∈ L := List.getElem_mem hk_lt
    exact Finset.mem_toList.mp (hperm.subset this)
  -- Since index 0 < k, L[0] ≠ L[k], and rsq L[0] ≤ rsq L[k], so rsq umed > 0!
  have hmed_pos : 0 < rsq umed := by
    by_contra hle
    have h0 : rsq umed = 0 := le_antisymm (not_lt.mp hle) (hrsq_nn umed)
    have h0_le : rsq (L[0]'(by omega)) ≤ rsq umed :=
      List.pairwise_iff_getElem.mp hpair 0 k (by omega) hk_lt (by omega)
    have hL0_zero : rsq (L[0]'(by omega)) = 0 :=
      le_antisymm (h0_le.trans h0.le) (hrsq_nn _)
    have hL0_mem : L[0]'(by omega) ∈ U :=
      Finset.mem_toList.mp (hperm.subset (List.getElem_mem (by omega)))
    have eq1 : umed = ![(0 : ℝ), 0, -1] := (hrsq_zero_iff umed humed_mem).mp h0
    have eq2 : L[0]'(by omega) = ![(0 : ℝ), 0, -1] := (hrsq_zero_iff _ hL0_mem).mp hL0_zero
    have heq : L[0]'(by omega) = L[k]'hk_lt := eq2.trans eq1.symm
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hidx : (⟨0, by omega⟩ : Fin L.length) = ⟨k, hk_lt⟩ := hinj heq
    have : 0 = k := Fin.mk.inj hidx
    omega
  let lam : ℝ := (Real.sqrt (rsq umed))⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr (Real.sqrt_pos.mpr hmed_pos)
  refine ⟨lam, hlam_pos, ?_⟩
  intro dil
  -- Show dil is injective on U!
  have hdil_inj : Set.InjOn dil (U : Set (Fin 3 → ℝ)) := by
    intro u hu v hv heq
    obtain ⟨hun, hult⟩ := hUsph u hu
    obtain ⟨hvn, hvlt⟩ := hUsph v hv
    have h1u : 1 - u 2 ≠ 0 := by linarith
    have h1v : 1 - v 2 ≠ 0 := by linarith
    let xu := lam * (u 0 / (1 - u 2)); let yu := lam * (u 1 / (1 - u 2)); let du := xu ^ 2 + yu ^ 2 + 1
    let xv := lam * (v 0 / (1 - v 2)); let yv := lam * (v 1 / (1 - v 2)); let dv := xv ^ 2 + yv ^ 2 + 1
    have hdu : 0 < du := by positivity
    have hdv : 0 < dv := by positivity
    have h0 : 2 * xu / du = 2 * xv / dv := by
      have := congr_fun heq 0; simpa [dil, xu, yu, du, xv, yv, dv] using this
    have h1 : 2 * yu / du = 2 * yv / dv := by
      have := congr_fun heq 1; simpa [dil, xu, yu, du, xv, yv, dv] using this
    have h2 : (xu ^ 2 + yu ^ 2 - 1) / du = (xv ^ 2 + yv ^ 2 - 1) / dv := by
      have := congr_fun heq 2; simpa [dil, xu, yu, du, xv, yv, dv] using this
    have h1sub : 1 - (xu ^ 2 + yu ^ 2 - 1) / du = 2 / du := by
      dsimp only [du]; field_simp; ring
    have h1sub' : 1 - (xv ^ 2 + yv ^ 2 - 1) / dv = 2 / dv := by
      dsimp only [dv]; field_simp; ring
    have hdu_eq_dv : du = dv := by
      have : 2 / du = 2 / dv := by linarith
      have hdun : du ≠ 0 := ne_of_gt hdu
      have hdvn : dv ≠ 0 := ne_of_gt hdv
      field_simp at this; linarith
    have hxu_eq : xu = xv := by
      rw [hdu_eq_dv] at h0
      have hdvn : dv ≠ 0 := ne_of_gt hdv
      field_simp at h0; linarith
    have hyu_eq : yu = yv := by
      rw [hdu_eq_dv] at h1
      have hdvn : dv ≠ 0 := ne_of_gt hdv
      field_simp at h1; linarith
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hx_raw : u 0 / (1 - u 2) = v 0 / (1 - v 2) := mul_left_cancel₀ hlam_ne hxu_eq
    have hy_raw : u 1 / (1 - u 2) = v 1 / (1 - v 2) := mul_left_cancel₀ hlam_ne hyu_eq
    have hsum_raw : (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2 = (1 + u 2) / (1 - u 2) := by
      rw [div_pow, div_pow, ← add_div]
      have hsq : u 0 ^ 2 + u 1 ^ 2 = (1 + u 2) * (1 - u 2) := by linear_combination hun
      rw [hsq, sq, mul_div_mul_right _ _ h1u]
    have hsum_raw' : (v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 = (1 + v 2) / (1 - v 2) := by
      rw [div_pow, div_pow, ← add_div]
      have hsq : v 0 ^ 2 + v 1 ^ 2 = (1 + v 2) * (1 - v 2) := by linear_combination hvn
      rw [hsq, sq, mul_div_mul_right _ _ h1v]
    have hfrac_eq : (1 + u 2) / (1 - u 2) = (1 + v 2) / (1 - v 2) := by
      rw [← hsum_raw, ← hsum_raw', hx_raw, hy_raw]
    have hu2_eq : u 2 = v 2 := by
      have hcross : (1 + u 2) * (1 - v 2) = (1 + v 2) * (1 - u 2) := by
        exact (div_eq_div_iff h1u h1v).mp hfrac_eq
      linarith only [hcross]
    have hu0_eq : u 0 = v 0 := by
      rw [hu2_eq] at hx_raw
      exact (div_left_inj' h1v).mp hx_raw
    have hu1_eq : u 1 = v 1 := by
      rw [hu2_eq] at hy_raw
      exact (div_left_inj' h1v).mp hy_raw
    ext i; fin_cases i <;> simp [hu0_eq, hu1_eq, hu2_eq]
  -- Sign of (dil u) 2 matches rsq u vs rsq umed
  have hsign_le : ∀ u ∈ U, rsq u ≤ rsq umed → (dil u) 2 ≤ 0 := by
    intro u _ hle
    simp only [dil, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hden : 0 < (lam * (u 0 / (1 - u 2))) ^ 2 + (lam * (u 1 / (1 - u 2))) ^ 2 + 1 := by positivity
    rw [div_nonpos_iff]; right
    refine ⟨?_, hden.le⟩
    have hsq : lam ^ 2 * rsq umed = 1 := by
      dsimp only [lam]
      rw [inv_pow, Real.sq_sqrt hmed_pos.le, inv_mul_cancel₀ (ne_of_gt hmed_pos)]
    have hnum : (lam * (u 0 / (1 - u 2))) ^ 2 + (lam * (u 1 / (1 - u 2))) ^ 2 = lam ^ 2 * rsq u := by
      dsimp only [rsq]; ring
    nlinarith [sq_nonneg lam]
  have hsign_ge : ∀ u ∈ U, rsq umed ≤ rsq u → 0 ≤ (dil u) 2 := by
    intro u _ hge
    simp only [dil, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hden : 0 < (lam * (u 0 / (1 - u 2))) ^ 2 + (lam * (u 1 / (1 - u 2))) ^ 2 + 1 := by positivity
    rw [div_nonneg_iff]; left
    refine ⟨?_, hden.le⟩
    have hsq : lam ^ 2 * rsq umed = 1 := by
      dsimp only [lam]
      rw [inv_pow, Real.sq_sqrt hmed_pos.le, inv_mul_cancel₀ (ne_of_gt hmed_pos)]
    have hnum : (lam * (u 0 / (1 - u 2))) ^ 2 + (lam * (u 1 / (1 - u 2))) ^ 2 = lam ^ 2 * rsq u := by
      dsimp only [rsq]; ring
    nlinarith [sq_nonneg lam]
  have hcard_le : k ≤ (U.filter (fun u => rsq u ≤ rsq umed)).card := by
    let S1 : Finset (Fin L.length) := Finset.univ.filter (fun i : Fin L.length => i.1 < k)
    have hS1_card : S1.card = k := by
      have : S1.card = (Finset.range k).card :=
        Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [this, Finset.card_range]
    rw [← hS1_card]
    have hinj : Set.InjOn (fun i : Fin L.length => L[i]) (S1 : Set (Fin L.length)) := by
      intro i _ j _ h; exact List.nodup_iff_injective_getElem.mp hnd h
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_toList.mp (hperm.subset (List.getElem_mem i.2)), ?_⟩
    exact List.pairwise_iff_getElem.mp hpair i.1 k i.2 hk_lt hilt
  have hcard_ge : U.card - k ≤ (U.filter (fun u => rsq umed ≤ rsq u)).card := by
    let S2 : Finset (Fin L.length) := Finset.univ.filter (fun i : Fin L.length => k ≤ i.1)
    have hS2_card : S2.card = U.card - k := by
      have : S2.card = (Finset.Ico k L.length).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      rw [this, Nat.card_Ico, hlen]
    rw [← hS2_card]
    have hinj : Set.InjOn (fun i : Fin L.length => L[i]) (S2 : Set (Fin L.length)) := by
      intro i _ j _ h; exact List.nodup_iff_injective_getElem.mp hnd h
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hige : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_toList.mp (hperm.subset (List.getElem_mem i.2)), ?_⟩
    rcases eq_or_lt_of_le hige with heq | hlt
    · have : i = ⟨k, hk_lt⟩ := Fin.ext heq.symm; rw [this]; exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair k i.1 hk_lt i.2 hlt
  constructor
  · calc U.card / 2 = k := rfl
      _ ≤ (U.filter (fun u => rsq u ≤ rsq umed)).card := hcard_le
      _ = ((U.filter (fun u => rsq u ≤ rsq umed)).image dil).card :=
          (Finset.card_image_of_injOn (hdil_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ U)))).symm
      _ ≤ ((U.image dil).filter (fun u => u 2 ≤ 0)).card := by
          refine Finset.card_le_card fun w hw => ?_
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          rw [Finset.mem_filter] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem dil hu.1, hsign_le u hu.1 hu.2⟩
  · calc U.card / 2 ≤ U.card - k := by dsimp [k]; omega
      _ ≤ (U.filter (fun u => rsq umed ≤ rsq u)).card := hcard_ge
      _ = ((U.filter (fun u => rsq umed ≤ rsq u)).image dil).card :=
          (Finset.card_image_of_injOn (hdil_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ U)))).symm
      _ ≤ ((U.image dil).filter (fun u => 0 ≤ u 2)).card := by
          refine Finset.card_le_card fun w hw => ?_
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          rw [Finset.mem_filter] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem dil hu.1, hsign_ge u hu.1 hu.2⟩

end OMA.P_Erdos101_erdos_101_R10_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3.H1 :=
  OMA.P_Erdos101_erdos_101_R10_H2_R3_H1.test_101_r10_h2_r3_h1
