import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1

/-! Direct proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R1.H3.R1.H1 (Kobayashi-Wall small-prime bound).
Credit: @tsik2011-dev -/

namespace Scratch_R3H2R1H3R1H1

open scoped BigOperators

private lemma pow_succ_div_le {B : ℕ} : ∀ m : ℕ, m < B →
    (((B : ℚ) + 1) / (B : ℚ)) ^ m ≤ (B : ℚ) / ((B : ℚ) - (m : ℚ))
  | 0, hm => by
    have hB : (B : ℚ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
    simp [div_self hB]
  | m + 1, hm => by
    have hm' : m < B := Nat.lt_of_succ_lt hm
    have ih := pow_succ_div_le m hm'
    have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
    have hd1 : (0 : ℚ) < (B : ℚ) - (m : ℚ) := by
      have : (m : ℚ) < (B : ℚ) := by exact_mod_cast hm'
      linarith
    have hd2 : (0 : ℚ) < (B : ℚ) - ((m + 1 : ℕ) : ℚ) := by
      have : ((m + 1 : ℕ) : ℚ) < (B : ℚ) := by exact_mod_cast hm
      linarith
    have hstep1 : (((B : ℚ) + 1) / (B : ℚ)) ^ (m + 1) ≤
        ((B : ℚ) / ((B : ℚ) - (m : ℚ))) * (((B : ℚ) + 1) / (B : ℚ)) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    have hcancel : ((B : ℚ) / ((B : ℚ) - (m : ℚ))) * (((B : ℚ) + 1) / (B : ℚ)) =
        ((B : ℚ) + 1) / ((B : ℚ) - (m : ℚ)) := by
      field_simp [hBpos.ne', hd1.ne']
    have hdiff : (B : ℚ) / ((B : ℚ) - ((m + 1 : ℕ) : ℚ)) - ((B : ℚ) + 1) / ((B : ℚ) - (m : ℚ)) =
        ((B : ℚ) * ((B : ℚ) - (m : ℚ)) - ((B : ℚ) + 1) * ((B : ℚ) - ((m + 1 : ℕ) : ℚ))) /
          (((B : ℚ) - ((m + 1 : ℕ) : ℚ)) * ((B : ℚ) - (m : ℚ))) := by
      field_simp [hd1.ne', hd2.ne']
    have hnonneg : 0 ≤ (B : ℚ) / ((B : ℚ) - ((m + 1 : ℕ) : ℚ)) -
        ((B : ℚ) + 1) / ((B : ℚ) - (m : ℚ)) := by
      rw [hdiff]
      refine div_nonneg ?_ (mul_nonneg hd2.le hd1.le)
      push_cast
      nlinarith
    linarith

theorem prove_h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1.H1 := by
  intro K S hSne hK hnot
  by_contra hnone
  have hall : ∀ z ∈ S, 600 * K ^ 2 + 1801 * K + 128 < z := by
    intro z hz
    by_contra hle
    exact hnone ⟨z, hz, by omega⟩
  have hm1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hK1 : 1 ≤ K := by omega
  have hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
    intro z hz
    have hgt := hall z hz
    have hsq0 : 0 ≤ 600 * K ^ 2 := Nat.zero_le _
    exact ⟨by omega, by omega⟩
  let B : ℕ := 600 * K
  have hBpos : (0 : ℚ) < (B : ℚ) := by
    dsimp [B]
    exact_mod_cast (by omega : 0 < 600 * K)
  have hprod_le : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ _z ∈ S, (((B : ℚ) + 1) / (B : ℚ)) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro z hz
      have hz_ge : S.card + 3 ≤ z := (hadm1 z hz).2
      have hz_q : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz_ge
      have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
      exact div_nonneg (by positivity) hden.le
    · intro z hz
      have hz_gt := hall z hz
      have hkm : K * S.card ≤ K ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left K hK
      have hnat_ineq : 600 * (K * S.card) + 1800 * K + S.card + 2 ≤ z := by omega
      have hq_ineq : 600 * ((K : ℚ) * (S.card : ℚ)) + 1800 * (K : ℚ) + (S.card : ℚ) + 2 ≤ (z : ℚ) := by
        exact_mod_cast hnat_ineq
      have hz_ge : S.card + 3 ≤ z := (hadm1 z hz).2
      have hz_q : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz_ge
      have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
      have hdiff : ((B : ℚ) + 1) / (B : ℚ) - ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) =
          (((B : ℚ) + 1) * ((z : ℚ) - 2 - (S.card : ℚ)) - ((z : ℚ) + 1) * (B : ℚ)) /
            ((B : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ))) := by
        field_simp [hBpos.ne', hden.ne']
      have hnonneg : 0 ≤ ((B : ℚ) + 1) / (B : ℚ) - ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
        rw [hdiff]
        refine div_nonneg ?_ (mul_nonneg hBpos.le hden.le)
        have hBeq : (B : ℚ) = 600 * (K : ℚ) := by dsimp [B]; push_cast; ring
        rw [hBeq]
        nlinarith
      linarith
  rw [Finset.prod_const] at hprod_le
  have hmB : S.card < B := by dsimp [B]; omega
  have htelesc := pow_succ_div_le S.card hmB
  have hBm_pos : (0 : ℚ) < (B : ℚ) - (S.card : ℚ) := by
    have : (S.card : ℚ) < (B : ℚ) := by exact_mod_cast hmB
    linarith
  have hfinal_diff : (2101 : ℚ) / 2097 - (B : ℚ) / ((B : ℚ) - (S.card : ℚ)) =
      (2101 * ((B : ℚ) - (S.card : ℚ)) - 2097 * (B : ℚ)) /
        (2097 * ((B : ℚ) - (S.card : ℚ))) := by
    field_simp [hBm_pos.ne']
  have hfinal_le : (B : ℚ) / ((B : ℚ) - (S.card : ℚ)) ≤ 2101 / 2097 := by
    have hnonneg : 0 ≤ (2101 : ℚ) / 2097 - (B : ℚ) / ((B : ℚ) - (S.card : ℚ)) := by
      rw [hfinal_diff]
      refine div_nonneg ?_ (by positivity)
      have hBeq : (B : ℚ) = 600 * (K : ℚ) := by dsimp [B]; push_cast; ring
      have hmK_q : (S.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
      have hK1_q : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK1
      rw [hBeq]
      linarith
    linarith
  exact hnot ⟨hadm1, hprod_le.trans (htelesc.trans hfinal_le)⟩

end Scratch_R3H2R1H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1.H1 :=
  Scratch_R3H2R1H3R1H1.prove_h1
