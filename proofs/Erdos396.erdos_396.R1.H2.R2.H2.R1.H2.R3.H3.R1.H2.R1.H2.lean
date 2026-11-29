import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

open scoped Classical

private lemma telescope_inv_sum (B k : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ Finset.Ioc B (B + k), (1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) =
      (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmem : B + k + 1 ∉ Finset.Ioc B (B + k) := by simp
    have hins : Finset.Ioc B (B + (k + 1)) = insert (B + k + 1) (Finset.Ioc B (B + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert hmem, ih]
    have hB0 : (B : ℚ) ≠ 0 := by positivity
    have hBk : ((B + k : ℕ) : ℚ) ≠ 0 := by positivity
    have hBk1 : ((B + k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have hcast : ((B + (k + 1) : ℕ) : ℚ) = ((B + k : ℕ) : ℚ) + 1 := by push_cast; ring
    have hcast2 : ((B + k + 1 : ℕ) : ℚ) = ((B + k : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [hcast, hcast2]
    have hsub1 : (((B + k : ℕ) : ℚ) + 1) - 1 = ((B + k : ℕ) : ℚ) := by ring
    rw [hsub1]
    field_simp [hB0, hBk, hBk1]
    ring

private lemma sum_inv_le (B S : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ Finset.Ioc B S, (1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) ≤ (1 : ℚ) / (B : ℚ) := by
  by_cases hBS : B ≤ S
  · have hEq : S = B + (S - B) := by omega
    rw [hEq, telescope_inv_sum B (S - B) hB]
    have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((B + (S - B) : ℕ) : ℚ) := by positivity
    linarith
  · have hemp : Finset.Ioc B S = ∅ := by
      ext x
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma hit_ap_card_le (T M i p : ℕ) (hMi : i + 1 < M)
    (hcop : Nat.Coprime (p ^ 2) M) :
    ((Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
  classical
  let H := (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)
  by_cases hne : H.Nonempty
  · let u₀ := H.min' hne
    have hu₀H : u₀ ∈ H := Finset.min'_mem H hne
    obtain ⟨_, q₀, hq₀⟩ := Finset.mem_filter.mp hu₀H
    have hinj : Set.InjOn (fun u => (u - u₀) / p ^ 2) ↑H := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hle₁ : u₀ ≤ u₁ := Finset.min'_le H u₁ hu₁
      have hle₂ : u₀ ≤ u₂ := Finset.min'_le H u₂ hu₂
      obtain ⟨_, q₁, hq₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨_, q₂, hq₂⟩ := Finset.mem_filter.mp hu₂
      have hsub₁ : M * (u₁ - u₀) = (M * (u₁ + 1) - 1 - i) - (M * (u₀ + 1) - 1 - i) := by
        have h1 : i + 1 ≤ M * (u₀ + 1) := by nlinarith
        have h2 : M * (u₀ + 1) ≤ M * (u₁ + 1) := Nat.mul_le_mul_left M (by omega)
        have h3 : M * (u₁ + 1) - M * (u₀ + 1) = M * (u₁ - u₀) := by
          rw [← Nat.mul_sub_left_distrib]
          congr 1
          omega
        omega
      have hsub₂ : M * (u₂ - u₀) = (M * (u₂ + 1) - 1 - i) - (M * (u₀ + 1) - 1 - i) := by
        have h1 : i + 1 ≤ M * (u₀ + 1) := by nlinarith
        have h2 : M * (u₀ + 1) ≤ M * (u₂ + 1) := Nat.mul_le_mul_left M (by omega)
        have h3 : M * (u₂ + 1) - M * (u₀ + 1) = M * (u₂ - u₀) := by
          rw [← Nat.mul_sub_left_distrib]
          congr 1
          omega
        omega
      have hdvd₁ : p ^ 2 ∣ u₁ - u₀ := by
        have hm₁ : p ^ 2 ∣ M * (u₁ - u₀) :=
          ⟨q₁ - q₀, by rw [hsub₁, hq₁, hq₀, ← Nat.mul_sub_left_distrib]⟩
        exact hcop.dvd_of_dvd_mul_left hm₁
      have hdvd₂ : p ^ 2 ∣ u₂ - u₀ := by
        have hm₂ : p ^ 2 ∣ M * (u₂ - u₀) :=
          ⟨q₂ - q₀, by rw [hsub₂, hq₂, hq₀, ← Nat.mul_sub_left_distrib]⟩
        exact hcop.dvd_of_dvd_mul_left hm₂
      have hmul₁ := Nat.mul_div_cancel' hdvd₁
      have hmul₂ := Nat.mul_div_cancel' hdvd₂
      have heq_sub : u₁ - u₀ = u₂ - u₀ := by rw [← hmul₁, ← hmul₂, heq]
      omega
    have hmaps : Set.MapsTo (fun u => (u - u₀) / p ^ 2) ↑H ↑(Finset.range (T / p ^ 2 + 1)) := by
      intro u hu
      have huT : u < T := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      simp only [Finset.mem_coe, Finset.mem_range]
      have hle : (u - u₀) / p ^ 2 ≤ T / p ^ 2 := Nat.div_le_div_right (by omega)
      omega
    have hcard := Finset.card_le_card_of_injOn (fun u => (u - u₀) / p ^ 2) hmaps hinj
    simpa using hcard
  · change H.card ≤ T / p ^ 2 + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro k hk C hC
  refine ⟨4 * C * (k + 1), fun B hB => ?_⟩
  have hBC : 4 * C * (k + 1) ≤ B := (le_max_left _ _).trans hB
  have hB2k : 2 * k ≤ B := (le_max_right _ _).trans hB
  have hBk : k + 1 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  let M := B.factorial ^ (k + 1)
  have hM_ge : k + 2 ≤ M := by
    have hB2 : 2 ≤ B := by omega
    have hfac : B ≤ B.factorial := Nat.self_le_factorial B
    have hpow : B.factorial ^ 2 ≤ M := Nat.pow_le_pow_right (by positivity) (by omega)
    nlinarith
  refine ⟨16 * C ^ 2 * (k + 1) ^ 2 * M + 1, fun T hT => ?_⟩
  let S := Nat.sqrt (M * T)
  let Pr := (Finset.Ioc B S).filter Nat.Prime
  let Bad := (Finset.range T).filter (fun u =>
    let n := M * (u + 1) - 1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)
  have hsub : Bad ⊆ (Finset.range (k + 1)).biUnion (fun i =>
      Pr.biUnion (fun p => (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))) := by
    intro u hu
    obtain ⟨huT, i, hik, p, hp, hBp, hp2d⟩ := Finset.mem_filter.mp hu
    have hu_lt : u < T := Finset.mem_range.mp huT
    have hpos : 0 < M * (u + 1) - 1 - i := by
      have : k + 2 ≤ M * (u + 1) := by nlinarith
      omega
    have hp2_le : p ^ 2 ≤ M * T := by
      have h1 : p ^ 2 ≤ M * (u + 1) - 1 - i := Nat.le_of_dvd hpos hp2d
      have h2 : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hpS : p ≤ S := Nat.le_sqrt.mpr (by nlinarith)
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hpS⟩, hp⟩,
      Finset.mem_filter.mpr ⟨huT, hp2d⟩⟩
  have hcard_nat : Bad.card ≤ (k + 1) * (∑ p ∈ Finset.Ioc B S, (T / p ^ 2)) + (k + 1) * S := by
    have hinner : ∀ i ∈ Finset.range (k + 1),
        (Pr.biUnion (fun p => (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card ≤
          (∑ p ∈ Finset.Ioc B S, (T / p ^ 2)) + S := by
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      calc (Pr.biUnion (fun p => (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card
          ≤ ∑ p ∈ Pr, ((Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Pr, (T / p ^ 2 + 1) := by
            apply Finset.sum_le_sum
            intro p hpPr
            obtain ⟨hpIoc, hp⟩ := Finset.mem_filter.mp hpPr
            have hBp : B < p := (Finset.mem_Ioc.mp hpIoc).1
            have hndvd : ¬ p ∣ B.factorial := fun hd => by
              have := hp.dvd_factorial.mp hd
              omega
            have hcop : Nat.Coprime (p ^ 2) M :=
              ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left 2).pow_right (k + 1)
            exact hit_ap_card_le T M i p (by omega) hcop
        _ = (∑ p ∈ Pr, (T / p ^ 2)) + Pr.card := by
            rw [Finset.sum_add_distrib]
            simp
        _ ≤ (∑ p ∈ Finset.Ioc B S, (T / p ^ 2)) + S := by
            have hs1 : ∑ p ∈ Pr, (T / p ^ 2) ≤ ∑ p ∈ Finset.Ioc B S, (T / p ^ 2) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            have hs2 : Pr.card ≤ S := by
              have hc1 : Pr.card ≤ (Finset.Ioc B S).card := Finset.card_le_card (Finset.filter_subset _ _)
              rw [Nat.card_Ioc] at hc1
              omega
            omega
    calc Bad.card
        ≤ ((Finset.range (k + 1)).biUnion (fun i =>
            Pr.biUnion (fun p => (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (Pr.biUnion (fun p => (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), ((∑ p ∈ Finset.Ioc B S, (T / p ^ 2)) + S) :=
          Finset.sum_le_sum hinner
      _ = (k + 1) * (∑ p ∈ Finset.Ioc B S, (T / p ^ 2)) + (k + 1) * S := by
          simp [Nat.mul_add]
  have hS_bound : 4 * C * (k + 1) * S ≤ T := by
    have hS2 : S * S ≤ M * T := Nat.sqrt_le (M * T)
    have hsq : (4 * C * (k + 1) * S) * (4 * C * (k + 1) * S) < T * T := by
      calc (4 * C * (k + 1) * S) * (4 * C * (k + 1) * S)
          = 16 * C ^ 2 * (k + 1) ^ 2 * (S * S) := by ring
        _ ≤ 16 * C ^ 2 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ hS2
        _ = (16 * C ^ 2 * (k + 1) ^ 2 * M) * T := by ring
        _ < T * T := Nat.mul_lt_mul_of_pos_right hT (by omega)
    nlinarith
  have hsum_rat : ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) := by
    have h2 : ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ) ≤
        ∑ p ∈ Finset.Ioc B S, (T : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : 2 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
      have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
        linarith
      have hdiv_le : ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / ((p : ℚ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self T (p ^ 2)
      have hden_le : ((p : ℚ) - 1) * (p : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
      have hfrac_le : (T : ℚ) / ((p : ℚ) ^ 2) ≤ (T : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      calc ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / ((p : ℚ) ^ 2) := hdiv_le
        _ ≤ (T : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) := hfrac_le
        _ = (T : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) := by ring
    have h3 : ∑ p ∈ Finset.Ioc B S, (T : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) ≤
        (T : ℚ) * ((1 : ℚ) / (B : ℚ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_le B S hB1) (by positivity)
    exact h2.trans h3
  have hfinal_rat : ((C * Bad.card : ℕ) : ℚ) ≤ (T : ℚ) := by
    have hc_rat : (Bad.card : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ) +
        ((k + 1 : ℕ) : ℚ) * (S : ℚ) := by
      exact_mod_cast hcard_nat
    have hBC_rat : (4 : ℚ) * (C : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ (B : ℚ) := by exact_mod_cast hBC
    have hB_pos : (0 : ℚ) < (B : ℚ) := by positivity
    have hp1_rat : (C : ℚ) * (((k + 1 : ℕ) : ℚ) * ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ)) ≤
        (T : ℚ) / 4 := by
      have hmul : (C : ℚ) * (((k + 1 : ℕ) : ℚ) * ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ)) ≤
          (C : ℚ) * (((k + 1 : ℕ) : ℚ) * ((T : ℚ) * ((1 : ℚ) / (B : ℚ)))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_rat (by positivity)) (by positivity)
      have hdiv4 : (C : ℚ) * (((k + 1 : ℕ) : ℚ) * ((T : ℚ) * ((1 : ℚ) / (B : ℚ)))) ≤ (T : ℚ) / 4 := by
        rw [show (C : ℚ) * (((k + 1 : ℕ) : ℚ) * ((T : ℚ) * ((1 : ℚ) / (B : ℚ)))) =
          ((C : ℚ) * ((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (B : ℚ) by ring]
        rw [div_le_div_iff₀ hB_pos (by norm_num)]
        nlinarith
      exact hmul.trans hdiv4
    have hp2_rat : (C : ℚ) * (((k + 1 : ℕ) : ℚ) * (S : ℚ)) ≤ (T : ℚ) / 4 := by
      have hs_r : (4 : ℚ) * (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (S : ℚ) ≤ (T : ℚ) := by
        exact_mod_cast hS_bound
      linarith
    have hpush : ((C * Bad.card : ℕ) : ℚ) = (C : ℚ) * (Bad.card : ℚ) := by push_cast; ring
    rw [hpush]
    have htot : (C : ℚ) * (Bad.card : ℚ) ≤
        (C : ℚ) * (((k + 1 : ℕ) : ℚ) * ∑ p ∈ Finset.Ioc B S, ((T / p ^ 2 : ℕ) : ℚ)) +
        (C : ℚ) * (((k + 1 : ℕ) : ℚ) * (S : ℚ)) := by
      have := mul_le_mul_of_nonneg_left hc_rat (Nat.cast_nonneg C)
      linarith
    linarith
  exact_mod_cast hfinal_rat
