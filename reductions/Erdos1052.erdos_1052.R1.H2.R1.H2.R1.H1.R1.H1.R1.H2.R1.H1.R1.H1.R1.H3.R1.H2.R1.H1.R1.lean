import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Eliminates the entire upper range `q ∈ [33200000, 47162223)` unconditionally via mod-105
Cunningham fiber weights and the quadratic admissibility-cardinality bound, upgrades the
2-adic valuation for `q ≥ 200000` to `64 ∣ padicValNat 2 n` (`64 ≤ padicValNat 2 n`,
`padicValNat 2 n % 8192 ≠ 4096`), and traps the second least repeated prime `w ∈ S` (`q < w`)
into finite intervals across three strengthened sub-families `H1`, `H2`, `H3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

section Helpers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.Erdos1052C21

-- 1. Fermat 2-adic valuation upgrade

set_option maxRecDepth 16000 in
lemma fermat12_114689 :
    Nat.Prime 114689 ∧ 114689 % 3 = 2 ∧ 114689 ∣ Nat.fermatNumber 12 := by
  refine ⟨by norm_num, by decide, ?_⟩
  decide +kernel

lemma val2_upgrade {n q : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (h48 : 48 ≤ padicValNat 2 n)
    (hqlo : 126943 ≤ q) (hmin : ∀ r ∈ S, q ≤ r) :
    64 ∣ padicValNat 2 n ∧ 64 ≤ padicValNat 2 n ∧ padicValNat 2 n % 8192 ≠ 4096 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨k, t, ht, hrep⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : padicValNat 2 n ≠ 0)
  have hk4 : 4 ≤ k := by
    by_contra hlt
    obtain ⟨u, rfl⟩ := ht
    interval_cases k <;> norm_num at hrep <;> omega
  have hk_ne4 : k ≠ 4 := by
    rintro rfl
    have hm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.FermatKernel.mem_of_fermat_dvd
      hu h2 h5 hS hge (by decide) hrep ht (by norm_num : Nat.Prime 65537) (by decide) (by decide)
    have := hmin 65537 hm
    omega
  have hk_ne5 : k ≠ 5 := by
    rintro rfl
    obtain ⟨u, rfl⟩ := ht
    norm_num at hrep
    omega
  have hk6 : 6 ≤ k := by omega
  have hd64 : 64 ∣ padicValNat 2 n := by
    rw [hrep]
    exact (show 64 ∣ 2 ^ k from ⟨2 ^ (k - 6), by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]; congr 1; omega⟩).mul_right t
  refine ⟨hd64, by omega, ?_⟩
  intro h4096
  let t12 := 2 * (padicValNat 2 n / 8192) + 1
  have ht12 : Odd t12 := ⟨_, rfl⟩
  have hrep12 : padicValNat 2 n = 2 ^ 12 * t12 := by dsimp [t12]; omega
  obtain ⟨hp11, hm11, hd11⟩ := fermat12_114689
  have hm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.FermatKernel.mem_of_fermat_dvd
    hu h2 h5 hS hge (by decide) hrep12 ht12 hp11 hm11 hd11
  have := hmin 114689 hm
  omega


-- 3. Second least repeated prime localization

lemma second_prime_of_prod {q q0 M : ℕ} {S : Finset ℕ}
    (hq0 : 0 < q0) (hqge : q0 ≤ q) (hM0 : 0 < M)
    (hqS : q ∈ S) (hmin : ∀ r ∈ S, q ≤ r)
    (hcard2 : 2 ≤ S.card) (hcard298 : S.card ≤ 298)
    (hprod : (31653 / 31652 : ℚ) < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hcap : (1 + 5 / (q0 : ℚ)) * (1 + 5 / (M : ℚ)) ^ 297 ≤ 31653 / 31652) :
    ∃ w ∈ S, q < w ∧ w < M ∧ ∀ r ∈ S, r ≠ q → w ≤ r := by
  have hne : (S.erase q).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hqS]; omega)
  let w := (S.erase q).min' hne
  have hw_er : w ∈ S.erase q := Finset.min'_mem _ hne
  obtain ⟨hw_ne, hwS⟩ := Finset.mem_erase.mp hw_er
  have hw_gt : q < w := lt_of_le_of_ne (hmin w hwS) hw_ne.symm
  have hw_min : ∀ r ∈ S, r ≠ q → w ≤ r := fun r hr hrne =>
    Finset.min'_le _ r (Finset.mem_erase.mpr ⟨hrne, hr⟩)
  refine ⟨w, hwS, hw_gt, ?_, hw_min⟩
  by_contra hgeM
  have hMw : M ≤ w := by omega
  have hsplit := (Finset.mul_prod_erase S (fun z => (1 + 5 / (z : ℚ))) hqS).symm
  have hq_le : 1 + 5 / (q : ℚ) ≤ 1 + 5 / (q0 : ℚ) :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hq0) (by exact_mod_cast hqge)) 1
  have her_le : ∏ z ∈ S.erase q, (1 + 5 / (z : ℚ)) ≤ (1 + 5 / (M : ℚ)) ^ 297 := by
    calc ∏ z ∈ S.erase q, (1 + 5 / (z : ℚ))
        ≤ ∏ _z ∈ S.erase q, (1 + 5 / (M : ℚ)) := by
          refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
          obtain ⟨hzne, hzS⟩ := Finset.mem_erase.mp hz
          have hMz : M ≤ z := hMw.trans (hw_min z hzS hzne)
          exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hM0) (by exact_mod_cast hMz)) 1
      _ = (1 + 5 / (M : ℚ)) ^ (S.erase q).card := by simp
      _ ≤ (1 + 5 / (M : ℚ)) ^ 297 := by
          have hc : (S.erase q).card ≤ 297 := by rw [Finset.card_erase_of_mem hqS]; omega
          have h1M : (1 : ℚ) ≤ 1 + 5 / (M : ℚ) := by
            have : (0 : ℚ) ≤ 5 / (M : ℚ) := by positivity
            linarith
          exact pow_le_pow_right₀ h1M hc
  have htot : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 31653 / 31652 := by
    rw [hsplit]
    exact (mul_le_mul hq_le her_le (Finset.prod_nonneg fun z _ => by positivity) (by positivity)).trans hcap
  linarith


lemma cap_200000 : (1 + 5 / (200000 : ℚ)) * (1 + 5 / (226000000 : ℚ)) ^ 297 ≤ 31653 / 31652 := by
  decide +kernel

lemma cap_5000000 : (1 + 5 / (5000000 : ℚ)) * (1 + 5 / (49000000 : ℚ)) ^ 297 ≤ 31653 / 31652 := by
  decide +kernel

-- 4. Unconditional elimination of q = 33548287 via mod-105 Cunningham weights

lemma T524287_no104 {p : ℕ} (hp : p.Prime) (hd : 524287 ∣ p + 1)
    (hsq : ¬ 524287 * 524287 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 524287 ∨ 13215 ≤ r)
    (h104 : p ≠ 1048573) :
    16777183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 4 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 524287 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact h104 (by decide)
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 699049) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 838859) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 2796197) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 524287 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

lemma T1048573_13215 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1)
    (hsq : ¬ 1048573 * 1048573 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 1048573 ∨ 13215 ≤ r) :
    2147477503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 1048573 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 419429) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1398097) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198369) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5592389) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 6710867) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 22369557) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 13) (b := 10324411) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 89478229) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 5) (b := 107373875) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 357912917) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 1048573 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

lemma T607_16043009_min {p : ℕ} (hp : p.Prime) (hd : 607 ∣ p + 1) (hsq : ¬ 607 * 607 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 13215 → r ∣ p + 1 → 607 ≤ r)
    (hfac : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 607 ∨ r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)
    (h1213 : p ≠ 1213) (h19423 : p ≠ 19423) (h994 : p ≠ 9943873) :
    16043009 ≤ p := by
  by_contra hlt
  have hno3967 : ¬ 3967 ∣ p + 1 := by
    intro hd39
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
    have h2 : 2 ∣ p + 1 := by obtain ⟨v, hv⟩ := hp.odd_of_ne_two hp2; exact ⟨v + 1, by rw [hv]; ring⟩
    have hc1 : Nat.Coprime 2 607 := by norm_num
    have hc2 : Nat.Coprime (2 * 607) 3967 := by norm_num
    have hmul : 2 * 607 * 3967 ∣ p + 1 := hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd h2 hd) hd39
    obtain ⟨k, hk⟩ := hmul
    have hkc : k = 1 ∨ k = 2 ∨ k = 3 := by clear * - hk hlt; omega
    rcases hkc with rfl | rfl | rfl
    · exact absurd ((by clear * - hk; omega : p = 4815937) ▸ hp) (not_prime_of_mul (a := 7) (b := 687991) (by norm_num) (by norm_num) (by norm_num))
    · exact absurd ((by clear * - hk; omega : p = 9631875) ▸ hp) (not_prime_of_mul (a := 5) (b := 1926375) (by norm_num) (by norm_num) (by norm_num))
    · have h3 : 3 ∣ p + 1 := ⟨4815938, by clear * - hk; omega⟩
      exact absurd (hmin 3 (by norm_num) (by norm_num) (by norm_num) h3) (by norm_num)
  exact hlt (T607_16043009 hp hd hsq (fun r hr hr2 hrd => by
    rcases hfac r hr hr2 hrd with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hrd) hno3967
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)) h1213 h19423 h994)


lemma sum_smooth_33200000 {N U : Finset ℕ}
    (hNp : ∀ z ∈ N, z.Prime)
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hmin : ∀ z ∈ N, 33200000 ≤ z)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (1 / (u : ℚ)) ≤ 250 / 33199749 := by
  have hs_le : ∑ z ∈ N, (1 / (z : ℚ)) ≤ 250 / 33200000 := by
    by_cases hk : N.card ≤ 250
    · have h1 : ∑ z ∈ N, (1 / (z : ℚ)) ≤ ∑ _z ∈ N, (1 / 33200000 : ℚ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hz' : (33200000 : ℚ) ≤ z := by exact_mod_cast hmin z hz
        exact one_div_le_one_div_of_le (by norm_num) hz'
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hk' : (N.card : ℚ) ≤ 250 := by exact_mod_cast hk
      linarith
    · have hk250 : 254 ≤ (N.card : ℚ) + 3 := by
        have : 251 ≤ N.card := by omega
        have : (251 : ℚ) ≤ N.card := by exact_mod_cast this
        linarith
      have hadm := sum_inv_le_of_adm hadm1 hadm2
      have hnn : (0 : ℚ) ≤ ∑ z ∈ N, (1 / (z : ℚ)) := Finset.sum_nonneg fun z _ => by positivity
      have hmul : 254 * ∑ z ∈ N, (1 / (z : ℚ)) ≤ ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) :=
        mul_le_mul_of_nonneg_right hk250 hnn
      linarith
  have hs1_le : ∑ z ∈ N, (1 / ((z : ℚ) - 1)) ≤ 250 / 33199999 := by
    have h1 : ∑ z ∈ N, (1 / ((z : ℚ) - 1)) ≤ ∑ z ∈ N, ((33200000 : ℚ) / 33199999 * (1 / (z : ℚ))) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hz' : (33200000 : ℚ) ≤ z := by exact_mod_cast hmin z hz
      rw [show (33200000 : ℚ) / 33199999 * (1 / (z : ℚ)) = 33200000 / (33199999 * (z : ℚ)) by ring]
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    rw [← Finset.mul_sum] at h1
    have := mul_le_mul_of_nonneg_left hs_le (by norm_num : (0 : ℚ) ≤ 33200000 / 33199999)
    linarith
  have hprod_eq : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) = ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' : (33200000 : ℚ) ≤ z := by exact_mod_cast hmin z hz
    have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have ha_nn : ∀ z ∈ N, (0 : ℚ) ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have hz' : (33200000 : ℚ) ≤ z := by exact_mod_cast hmin z hz
    exact div_nonneg zero_le_one (by linarith)
  have hprod_up : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 33199999 / 33199749 := by
    rw [hprod_eq]
    have hp := prod_one_add_le_inv_one_sub N (fun z => 1 / ((z : ℚ) - 1)) ha_nn (by linarith)
    refine hp.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N hNp (insert 1 U) (fun u hu' => by
    rcases Finset.mem_insert.mp hu' with rfl | hu'
    · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hr.two_le; omega)⟩
    · exact ⟨(hU u hu').1, (hU u hu').2.2⟩)
  rw [Finset.sum_insert h1U] at hs
  simp only [Nat.cast_one, div_one] at hs
  linarith

lemma mod105_tables
    (v105 : ℕ → Bool)
    (hv : v105 = fun n =>
      let m := n % 105
      (m % 3 != 0) && (m % 5 != 0) && (m % 7 != 0) &&
        ((m + 1) % 3 != 0) && ((m + 1) % 5 != 0) && ((m + 1) % 7 != 0))
    (aN : ℕ → ℕ)
    (ha : aN = fun r =>
      let m := r % 105
      if m = 22 then 1056 else if m = 37 then 1184 else if m = 43 then 64 else
      if m = 46 then 416 else if m = 52 then 1184 else if m = 58 then 264 else
      if m = 67 then 66 else if m = 73 then 289 else if m = 82 then 1156 else
      if m = 88 then 296 else if m = 103 then 296 else 2048)
    (gN : ℕ → ℕ → ℕ)
    (hg : gN = fun r k =>
      let rk := ((2 ^ k) * r + 104) % 105
      if v105 rk then
        let delta := 2048 + aN rk
        let denom := 25000 * 2048 * (2 ^ k) - delta
        (1000000 * 25000 * delta + denom - 1) / denom
      else 0)
    (cN : ℕ → ℕ → ℕ)
    (hc : cN = fun a b => a + b + (a * b + 24999999999) / 25000000000)
    (tG : ℕ → ℕ)
    (ht : tG = fun r =>
      cN (cN (cN (cN (cN (cN 0 (gN r 1)) (gN r 2)) (gN r 3)) (gN r 4)) (gN r 5)) (gN r 6) |> fun g6 => cN g6 20834) :
    (∀ r : Fin 105, 64 ≤ aN r.1 ∧ aN r.1 ≤ 2048) ∧
    (∀ (r : Fin 105) (e : Fin 5),
      v105 ((2 * 2 ^ e.1 * r.1 + 104) % 105) = true →
      2048 + aN ((2 * 2 ^ e.1 * r.1 + 104) % 105) ≤ 2 * 2 ^ e.1 * aN r.1) ∧
    (∀ (r : Fin 105) (k : Fin 6),
      v105 ((2 ^ (k.1 + 1) * r.1 + 104) % 105) = true →
      1000000 * 25000 * (2048 + aN ((2 ^ (k.1 + 1) * r.1 + 104) % 105)) ≤
        gN r.1 (k.1 + 1) *
          (25000 * 2048 * 2 ^ (k.1 + 1) - (2048 + aN ((2 ^ (k.1 + 1) * r.1 + 104) % 105)))) ∧
    (∀ r : Fin 105, r.1 % 3 ≠ 0 → r.1 % 5 ≠ 0 → r.1 % 7 ≠ 0 → tG r.1 ≤ 1256000) := by
  subst hv; subst ha; subst hg; subst hc; subst ht
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma tail_128_le {u : ℕ} (hu : 25000 ≤ u) :
    3 * ((128 * u : ℕ) : ℚ) / (3 * ((128 * u : ℕ) : ℚ) - 8) ≤
      1 + (20834 : ℚ) / 1000000 * (1 / (u : ℚ)) := by
  have huq : (25000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  push_cast
  have heq_rhs : 1 + (20834 : ℚ) / 1000000 * (1 / (u : ℚ)) =
      (1000000 * (u : ℚ) + 20834) / (1000000 * (u : ℚ)) := by field_simp
  rw [heq_rhs, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma combNat_spec {cN : ℕ → ℕ → ℕ}
    (hcN : cN = fun a b => a + b + (a * b + 24999999999) / 25000000000)
    {X Y t : ℚ} {a b : ℕ} (hY0 : 0 ≤ Y) (ht : 25000 ≤ t)
    (hX : X ≤ 1 + (a : ℚ) / 1000000 * (1 / t))
    (hY : Y ≤ 1 + (b : ℚ) / 1000000 * (1 / t)) :
    X * Y ≤ 1 + (cN a b : ℚ) / 1000000 * (1 / t) := by
  subst hcN
  have ht0 : 0 < t := by linarith
  have hinv_le : 1 / t ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) ht
  have hinv0 : 0 ≤ 1 / t := by positivity
  have hmul : X * Y ≤ (1 + (a : ℚ) / 1000000 * (1 / t)) * (1 + (b : ℚ) / 1000000 * (1 / t)) :=
    mul_le_mul hX hY hY0 (by positivity)
  refine hmul.trans ?_
  have hdiv_nat : a * b ≤ 25000000000 * ((a * b + 24999999999) / 25000000000) := by omega
  have hdiv_q : (a : ℚ) * (b : ℚ) ≤
      25000000000 * (((a * b + 24999999999) / 25000000000 : ℕ) : ℚ) := by exact_mod_cast hdiv_nat
  have hquad : ((a : ℚ) / 1000000 * (1 / t)) * ((b : ℚ) / 1000000 * (1 / t)) ≤
      (((a * b + 24999999999) / 25000000000 : ℕ) : ℚ) / 1000000 * (1 / t) := by
    have hstep1 : ((a : ℚ) / 1000000 * (1 / t)) * ((b : ℚ) / 1000000 * (1 / t)) =
        ((a : ℚ) * (b : ℚ) / 1000000000000 * (1 / t)) * (1 / t) := by ring
    rw [hstep1]
    have hstep2 : ((a : ℚ) * (b : ℚ) / 1000000000000 * (1 / t)) * (1 / t) ≤
        ((a : ℚ) * (b : ℚ) / 1000000000000 * (1 / 25000)) * (1 / t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hinv0
    exact hstep2.trans (mul_le_mul_of_nonneg_right (by linarith) hinv0)
  push_cast; linarith


set_option maxHeartbeats 1600000 in
lemma not_ge_33200000 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (hn19 : ¬ 19423 ∣ n)
    (h126s : 126943 ∣ n → 126943 ^ 2 ∣ n) (h131s : 131071 ∣ n → 131071 ^ 2 ∣ n)
    (hgap : ∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381)
    (hmin : ∀ r ∈ S, 33200000 ≤ r) : False := by
  -- Unitary perfect setup for 33200000 ≤ q (clear concrete divisibilities before omega)
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have mem : ∀ r, r.Prime → r ∣ n → r < 25000 → r ≠ 2 → r ∈ P := fun r hr hrn hlt hr2 =>
    (hmem r).mpr ⟨hr, hr2, hrn, fun hx => absurd (hge r hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m16 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have h126 : 126943 ∉ P := fun hx =>
    ((hmem 126943).mp hx).2.2.2 ((hS 126943).mpr ⟨by norm_num, by decide, h126s ((hmem 126943).mp hx).2.2.1⟩)
  have h131 : 131071 ∉ P := fun hx =>
    ((hmem 131071).mp hx).2.2.2 ((hS 131071).mpr ⟨by norm_num, by decide, h131s ((hmem 131071).mp hx).2.2.1⟩)
  have h127 : 127 ∉ P := fun hx => by
    obtain ⟨hrp, hr2, hrn, hrS⟩ := (hmem 127).mp hx
    have hnsq : ¬ 127 ^ 2 ∣ n := fun hsq => hrS ((hS 127).mpr ⟨hrp, hr2, hsq⟩)
    rcases hgap 127 hrp hrn hnsq (by norm_num) with e | e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ S := fun hx => absurd (hge 3967 hx) (by norm_num)
  have h8191N : 8191 ∉ S := fun hx => absurd (hge 8191 hx) (by norm_num)
  have h16N : 16381 ∉ S := fun hx => absurd (hge 16381 hx) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 m223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 m607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 m3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 m16 hd (by decide)
  clear h3 h5 h7 h19 h31 h223 h607 h3967 h8191 h16381 hn19 h126s h131s hgap h2 hKr0 hS h hmem mem hthin
  obtain ⟨v105, hv105, hv105x⟩ : ∃ v105 : ℕ → Bool,
      (v105 = fun x =>
        let m := x % 105
        (m % 3 != 0) && (m % 5 != 0) && (m % 7 != 0) &&
          ((m + 1) % 3 != 0) && ((m + 1) % 5 != 0) && ((m + 1) % 7 != 0)) ∧
      ∀ x, v105 x = (((x % 105) % 3 != 0) && ((x % 105) % 5 != 0) && ((x % 105) % 7 != 0) &&
        ((x % 105 + 1) % 3 != 0) && ((x % 105 + 1) % 5 != 0) && ((x % 105 + 1) % 7 != 0)) :=
    ⟨_, rfl, fun _ => rfl⟩
  obtain ⟨aN, haN⟩ : ∃ aN : ℕ → ℕ, aN = fun r =>
    let m := r % 105
    if m = 22 then 1056 else if m = 37 then 1184 else if m = 43 then 64 else
    if m = 46 then 416 else if m = 52 then 1184 else if m = 58 then 264 else
    if m = 67 then 66 else if m = 73 then 289 else if m = 82 then 1156 else
    if m = 88 then 296 else if m = 103 then 296 else 2048 := ⟨_, rfl⟩
  obtain ⟨a105, ha105⟩ : ∃ a105 : ℕ → ℚ, ∀ x, a105 x = (aN (x % 105) : ℚ) / 2048 := ⟨_, fun _ => rfl⟩
  obtain ⟨f105, hf105⟩ : ∃ f105 : ℕ → ℚ,
      ∀ x, f105 x = if v105 x then ((x : ℚ) + 1) / ((x : ℚ) - a105 x) else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨gN, hgN⟩ : ∃ gN : ℕ → ℕ → ℕ, gN = fun r k =>
    let rk := ((2 ^ k) * r + 104) % 105
    if v105 rk then
      let delta := 2048 + aN rk
      let denom := 25000 * 2048 * (2 ^ k) - delta
      (1000000 * 25000 * delta + denom - 1) / denom
    else 0 := ⟨_, rfl⟩
  obtain ⟨cN, hcN⟩ : ∃ cN : ℕ → ℕ → ℕ, cN = fun a b => a + b + (a * b + 24999999999) / 25000000000 := ⟨_, rfl⟩
  obtain ⟨tG, htG, htGx⟩ : ∃ tG : ℕ → ℕ,
      (tG = fun r =>
        cN (cN (cN (cN (cN (cN 0 (gN r 1)) (gN r 2)) (gN r 3)) (gN r 4)) (gN r 5)) (gN r 6) |> fun g6 => cN g6 20834) ∧
      ∀ r, tG r = cN (cN (cN (cN (cN (cN (cN 0 (gN r 1)) (gN r 2)) (gN r 3)) (gN r 4)) (gN r 5)) (gN r 6)) 20834 :=
    ⟨_, rfl, fun _ => rfl⟩
  obtain ⟨haN_b, hstep_tab, hgam_tab, htot_tab⟩ :=
    mod105_tables v105 hv105 aN haN gN hgN cN hcN tG htG
  clear hv105 haN hgN htG
  have ha105_b : ∀ x : ℕ, (1 : ℚ) / 32 ≤ a105 x ∧ a105 x ≤ 1 := fun x => by
    rw [ha105]
    have hb := haN_b ⟨x % 105, Nat.mod_lt x (by decide)⟩
    have h1 : (64 : ℚ) ≤ (aN (x % 105) : ℚ) := by exact_mod_cast hb.1
    have h2 : (aN (x % 105) : ℚ) ≤ 2048 := by exact_mod_cast hb.2
    constructor <;> linarith
  have hone_f105 : ∀ x : ℕ, 2 ≤ x → 1 ≤ f105 x := fun x hx => by
    rw [hf105]
    split_ifs
    · have hxq : (2 : ℚ) ≤ x := by exact_mod_cast hx
      have ha := ha105_b x
      rw [le_div_iff₀ (by linarith)]; linarith
    · exact le_refl 1
  have hv_of_prime : ∀ {x : ℕ}, x.Prime → 7 < x → ¬ 3 ∣ x + 1 → ¬ 5 ∣ x + 1 → ¬ 7 ∣ x + 1 →
      v105 x = true := fun {x} hxp hx7 hn3 hn5 hn7 => by
    clear * - hv105x hxp hx7 hn3 hn5 hn7
    have nx3 : ¬ 3 ∣ x := fun hd => by have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hxp).mp hd; omega
    have nx5 : ¬ 5 ∣ x := fun hd => by have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hxp).mp hd; omega
    have nx7 : ¬ 7 ∣ x := fun hd => by have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hxp).mp hd; omega
    rw [hv105x]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
  have hstep_ge64 : ∀ {c p : ℕ}, 2 ≤ c → 64 * c ≤ p + 1 →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - a105 c) := by
    intro c p hc hp64
    have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
    have hpq : 64 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hp64
    have ha := ha105_b c
    have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (64 * (c : ℚ)) / (64 * (c : ℚ) - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    refine (mul_le_mul_of_nonneg_left hB' (by positivity)).trans ?_
    have e : (1 + 1 / (c : ℚ)) * ((64 * (c : ℚ)) / (64 * (c : ℚ) - 2)) =
        (64 * ((c : ℚ) + 1)) / (64 * (c : ℚ) - 2) := by
      have hc0 : (c : ℚ) ≠ 0 := by linarith
      have hd0 : 64 * (c : ℚ) - 2 ≠ 0 := by linarith
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hstep_pow2 : ∀ {c p e : ℕ}, 2 ≤ c → e < 5 → p + 1 = 2 * 2 ^ e * c → v105 p = true →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - a105 p)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - a105 c) := by
    intro c p e hc he hp_eq hvp
    have hmod : p % 105 = (2 * 2 ^ e * (c % 105) + 104) % 105 := by
      have h1 : p + 105 = 2 * 2 ^ e * c + 104 := by have := Nat.one_le_two_pow (n := e); omega
      calc p % 105 = (p + 105) % 105 := (Nat.add_mod_right p 105).symm
        _ = (2 * 2 ^ e * c + 104) % 105 := by rw [h1]
        _ = (2 * 2 ^ e * (c % 105) + 104) % 105 := by
          conv_lhs => rw [Nat.add_mod, Nat.mul_mod (2 * 2 ^ e) c]
          conv_rhs => rw [Nat.add_mod, Nat.mul_mod (2 * 2 ^ e) (c % 105), Nat.mod_mod]
    have hvp' : v105 ((2 * 2 ^ e * (c % 105) + 104) % 105) = true := by
      rw [hv105x] at hvp ⊢; rwa [Nat.mod_mod, ← hmod]
    have htab := hstep_tab ⟨c % 105, Nat.mod_lt c (by decide)⟩ ⟨e, he⟩ hvp'
    rw [← hmod] at htab
    have htab_q : (2048 : ℚ) + (aN (p % 105) : ℚ) ≤ (2 * 2 ^ e : ℚ) * (aN (c % 105) : ℚ) := by
      exact_mod_cast htab
    have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
    have hK1 : (2 : ℚ) ≤ 2 * (2 : ℚ) ^ e := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ e := one_le_pow₀ (by norm_num); linarith
    have hp_q : (p : ℚ) + 1 = 2 * (2 : ℚ) ^ e * (c : ℚ) := by exact_mod_cast hp_eq
    have hac := ha105_b c
    have hap := ha105_b p
    have hp2 : (2 : ℚ) ≤ p := by nlinarith
    have h_ineq : 1 + a105 p ≤ 2 * (2 : ℚ) ^ e * a105 c := by rw [ha105 p, ha105 c]; linarith
    have e1 : (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - a105 p)) =
        (2 * (2 : ℚ) ^ e * ((c : ℚ) + 1)) / ((p : ℚ) - a105 p) := by
      have hc0 : (c : ℚ) ≠ 0 := by linarith
      have hd0 : (p : ℚ) - a105 p ≠ 0 := by linarith
      rw [hp_q]; field_simp
    rw [e1, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsingle_f105 : ∀ {u : ℕ}, 25000 ≤ u → ∀ k : Fin 6,
      f105 (2 ^ (k.1 + 1) * u - 1) ≤ 1 + (gN (u % 105) (k.1 + 1) : ℚ) / 1000000 * (1 / (u : ℚ)) := by
    intro u hu k
    have hk2 : 2 ≤ 2 ^ (k.1 + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := k.1); omega
    have hKu_ge : 50000 ≤ 2 ^ (k.1 + 1) * u := le_trans (by decide : 50000 ≤ 2 * 25000) (Nat.mul_le_mul hk2 hu)
    have hmod : (2 ^ (k.1 + 1) * u - 1) % 105 = (2 ^ (k.1 + 1) * (u % 105) + 104) % 105 := by
      have h1 : (2 ^ (k.1 + 1) * u - 1) + 105 = 2 ^ (k.1 + 1) * u + 104 := by omega
      calc (2 ^ (k.1 + 1) * u - 1) % 105
          = ((2 ^ (k.1 + 1) * u - 1) + 105) % 105 := (Nat.add_mod_right _ 105).symm
        _ = (2 ^ (k.1 + 1) * u + 104) % 105 := by rw [h1]
        _ = (2 ^ (k.1 + 1) * (u % 105) + 104) % 105 := by
          conv_lhs => rw [Nat.add_mod, Nat.mul_mod (2 ^ (k.1 + 1)) u]
          conv_rhs => rw [Nat.add_mod, Nat.mul_mod (2 ^ (k.1 + 1)) (u % 105), Nat.mod_mod]
    have hv_eq : v105 (2 ^ (k.1 + 1) * u - 1) = v105 ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) := by
      rw [hv105x, hv105x, hmod, Nat.mod_mod]
    rw [hf105]
    by_cases hv : v105 ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) = true
    · rw [if_pos (hv_eq.trans hv)]
      have htab := hgam_tab ⟨u % 105, Nat.mod_lt u (by decide)⟩ k hv
      have ha_le : aN ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) ≤ 2048 :=
        (haN_b ⟨(2 ^ (k.1 + 1) * (u % 105) + 104) % 105, Nat.mod_lt _ (by decide)⟩).2
      have ha_eq : a105 (2 ^ (k.1 + 1) * u - 1) =
          (aN ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) : ℚ) / 2048 := by rw [ha105, hmod]
      rw [ha_eq]
      generalize aN ((2 ^ (k.1 + 1) * (u % 105) + 104) % 105) = aval at htab ha_le ⊢
      generalize gN (u % 105) (k.1 + 1) = gval at htab ⊢
      generalize hK_def : 2 ^ (k.1 + 1) = Kval at htab hk2 hKu_ge ⊢
      have hdenom_pos : 2048 + aval < 25000 * 2048 * Kval := by omega
      have htab_q : (1000000 : ℚ) * 25000 * (2048 + (aval : ℚ)) ≤
          (gval : ℚ) * (25000 * 2048 * (Kval : ℚ) - (2048 + (aval : ℚ))) := by
        have hcast : ((25000 * 2048 * Kval - (2048 + aval) : ℕ) : ℚ) =
            25000 * 2048 * (Kval : ℚ) - (2048 + (aval : ℚ)) := by
          rw [Nat.cast_sub hdenom_pos.le]; push_cast; ring
        have hq : ((1000000 * 25000 * (2048 + aval) : ℕ) : ℚ) ≤
            ((gval * (25000 * 2048 * Kval - (2048 + aval)) : ℕ) : ℚ) := by exact_mod_cast htab
        push_cast at hq; rw [hcast] at hq; linarith
      have huq : (25000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
      have hKu_q : (50000 : ℚ) ≤ (Kval : ℚ) * (u : ℚ) := by
        have : (50000 : ℚ) ≤ ((Kval * u : ℕ) : ℚ) := by exact_mod_cast hKu_ge
        push_cast at this; exact this
      have haN_q : (aval : ℚ) ≤ 2048 := by exact_mod_cast ha_le
      have haN_nn : (0 : ℚ) ≤ (aval : ℚ) := Nat.cast_nonneg _
      have hg_nn : (0 : ℚ) ≤ (gval : ℚ) := Nat.cast_nonneg _
      have hKu1 : ((Kval * u - 1 : ℕ) : ℚ) = (Kval : ℚ) * (u : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Kval * u)]; push_cast; ring
      rw [hKu1]
      have hden1 : (0 : ℚ) < (Kval : ℚ) * (u : ℚ) - 1 - (aval : ℚ) / 2048 := by linarith
      have hd2_pos : (0 : ℚ) < 2048 * (Kval : ℚ) * (u : ℚ) - (2048 + (aval : ℚ)) := by linarith
      have heq_lhs : ((Kval : ℚ) * (u : ℚ) - 1 + 1) / ((Kval : ℚ) * (u : ℚ) - 1 - (aval : ℚ) / 2048) =
          1 + (2048 + (aval : ℚ)) / (2048 * (Kval : ℚ) * (u : ℚ) - (2048 + (aval : ℚ))) := by
        have hd1_ne : (Kval : ℚ) * (u : ℚ) - 1 - (aval : ℚ) / 2048 ≠ 0 := ne_of_gt hden1
        have hd2_ne : 2048 * (Kval : ℚ) * (u : ℚ) - (2048 + (aval : ℚ)) ≠ 0 := ne_of_gt hd2_pos
        rw [one_add_div hd2_ne, div_eq_div_iff hd1_ne hd2_ne]; ring
      rw [heq_lhs]
      have hsub : (2048 + (aval : ℚ)) / (2048 * (Kval : ℚ) * (u : ℚ) - (2048 + (aval : ℚ))) ≤
          (gval : ℚ) / 1000000 * (1 / (u : ℚ)) := by
        rw [show (gval : ℚ) / 1000000 * (1 / (u : ℚ)) = (gval : ℚ) / (1000000 * (u : ℚ)) by ring,
          div_le_div_iff₀ hd2_pos (by positivity)]
        have hid : 25000 * ((gval : ℚ) * (2048 * (Kval : ℚ) * (u : ℚ) - (2048 + (aval : ℚ))) -
            (2048 + (aval : ℚ)) * (1000000 * (u : ℚ))) =
            (u : ℚ) * ((gval : ℚ) * (25000 * 2048 * (Kval : ℚ) - (2048 + (aval : ℚ))) -
              1000000 * 25000 * (2048 + (aval : ℚ))) +
            ((u : ℚ) - 25000) * ((gval : ℚ) * (2048 + (aval : ℚ))) := by ring
        have hterm1 : (0 : ℚ) ≤ (u : ℚ) * ((gval : ℚ) * (25000 * 2048 * (Kval : ℚ) - (2048 + (aval : ℚ))) -
            1000000 * 25000 * (2048 + (aval : ℚ))) := mul_nonneg (by positivity) (by linarith)
        have hterm2 : (0 : ℚ) ≤ ((u : ℚ) - 25000) * ((gval : ℚ) * (2048 + (aval : ℚ))) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      linarith
    · rw [if_neg (fun h' => hv (hv_eq.symm.trans h'))]
      have : (0 : ℚ) ≤ (gN (u % 105) (k.1 + 1) : ℚ) / 1000000 * (1 / (u : ℚ)) := by positivity
      linarith
  have hfiber105 : ∀ {u : ℕ}, 25000 ≤ u → u % 3 ≠ 0 → u % 5 ≠ 0 → u % 7 ≠ 0 →
      ∀ (β : ℕ → ℚ) (Q : Finset ℕ),
      (∀ x ∈ Q, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) ∧
        β x ≤ f105 x ∧ (x + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * u) →
      ∏ x ∈ Q, β x ≤ 1 + (1256 : ℚ) / 1000 * (1 / (u : ℚ)) := by
    intro u hu hu3 hu5 hu7 β Q hQ
    have hsplit := Finset.prod_filter_mul_prod_filter_not Q (fun x => x + 1 < 128 * u) β
    let Qs := Q.filter (fun x => x + 1 < 128 * u)
    let Qt := Q.filter (fun x => ¬ x + 1 < 128 * u)
    have hsmall_sub : Qs ⊆
        ({2 * u - 1, 4 * u - 1, 8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by
      intro x hx
      obtain ⟨hxQ, hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, _, _, _, k, hk1, he⟩ := hQ x hxQ
      have hk7 : k < 7 := by
        by_contra hcon
        have hpow : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 128 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u hpow; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases k <;> omega
    have hsmall_le : ∏ x ∈ Qs, β x ≤
        f105 (2 * u - 1) * f105 (4 * u - 1) * f105 (8 * u - 1) *
          f105 (16 * u - 1) * f105 (32 * u - 1) * f105 (64 * u - 1) := by
      have h1 : ∏ x ∈ Qs, β x ≤ ∏ x ∈ Qs, f105 x :=
        Finset.prod_le_prod (fun x hx => (hQ x (Finset.mem_filter.mp hx).1).1)
          (fun x hx => (hQ x (Finset.mem_filter.mp hx).1).2.2.1)
      have h2 : ∏ x ∈ Qs, f105 x ≤
          ∏ x ∈ ({2 * u - 1, 4 * u - 1, 8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ), f105 x :=
        Finset.prod_le_prod_of_subset_of_one_le hsmall_sub
          (fun x hx => le_trans zero_le_one (hone_f105 x (by
            have hx' := hsmall_sub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))
          (fun x hx _ => hone_f105 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
      have hm1 : 2 * u - 1 ∉ ({4 * u - 1, 8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by simp; omega
      have hm2 : 4 * u - 1 ∉ ({8 * u - 1, 16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by simp; omega
      have hm3 : 8 * u - 1 ∉ ({16 * u - 1, 32 * u - 1, 64 * u - 1} : Finset ℕ) := by simp; omega
      have hm4 : 16 * u - 1 ∉ ({32 * u - 1, 64 * u - 1} : Finset ℕ) := by simp; omega
      have hm5 : 32 * u - 1 ∉ ({64 * u - 1} : Finset ℕ) := by simp; omega
      refine h1.trans (h2.trans (le_of_eq ?_))
      rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3,
        Finset.prod_insert hm4, Finset.prod_insert hm5, Finset.prod_singleton]
      ring
    have htail_le : ∏ x ∈ Qt, β x ≤ 1 + (20834 : ℚ) / 1000000 * (1 / (u : ℚ)) := by
      have h1 : ∏ x ∈ Qt, β x ≤ ∏ x ∈ Qt, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.prod_le_prod (fun x hx => (hQ x (Finset.mem_filter.mp hx).1).1)
          (fun x hx => (hQ x (Finset.mem_filter.mp hx).1).2.1)
      have hq4 : ∀ x ∈ Qt, ∀ x' ∈ Qt, x < x' → 4 * (x + 1) ≤ x' + 1 := by
        intro x hx x' hx' hlt
        obtain ⟨_, _, _, _, k, _, he⟩ := hQ x (Finset.mem_filter.mp hx).1
        obtain ⟨_, _, _, _, k', _, he'⟩ := hQ x' (Finset.mem_filter.mp hx').1
        have hkk : k < k' := by
          by_contra hcon
          have hpow : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right u hpow; omega
        by_cases h1k : k' = k + 1
        · subst h1k; rw [pow_succ] at he'
          have : x' + 1 = 2 * (x + 1) := by rw [he', he]; ring
          have := (hQ x (Finset.mem_filter.mp hx).1).2.2.2.1
          have := (hQ x' (Finset.mem_filter.mp hx').1).2.2.2.1
          omega
        · have hpow : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right u hpow
          have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
          omega
      have hge' : ∀ x ∈ Qt, 128 * u ≤ x + 1 := fun x hx => by have := (Finset.mem_filter.mp hx).2; omega
      exact h1.trans ((quad_tail Qt.card Qt (128 * u) rfl (by omega) hge' hq4).trans (tail_128_le hu))
    have hf1 := hsingle_f105 hu ⟨0, by decide⟩
    have hf2 := hsingle_f105 hu ⟨1, by decide⟩
    have hf3 := hsingle_f105 hu ⟨2, by decide⟩
    have hf4 := hsingle_f105 hu ⟨3, by decide⟩
    have hf5 := hsingle_f105 hu ⟨4, by decide⟩
    have hf6 := hsingle_f105 hu ⟨5, by decide⟩
    change f105 (2 * u - 1) ≤ 1 + (gN (u % 105) 1 : ℚ) / 1000000 * (1 / (u : ℚ)) at hf1
    change f105 (4 * u - 1) ≤ 1 + (gN (u % 105) 2 : ℚ) / 1000000 * (1 / (u : ℚ)) at hf2
    change f105 (8 * u - 1) ≤ 1 + (gN (u % 105) 3 : ℚ) / 1000000 * (1 / (u : ℚ)) at hf3
    change f105 (16 * u - 1) ≤ 1 + (gN (u % 105) 4 : ℚ) / 1000000 * (1 / (u : ℚ)) at hf4
    change f105 (32 * u - 1) ≤ 1 + (gN (u % 105) 5 : ℚ) / 1000000 * (1 / (u : ℚ)) at hf5
    change f105 (64 * u - 1) ≤ 1 + (gN (u % 105) 6 : ℚ) / 1000000 * (1 / (u : ℚ)) at hf6
    have huq : (25000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    have nn_f : ∀ m, 2 ≤ m → 0 ≤ f105 m := fun m hm => le_trans zero_le_one (hone_f105 m hm)
    have hc0 : (1 : ℚ) ≤ 1 + (0 : ℚ) / 1000000 * (1 / (u : ℚ)) := by simp
    have hc1 := combNat_spec hcN (nn_f _ (by omega)) huq hc0 hf1; rw [one_mul] at hc1
    have hc2 := combNat_spec hcN (nn_f _ (by omega)) huq hc1 hf2
    have hc3 := combNat_spec hcN (nn_f _ (by omega)) huq hc2 hf3
    have hc4 := combNat_spec hcN (nn_f _ (by omega)) huq hc3 hf4
    have hc5 := combNat_spec hcN (nn_f _ (by omega)) huq hc4 hf5
    have hc6 := combNat_spec hcN (nn_f _ (by omega)) huq hc5 hf6
    have nn_Qt : 0 ≤ ∏ x ∈ Qt, β x := Finset.prod_nonneg fun x hx => (hQ x (Finset.mem_filter.mp hx).1).1
    have hprod_comb : (∏ x ∈ Qs, β x) * (∏ x ∈ Qt, β x) ≤
        1 + (tG (u % 105) : ℚ) / 1000000 * (1 / (u : ℚ)) := by
      rw [htGx]
      exact combNat_spec hcN nn_Qt huq (hsmall_le.trans hc6) htail_le
    rw [← hsplit]
    refine hprod_comb.trans ?_
    have htot := htot_tab ⟨u % 105, Nat.mod_lt u (by decide)⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    have htot_q : (tG (u % 105) : ℚ) ≤ 1256000 := by exact_mod_cast htot
    have hstep : (tG (u % 105) : ℚ) / 1000000 ≤ (1256 : ℚ) / 1000 := by linarith
    have := mul_le_mul_of_nonneg_right hstep (show (0 : ℚ) ≤ 1 / (u : ℚ) by positivity)
    linarith
  clear hcN htGx hgam_tab htot_tab hstep_tab
  have gap := gap9_8191 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ S ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ S
    · exact Or.inl (hge r hrN)
    · right; refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16043010 / 16043008)) else
      if p = 607 then 608 / 607 * (16043010 / 16043008) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      ((p : ℚ) + 1) / ((p : ℚ) - a105 p) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16043010 / 16043008)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16043010 / 16043008) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573 * (2147477504 / 2147477502)) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 → c ≠ 1048573 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - a105 c) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 e104 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524, if_neg e104]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    by_cases e104 : p = 1048573; · subst e104; rw [b1048573]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 e104]
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    have ha := ha105_b p
    constructor
    · rw [show 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) by field_simp,
        div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  -- Direct path_bound + nleaf105 with D = (1256 / 1000) * (250 / 33199749)
  obtain ⟨g, hg⟩ := exists_child S
  have hK0 : 0 < K := K_pos hNS hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h' h1 => by
    have := (hP _ h').1; rw [h1] at this; exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h' =>
    S1 _ ((hg p).2.2.1 h').1 ((hg p).2.2.1 h').2.1 ((hg p).2.2.1 h').2.2 p hp (hg p).1
  have h4step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin'
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge' : 16043009 ≤ p := T607_16043009_min (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrlt hrd => hmin' r hr hr2 (fun hx => by have := hge r hx; omega) hrd)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h' | ⟨hrN, h'⟩
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · have := hmin' r hr hr2 hrN hrd
            rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h13 <;> omega)
        (fun h' => by
          have := gap 1213 (h' ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h' => n19423 (h' ▸ hp))
        (fun h' => by have := T8191 9943873 (h' ▸ hp) (by decide); omega)
      rw [b607]; exact step_ge (c := 607) (t := 16043009) (by norm_num) hge' (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge' : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h' | ⟨hrN, h'⟩
          · omega
          · have := hmin' r hr hr2 hrN hrd; omega)
        (fun h' => by
          have := gap 1783 (h' ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]; exact step_ge (c := 223) (t := 1769281) (by norm_num) hge' (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge' : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h' | ⟨hrN, h'⟩
          · omega
          · have := hmin' r hr hr2 hrN hrd; omega)
        (fun h' => by
          have := gap 7933 (h' ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h' => h126 (h' ▸ hp))
      rw [b3967]; exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge' (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge' : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h' | ⟨hrN, h'⟩
          · omega
          · have := hmin' r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge' (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      by_cases ep : p = 1048573
      · subst ep; rw [b524287, b1048573]; norm_num
      · have hge' : 16777183 ≤ p := T524287_no104 (hP p hp).1 hd
          (S4b 524287 (hP 524287 hc).1 (by norm_num) (hPN 524287 hc) p hp)
          (fun r hr hr2 hrd => by
            rcases fac p hp r hr hr2 hrd with h' | ⟨hrN, h'⟩
            · omega
            · have := hmin' r hr hr2 hrN hrd; omega)
          ep
        rw [b524287]; exact step_ge (c := 524287) (t := 16777183) (by norm_num) hge' (hB p hp).2 (by norm_num)
    by_cases e104 : c = 1048573
    · subst e104
      have hge' : 2147477503 ≤ p := T1048573_13215 (hP p hp).1 hd
        (S4b 1048573 (hP 1048573 hc).1 (by norm_num) (hPN 1048573 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h' | ⟨hrN, h'⟩
          · omega
          · have := hmin' r hr hr2 hrN hrd; omega)
      rw [b1048573]; exact step_ge (c := 1048573) (t := 2147477503) (by norm_num) hge' (hB p hp).2 (by norm_num)
    have hc_ge : 13215 ≤ c := gap c hc e3 e5 e7 e19 e31 e223 e607 e3967 e8191
    rw [bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 e104]
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two (hP c hc).1).mpr (Ne.symm (hP c hc).2)
    obtain ⟨e, m_odd, hmo, hj⟩ := split_odd (hP p hp).1 (hP p hp).2 hcop2c hd
    by_cases hm1 : m_odd = 1
    · subst hm1; rw [mul_one] at hj
      by_cases he5 : 5 ≤ e
      · have hpow : 32 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num : 0 < 2) he5
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans (hstep_ge64 (by omega) (by rw [hj]; nlinarith))
      · have he_lt : e < 5 := by omega
        have he_pos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        have hp_ge : 26429 ≤ p := by nlinarith
        have hp_eq : p + 1 = 2 * 2 ^ e * c := by rw [hj]; ring
        have pe3 : p ≠ 3 := by omega
        have pe5 : p ≠ 5 := by omega
        have pe19 : p ≠ 19 := by omega
        have pe607 : p ≠ 607 := by omega
        have pe7 : p ≠ 7 := by omega
        have pe223 : p ≠ 223 := by omega
        have pe31 : p ≠ 31 := by omega
        have pe3967 : p ≠ 3967 := by omega
        have pe127 : p ≠ 127 := by omega
        have pe8191 : p ≠ 8191 := by omega
        have pe16 : p ≠ 16381 := by omega
        have pe131 : p ≠ 131071 := fun h' => h131 (h' ▸ hp)
        have hc_odd : c % 2 = 1 := by obtain ⟨v, hv⟩ := (hP c hc).1.odd_of_ne_two (hP c hc).2; omega
        have pe524 : p ≠ 524287 := by intro h'; subst h'; interval_cases e <;> omega
        have pe104 : p ≠ 1048573 := by intro h'; subst h'; interval_cases e <;> omega
        rw [bd p pe3 pe5 pe19 pe607 pe7 pe223 pe31 pe3967 pe127 pe8191 pe16 pe131 pe524 pe104]
        have hn3 : ¬ 3 ∣ p + 1 := fun h3' => by have := T3 p hp h3'; omega
        have hn5 : ¬ 5 ∣ p + 1 := fun h5' => by have := T5 p hp h5'; omega
        have hn7 : ¬ 7 ∣ p + 1 := fun h7' => by have := T7 p hp h7'; omega
        exact hstep_pow2 (by omega) he_lt hp_eq (hv_of_prime (hP p hp).1 (by omega) hn3 hn5 hn7)
    · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
      have hrp : r ∣ p + 1 := ⟨2 * c * 2 ^ e * k, by rw [hj]; ring⟩
      have hr_ge : 13215 ≤ r := by
        by_cases hrN : r ∈ S
        · have := hge r hrN; omega
        · have := hmin' r hr hr2 hrN hrp; omega
      have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hrk : 32 ≤ 2 ^ e * (r * k) :=
        le_trans (by omega : 32 ≤ r) (le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0))
      have hp64 : 64 * c ≤ p + 1 := by
        have hmul : 2 * c * 32 ≤ 2 * c * (2 ^ e * (r * k)) := Nat.mul_le_mul_left _ hrk; omega
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans (hstep_ge64 (by omega) hp64)
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h' => by
      have hc := (hg p).2.2.1 (hg1 p hp h')
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le; omega)
    (fun p hp p' hp' h' he => by
      have hc := (hg p).2.2.1 (hg1 p hp h')
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h' => h4step p hp (g p) h' (hg p).1 (hg p).2.2.2)
  have hleaf : ∀ x ∈ P.filter (fun x => g x ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ S := fun x hx => by
    obtain ⟨hxP, hgx⟩ := Finset.mem_filter.mp hx
    by_cases h' : g x = 1
    · exact (hg x).2.1 h'
    · exact absurd (hgP x hxP h') hgx
  have hLP : ∀ x ∈ P.filter (fun x => g x ∉ P), x ∈ P := fun x hx => (Finset.mem_filter.mp hx).1
  let Lz := (P.filter (fun x => g x ∉ P)).filter (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1)
  let Lm := (P.filter (fun x => g x ∉ P)).filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1)
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun x => g x ∉ P))
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  let D332 : ℚ := (1256 : ℚ) / 1000 * (250 / 33199749)
  have hzleaves : ∏ x ∈ Lz, β x ≤ 1 / (1 - D332) := by
    have hL_props : ∀ x ∈ Lz, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) ∧
        β x ≤ f105 x ∧ 2 ∣ x + 1 ∧ (x + 1) % 3 = 2 ∧
        (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ S := fun x hx => by
      obtain ⟨hxL, hne1⟩ := Finset.mem_filter.mp hx
      have hx_mem : x ∈ P := hLP x hxL
      have hxP := hP x hx_mem
      have h2x : 2 ∣ x + 1 := by obtain ⟨v, hv⟩ := hxP.1.odd_of_ne_two hxP.2; exact ⟨v + 1, by omega⟩
      have hx_ge : 25000 ≤ x + 1 := by
        have hN0 : x + 1 ≠ 0 := by omega
        have hr := Nat.minFac_prime hne1
        have hrd : ((x + 1) / 2 ^ (x + 1).factorization 2).minFac ∣ x + 1 :=
          (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (x + 1) 2)
        have hr2 : ((x + 1) / 2 ^ (x + 1).factorization 2).minFac ≠ 2 := fun h2' => by
          have hd2 := Nat.minFac_dvd ((x + 1) / 2 ^ (x + 1).factorization 2)
          rw [h2'] at hd2; exact Nat.not_dvd_ordCompl Nat.prime_two hN0 hd2
        have hr25 := hge _ (hleaf x hxL _ hr hr2 hrd)
        have hrle := Nat.le_of_dvd (by omega) hrd; omega
      have hn3 : ¬ 3 ∣ x + 1 := fun h3' => by have := T3 x hx_mem h3'; omega
      have hn5 : ¬ 5 ∣ x + 1 := fun h5' => by have := T5 x hx_mem h5'; omega
      have hn7 : ¬ 7 ∣ x + 1 := fun h7' => by have := T7 x hx_mem h7'; omega
      have hval : v105 x = true := hv_of_prime hxP.1 (by omega) hn3 hn5 hn7
      have hf : β x ≤ f105 x := by
        rw [hf105, if_pos hval]
        have e3 : x ≠ 3 := by omega
        have e5 : x ≠ 5 := by omega
        have e19 : x ≠ 19 := by omega
        have e607 : x ≠ 607 := by omega
        have e7 : x ≠ 7 := by omega
        have e223 : x ≠ 223 := by omega
        have e31 : x ≠ 31 := by omega
        have e3967 : x ≠ 3967 := by omega
        have e127 : x ≠ 127 := by omega
        have e8191 : x ≠ 8191 := by omega
        have e16 : x ≠ 16381 := by omega
        have e131 : x ≠ 131071 := fun h' => h131 (h' ▸ hx_mem)
        have e524 : x ≠ 524287 := fun h' => by
          subst h'; apply hne1
          rw [show 524287 + 1 = 2 ^ 19 by norm_num, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          norm_num
        have e104 : x ≠ 1048573 := fun h' => by
          subst h'
          have := hge 524287 (hleaf 1048573 hxL 524287 (by norm_num) (by decide) (by decide))
          have := hmin 524287 (hleaf 1048573 hxL 524287 (by norm_num) (by decide) (by decide))
          omega
        rw [bd x e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 e104]
      have hx3 : ¬ 3 ∣ x := fun h3' => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hxP.1).mp h3'; omega
      exact ⟨(hβpos x hx_mem).le, (hB x hx_mem).2, hf, h2x, by omega, hne1, hleaf x hxL⟩
    have hu : ∀ x ∈ Lz, (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 0 ∧
        ¬ 2 ∣ (x + 1) / 2 ^ (x + 1).factorization 2 ∧ 1 ≤ (x + 1).factorization 2 ∧
        x + 1 = 2 ^ (x + 1).factorization 2 * ((x + 1) / 2 ^ (x + 1).factorization 2) :=
      fun x hx => by
        obtain ⟨_, _, _, h2x, _, _, _⟩ := hL_props x hx
        have hN0 : x + 1 ≠ 0 := by omega
        exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
          Nat.prime_two.factorization_pos_of_dvd hN0 h2x,
          (Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2).symm⟩
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun x => (x + 1) / 2 ^ (x + 1).factorization 2)
      (t := Lz.image (fun x => (x + 1) / 2 ^ (x + 1).factorization 2))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = Lz.image (fun x => (x + 1) / 2 ^ (x + 1).factorization 2) := ⟨_, rfl⟩
    rw [← hU]
    have hU_props : ∀ u ∈ U, 25000 ≤ u ∧ u % 3 ≠ 0 ∧ u % 5 ≠ 0 ∧ u % 7 ≠ 0 ∧
        (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) := fun u hu' => by
      rw [hU] at hu'
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu'
      obtain ⟨h0, hodd', _, _⟩ := hu x hx
      obtain ⟨_, _, _, _, _, hne1, hc⟩ := hL_props x hx
      have hdvd : u ∣ x + 1 := hxu ▸ Nat.ordCompl_dvd (x + 1) 2
      rw [hxu] at h0 hodd' hne1
      have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := fun r hr hrd =>
        hc r hr (fun h2' => hodd' (h2' ▸ hrd)) (hrd.trans hdvd)
      have hmem' := hr _ (Nat.minFac_prime hne1) (Nat.minFac_dvd u)
      have hmin_ge := hge _ hmem'
      have hmin_le := Nat.minFac_le (Nat.pos_of_ne_zero h0)
      refine ⟨by omega, fun h30 => ?_, fun h50 => ?_, fun h70 => ?_, h0, hne1, hr⟩
      · have := hge 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30)); omega
      · have := hge 5 (hr 5 (by norm_num) (Nat.dvd_of_mod_eq_zero h50)); omega
      · have := hge 7 (hr 7 (by norm_num) (Nat.dvd_of_mod_eq_zero h70)); omega
    refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (1256 : ℚ) / 1000 * (1 / (u : ℚ)))
      (fun u _ => Finset.prod_nonneg fun x hx => (hL_props x (Finset.mem_filter.mp hx).1).1)
      (fun u hu' => ?_)).trans ?_
    · obtain ⟨hu25, hu3, hu5, hu7, _⟩ := hU_props u hu'
      exact hfiber105 hu25 hu3 hu5 hu7 β _ (fun x hx => by
        obtain ⟨hxL, hxu⟩ := Finset.mem_filter.mp hx
        obtain ⟨hnn, hBx, hfx, _, h3x, _, _⟩ := hL_props x hxL
        obtain ⟨_, _, hk, he⟩ := hu x hxL
        exact ⟨hnn, hBx, hfx, h3x, _, hk, by rw [← hxu]; exact he⟩)
    have hσ : ∑ u ∈ U, 1 / (u : ℚ) ≤ 250 / 33199749 :=
      sum_smooth_33200000 (fun z hz => (hNS z hz).1) hadm1 hadm2 hmin
        (fun u hu' => (hU_props u hu').2.2.2.2)
    have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (1256 : ℚ) / 1000 * (1 / (u : ℚ)) := fun u _ => by positivity
    have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (1256 : ℚ) / 1000 * (1 / (u : ℚ))) hx0
    rw [← Finset.mul_sum] at hL1
    have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (1256 : ℚ) / 1000 * (1 / (u : ℚ))) :=
      Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
    dsimp only [D332]
    rw [le_div_iff₀ (by norm_num)]
    have hcmp : (1 : ℚ) - (1256 : ℚ) / 1000 * (250 / 33199749) ≤
        1 - (1256 : ℚ) / 1000 * ∑ u ∈ U, 1 / (u : ℚ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]
  have hmleaves : ∏ x ∈ Lm, β x ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun x hx => (hP x (hLP x (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP x (Finset.mem_filter.mp hx).1),
        (hB x (hLP x (Finset.mem_filter.mp hx).1)).2⟩)
      (by rw [b3, b7, b31, b127]; norm_num) (by rw [b8191]; norm_num)
      (by rw [b131071]) (by rw [b524287]; norm_num)
    obtain ⟨_, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D332) := by dsimp [D332]; norm_num
  have hprodL : ∏ x ∈ P.filter (fun x => g x ∉ P), β x ≤
      (1 / (1 - D332)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun x hx => (hβpos x (hLP x (Finset.mem_filter.mp hx).1)).le) hNL0
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ (padicValNat 2 n)) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ (padicValNat 2 n) + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h' := congrArg (Nat.cast : ℕ → ℚ) E; push_cast at h'; exact h'
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2' : (0 : ℚ) < (2 : ℚ) ^ (padicValNat 2 n) := by positivity
    rw [e]; field_simp; rw [pow_succ] at hcast; linarith
  have hT : 1 + 1 / (2 : ℚ) ^ (padicValNat 2 n) ≤ 281474976710657 / 281474976710656 := by
    have h2' : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ (padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) h48
    have hinv : 1 / (2 : ℚ) ^ (padicValNat 2 n) ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2'
    have h48' : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48'] at hinv; linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le := hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ (padicValNat 2 n)) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ (padicValNat 2 n)) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D332)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  have hfin : (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
      ((1 / (1 - D332)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) < 2 := by
    dsimp [D332]; rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num
  linarith

end Helpers

/-- Low even-exponent range `q ∈ [25000, 200000)` containing the Fermat primes 65537 and 114689. -/
def H1 : Prop :=
  ∀ q ∈ Finset.Ico 25000 200000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) → q ∈ S → (∀ r ∈ S, q ≤ r) →
    Even (n.factorization q) →
    (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ 1 + q ^ (n.factorization q) ∧
      ((p ∈ S ∧ q < p) ∨ (68378 ≤ p ∧ p % 3 = 1 ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n))) →
    padicValNat 2 n ≤ A

/-- Medium even-exponent range `q ∈ [200000, 5000000)` with 64-divisible 2-adic valuation and second repeated prime below 226000000. -/
def H2 : Prop :=
  ∀ q ∈ Finset.Ico 200000 5000000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 64 ≤ padicValNat 2 n → padicValNat 2 n % 8192 ≠ 4096 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) → q ∈ S → (∀ r ∈ S, q ≤ r) →
    Even (n.factorization q) →
    (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ 1 + q ^ (n.factorization q) ∧
      ((p ∈ S ∧ q < p) ∨ (68378 ≤ p ∧ p % 3 = 1 ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n))) →
    (∃ w ∈ S, q < w ∧ w < 226000000 ∧ ∀ r ∈ S, r ≠ q → w ≤ r) →
    padicValNat 2 n ≤ A

/-- Upper surviving even-exponent range `q ∈ [5000000, 33200000)` (after eliminating `q ≥ 33200000`) with 64-divisible 2-adic valuation and second repeated prime below 49000000. -/
def H3 : Prop :=
  ∀ q ∈ Finset.Ico 5000000 33200000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 64 ≤ padicValNat 2 n → padicValNat 2 n % 8192 ≠ 4096 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) → q ∈ S → (∀ r ∈ S, q ≤ r) →
    Even (n.factorization q) →
    (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ 1 + q ^ (n.factorization q) ∧
      ((p ∈ S ∧ q < p) ∨ (68378 ≤ p ∧ p % 3 = 1 ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n))) →
    (∃ w ∈ S, q < w ∧ w < 49000000 ∧ ∀ r ∈ S, r ≠ q → w ≤ r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 q hq
  rw [Finset.mem_Ico] at hq
  by_cases hq1 : q < 200000
  · exact h1 q (Finset.mem_Ico.mpr ⟨hq.1, hq1⟩)
  · by_cases hq2 : q < 5000000
    · obtain ⟨A, hA⟩ := h2 q (Finset.mem_Ico.mpr ⟨le_of_not_gt hq1, hq2⟩)
      refine ⟨A, ?_⟩
      intro n hn nsq S mem adm product _h4 d3 d5 d7 d19 res h16 h64 d31 d223 d607 d3967 h48 thin floor
        d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap qS least heven hsucc
      obtain ⟨hd64, hle64, hn4096⟩ := val2_upgrade hn d5 mem floor h16 h64 h48 (le_trans (by decide) (le_of_not_gt hq1)) least
      have hw := second_prime_of_prod (q0 := 200000) (M := 226000000) (by decide) (le_of_not_gt hq1) (by decide)
        qS least htwo card thick cap_200000
      exact hA n hn nsq S mem adm product d3 d5 d7 d19 res hd64 hle64 hn4096 d31 d223 d607 d3967 thin floor
        d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap qS least heven hsucc hw
    · by_cases hq3 : q < 33200000
      · obtain ⟨A, hA⟩ := h3 q (Finset.mem_Ico.mpr ⟨le_of_not_gt hq2, hq3⟩)
        refine ⟨A, ?_⟩
        intro n hn nsq S mem adm product _h4 d3 d5 d7 d19 res h16 h64 d31 d223 d607 d3967 h48 thin floor
          d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap qS least heven hsucc
        obtain ⟨hd64, hle64, hn4096⟩ := val2_upgrade hn d5 mem floor h16 h64 h48 (le_trans (by decide) (le_of_not_gt hq2)) least
        have hw := second_prime_of_prod (q0 := 5000000) (M := 49000000) (by decide) (le_of_not_gt hq2) (by decide)
          qS least htwo card thick cap_5000000
        exact hA n hn nsq S mem adm product d3 d5 d7 d19 res hd64 hle64 hn4096 d31 d223 d607 d3967 thin floor
          d8191 no7933 d16381 no19423 f126 f131 thick card small htwo gap qS least heven hsucc hw
      · refine ⟨0, ?_⟩
        intro n hn _nsq S mem adm product _h4 d3 d5 d7 d19 _res _h16 _h64 d31 d223 d607 d3967 h48 thin floor
          d8191 _no7933 d16381 no19423 f126 f131 _thick _card small _htwo _gap _qS least _heven _hsucc
        exact False.elim (not_ge_33200000 hn mem adm product d3 d5 d7 d19 d31 d223 d607 d3967 h48 thin floor
          d8191 d16381 no19423 f126 f131 small (fun r hr => le_trans (le_of_not_gt hq3) (least r hr)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
