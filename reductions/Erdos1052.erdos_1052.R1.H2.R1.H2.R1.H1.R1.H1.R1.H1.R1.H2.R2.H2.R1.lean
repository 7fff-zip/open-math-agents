import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

private def BaseHyp (p n : ℕ) (S : Finset ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
  (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) ∧
  (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
  4 ∣ padicValNat 2 n ∧ 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
    ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
    ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
  16 ∣ padicValNat 2 n ∧ padicValNat 2 n % 64 ≠ 32 ∧
  31 ∣ n ∧
  (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
  223 ∣ n ∧ 607 ∣ n ∧ 48 ≤ padicValNat 2 n ∧
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) ∧
  2 ≤ S.card ∧ S.card ≤ 46 ∧
  padicValNat 2 n % 128 = 64 ∧
  5 ≤ p ∧ p ∣ padicValNat 2 n ∧ 64 * p ≤ padicValNat 2 n

private lemma pow_ten_le_ratio {z : ℚ} (hz : 128 ≤ z) :
    (1 + 5 / z) ^ 10 ≤ (z + 1) / (z - 49) := by
  have hz0 : (0 : ℚ) < z := by linarith
  have hz49 : (0 : ℚ) < z - 49 := by linarith
  have h1 : 1 + 5 / z = (z + 5) / z := by field_simp [hz0.ne']
  rw [h1, div_pow, div_le_div_iff₀ (pow_pos hz0 10) hz49]
  have ht : (0 : ℚ) ≤ z - 128 := by linarith
  set t := z - 128
  have hz_eq : z = t + 128 := by linarith
  rw [hz_eq]
  have hid : (t + 128 + 1) * (t + 128) ^ 10 - (t + 128 + 5) ^ 10 * (t + 128 - 49) =
      15478236115727040413225 + 1059793173924490734425 * t + 32253036785387003275 * t ^ 2 +
      572623864098168075 * t ^ 3 + 6536051606183850 * t ^ 4 + 49739698269450 * t ^ 5 +
      252367045350 * t ^ 6 + 823208550 * t ^ 7 + 1566525 * t ^ 8 + 1325 * t ^ 9 := by ring
  have hpos : (0 : ℚ) ≤ (t + 128 + 1) * (t + 128) ^ 10 - (t + 128 + 5) ^ 10 * (t + 128 - 49) := by
    rw [hid]; positivity
  linarith

private lemma card_S_le_46 {S : Finset ℕ}
    (hS128 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hlow : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 46 := by
  by_contra hgt
  have h47 : 47 ≤ S.card := by omega
  have h47Q : (47 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h47
  have hterm : ∀ z ∈ S, (1 + 5 / (z : ℚ)) ^ 10 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    obtain ⟨hz128, hzS⟩ := hS128 z hz
    have hz128Q : (128 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz128
    have hden_pos : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have hzSQ : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hzS
      linarith
    have hden_le : (z : ℚ) - 2 - (S.card : ℚ) ≤ (z : ℚ) - 49 := by linarith
    have hnum_nonneg : (0 : ℚ) ≤ (z : ℚ) + 1 := by linarith
    calc (1 + 5 / (z : ℚ)) ^ 10 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 49) := pow_ten_le_ratio hz128Q
      _ ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have hprod_le : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ^ 10 ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod
    · intro z hz
      have hz128Q : (128 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hS128 z hz).1
      positivity
    · exact hterm
  have hpow_lt : (5001 / 5000 : ℚ) ^ 10 < (∏ z ∈ S, (1 + 5 / (z : ℚ))) ^ 10 :=
    pow_lt_pow_left₀ hlow (by norm_num) (by norm_num)
  have hnum_gt : (2101 / 2097 : ℚ) < (5001 / 5000 : ℚ) ^ 10 := by norm_num
  linarith

private lemma prime_ge_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  have hp_ge2 := hp.two_le
  have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
  omega

private lemma dvd_64_mul_le {a p : ℕ} (h128 : a % 128 = 64) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpdvd : p ∣ a) : 64 * p ≤ a := by
  have h64dvd : 64 ∣ a := by omega
  have hcop : Nat.Coprime 64 p := by
    have h2cop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
    simpa [show (64 : ℕ) = 2 ^ 6 by norm_num] using h2cop.pow_left 6
  have hmuldvd : 64 * p ∣ a := hcop.mul_dvd_of_dvd_of_dvd h64dvd hpdvd
  exact Nat.le_of_dvd (by omega) hmuldvd

/-- Branch with `274177 ∈ S` (`274177 ^ 2 ∣ n`), together with `S.card ≤ 46`, `5 ≤ p`, and `64 * p ≤ padicValNat 2 n`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 13 → ∃ E : ℕ,
    ∀ n : ℕ, ∀ S : Finset ℕ, BaseHyp p n S →
      274177 ∈ S → 274177 ^ 2 ∣ n → (padicValNat 2 n).factorization p ≤ E

/-- Branch with `137089 ∈ S` (`137089 ^ 2 ∣ n`), together with `S.card ≤ 46`, `5 ≤ p`, and `64 * p ≤ padicValNat 2 n`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 13 → ∃ E : ℕ,
    ∀ n : ℕ, ∀ S : Finset ℕ, BaseHyp p n S →
      137089 ∈ S → 137089 ^ 2 ∣ n → (padicValNat 2 n).factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 p hp hp2 hp3 hp13
  obtain ⟨E₁, hE₁⟩ := h1 p hp hp2 hp3 hp13
  obtain ⟨E₂, hE₂⟩ := h2 p hp hp2 hp3 hp13
  refine ⟨max E₁ E₂, ?_⟩
  intro n hup hnsq S hS hS128 hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48
    hlow hSc2 h128 hdisj hpdvd
  have hSc46 : S.card ≤ 46 := card_S_le_46 hS128 hcap hlow
  have hp5 : 5 ≤ p := prime_ge_five hp hp2 hp3
  have h64p_le : 64 * p ≤ padicValNat 2 n := dvd_64_mul_le h128 hp hp2 hpdvd
  have hbase : BaseHyp p n S :=
    ⟨hup, hnsq, hS, hS128, hcap, h4, h3, h5, h7, h19, hN, h16, h64, h31, hsmall, h223, h607,
     h48, hlow, hSc2, hSc46, h128, hp5, hpdvd, h64p_le⟩
  rcases hdisj with h274 | h137
  · have h274p : Nat.Prime 274177 := by norm_num
    have h274S : 274177 ∈ S := (hS 274177).mpr ⟨h274p, by norm_num, h274⟩
    exact le_trans (hE₁ n S hbase h274S h274) (le_max_left E₁ E₂)
  · have h137p : Nat.Prime 137089 := by norm_num
    have h137S : 137089 ∈ S := (hS 137089).mpr ⟨h137p, by norm_num, h137⟩
    exact le_trans (hE₂ n S hbase h137S h137) (le_max_right E₁ E₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
