import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

/-!
Congruence, lower-bound, and 2-adic parity split for `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H2`:

For every counted prime `p ∈ S` with `a % 4 = 2`, `p ∣ 1 + 2 ^ a`, `p % 3 = 1`, and witness `q ∈ S`
satisfying `r := ordCompl[2] (1 + q) ∈ S`, `32 ∣ 1 + q`, `q % 3 = 1`, and `1 + p = 2 * q`:
1. Unconditionally, `q % 96 = 31`, `p % 192 = 61`, `q % 5 ≠ 3`, `5 ≤ r`, `607 ≤ q`, and `1213 ≤ p`
   (the six candidates `q < 607` with `q % 96 = 31` fail either `3 ≤ r`, `q.Prime`, or `p.Prime`).
2. Splitting by the parity of `v := (1 + q).factorization 2`:
   - `H1` (`Odd v`): forces `r % 3 = 1` and `7 ≤ r`.
   - `H2` (`Even v`): forces `64 ∣ 1 + q`, `r % 3 = 2`, `q % 192 = 127`, `p % 384 = 253`,
     `1279 ≤ q`, and `2557 ≤ p` (the six candidates `q < 1279` with `q % 192 = 127` fail either
     `3 ≤ r`, `q.Prime`, or `p.Prime`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R1

private lemma base_congruences {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr3 : 3 ≤ ordCompl[2] (1 + q)) (h32 : 32 ∣ 1 + q) (hq3 : q % 3 = 1) (hpq : 1 + p = 2 * q) :
    q % 96 = 31 ∧ p % 192 = 61 ∧ q % 5 ≠ 3 ∧ 607 ≤ q ∧ 1213 ≤ p := by
  have hq96 : q % 96 = 31 := by omega
  have hp192 : p % 192 = 61 := by omega
  have hq5 : q % 5 ≠ 3 := by
    intro h3
    have h5p : 5 ∣ p := by omega
    have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p).symm
    omega
  have hq607 : 607 ≤ q := by
    by_contra hlt
    have hcases : q = 31 ∨ q = 127 ∨ q = 223 ∨ q = 319 ∨ q = 415 ∨ q = 511 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (2 ^ 5 : ℕ).factorization 2 = 5 := by rw [Nat.prime_two.factorization_pow]; simp
      have h2 : (1 + 31 : ℕ) = 2 ^ 5 := by norm_num
      have : ordCompl[2] (1 + 31) = 1 := by rw [h2, h1]; norm_num
      omega
    · have h1 : (2 ^ 7 : ℕ).factorization 2 = 7 := by rw [Nat.prime_two.factorization_pow]; simp
      have h2 : (1 + 127 : ℕ) = 2 ^ 7 := by norm_num
      have : ordCompl[2] (1 + 127) = 1 := by rw [h2, h1]; norm_num
      omega
    · have hp_eq : p = 445 := by omega
      rw [hp_eq] at hp
      exact absurd hp (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
  exact ⟨hq96, hp192, hq5, hq607, by omega⟩

private lemma odd_val_props {q : ℕ} (hrp : (ordCompl[2] (1 + q)).Prime)
    (hr3 : 3 ≤ ordCompl[2] (1 + q)) (hq3 : q % 3 = 1)
    (hodd : Odd ((1 + q).factorization 2)) :
    ordCompl[2] (1 + q) % 3 = 1 ∧ 7 ≤ ordCompl[2] (1 + q) := by
  set v := (1 + q).factorization 2
  set r := ordCompl[2] (1 + q)
  have hmul : 2 ^ v * r = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  obtain ⟨k, hk⟩ := hodd
  have h2v : 2 ^ v % 3 = 2 := by
    rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr_mod : r % 3 = 1 := by
    have h1 : (2 ^ v * r) % 3 = 2 := by omega
    rw [Nat.mul_mod, h2v] at h1
    omega
  have hr7 : 7 ≤ r := by
    by_contra hlt
    have : r = 4 := by omega
    rw [this] at hrp
    exact absurd hrp (by decide)
  exact ⟨hr_mod, hr7⟩

private lemma even_val_props {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr3 : 3 ≤ ordCompl[2] (1 + q)) (h32 : 32 ∣ 1 + q) (hq3 : q % 3 = 1) (hpq : 1 + p = 2 * q)
    (heven : Even ((1 + q).factorization 2)) :
    64 ∣ 1 + q ∧ ordCompl[2] (1 + q) % 3 = 2 ∧ q % 192 = 127 ∧ p % 384 = 253 ∧
      1279 ≤ q ∧ 2557 ≤ p := by
  set v := (1 + q).factorization 2
  set r := ordCompl[2] (1 + q)
  have hv5 : 5 ≤ v := by
    have hd : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
  obtain ⟨k, hk⟩ := heven
  have hv6 : 6 ≤ v := by omega
  have h64 : 64 ∣ 1 + q := by
    have : 2 ^ 6 ∣ 1 + q := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hv6
    simpa using this
  have hmul : 2 ^ v * r = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h2v : 2 ^ v % 3 = 1 := by
    rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
    norm_num
  have hr_mod : r % 3 = 2 := by
    have h1 : (2 ^ v * r) % 3 = 2 := by omega
    rw [Nat.mul_mod, h2v] at h1
    omega
  have hq192 : q % 192 = 127 := by omega
  have hp384 : p % 384 = 253 := by omega
  have hq1279 : 1279 ≤ q := by
    by_contra hlt
    have hcases : q = 127 ∨ q = 319 ∨ q = 511 ∨ q = 703 ∨ q = 895 ∨ q = 1087 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (2 ^ 7 : ℕ).factorization 2 = 7 := by rw [Nat.prime_two.factorization_pow]; simp
      have h2 : (1 + 127 : ℕ) = 2 ^ 7 := by norm_num
      have : ordCompl[2] (1 + 127) = 1 := by rw [h2, h1]; norm_num
      omega
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · have hp_eq : p = 2173 := by omega
      rw [hp_eq] at hp
      exact absurd hp (by norm_num)
  exact ⟨h64, hr_mod, hq192, hp384, hq1279, by omega⟩

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2 ^ a ∧ p % 192 = 61 ∧ 1213 ≤ p ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 96 = 31 ∧ q % 5 ≠ 3 ∧ 607 ≤ q ∧
          1 + p = 2 * q ∧ Odd ((1 + q).factorization 2) ∧
          ordCompl[2] (1 + q) % 3 = 1 ∧ 7 ≤ ordCompl[2] (1 + q))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2 ^ a ∧ p % 384 = 253 ∧ 2557 ≤ p ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 64 ∣ 1 + q ∧ q % 192 = 127 ∧ q % 5 ≠ 3 ∧ 1279 ≤ q ∧
          1 + p = 2 * q ∧ Even ((1 + q).factorization 2) ∧
          ordCompl[2] (1 + q) % 3 = 2)).card ≤ K

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 c hc hcsq
  obtain ⟨K1, hK1⟩ := h1 c hc hcsq
  obtain ⟨K2, hK2⟩ := h2 c hc hcsq
  refine ⟨K1 + K2, ?_⟩
  intro a S b u ha hScard hSIcc hSp hbal
  let A := S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2 ^ a ∧ p % 3 = 1 ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)
  let A1 := S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2 ^ a ∧ p % 192 = 61 ∧ 1213 ≤ p ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 96 = 31 ∧ q % 5 ≠ 3 ∧ 607 ≤ q ∧
      1 + p = 2 * q ∧ Odd ((1 + q).factorization 2) ∧
      ordCompl[2] (1 + q) % 3 = 1 ∧ 7 ≤ ordCompl[2] (1 + q))
  let A2 := S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2 ^ a ∧ p % 384 = 253 ∧ 2557 ≤ p ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 64 ∣ 1 + q ∧ q % 192 = 127 ∧ q % 5 ≠ 3 ∧ 1279 ≤ q ∧
      1 + p = 2 * q ∧ Even ((1 + q).factorization 2) ∧
      ordCompl[2] (1 + q) % 3 = 2)
  have hsub : A ⊆ A1 ∪ A2 := by
    intro p hp
    obtain ⟨hpS, ha4, hp2a, hp3, q, hqS, hrS, h32, hq3, hpq⟩ := Finset.mem_filter.mp hp
    have hr3 : 3 ≤ ordCompl[2] (1 + q) := (Finset.mem_Icc.mp (hSIcc hrS)).1
    obtain ⟨hq96, hp192, hq5, hq607, hp1213⟩ :=
      base_congruences (hSp p hpS).1 (hSp q hqS).1 hr3 h32 hq3 hpq
    by_cases hodd : Odd ((1 + q).factorization 2)
    · obtain ⟨hr_mod, hr7⟩ := odd_val_props (hSp _ hrS).1 hr3 hq3 hodd
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr
        ⟨hpS, ha4, hp2a, hp192, hp1213, q, hqS, hrS, h32, hq96, hq5, hq607, hpq, hodd, hr_mod, hr7⟩
    · have heven : Even ((1 + q).factorization 2) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨h64, hr_mod, hq192, hp384, hq1279, hp2557⟩ :=
        even_val_props (hSp p hpS).1 (hSp q hqS).1 hr3 h32 hq3 hpq heven
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr
        ⟨hpS, ha4, hp2a, hp384, hp2557, q, hqS, hrS, h64, hq192, hq5, hq1279, hpq, heven, hr_mod⟩
  have hA1 : A1.card ≤ K1 := hK1 a S ha hScard hSIcc hSp hbal
  have hA2 : A2.card ≤ K2 := hK2 a S ha hScard hSIcc hSp hbal
  calc A.card ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
    _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    _ ≤ K1 + K2 := Nat.add_le_add hA1 hA2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R1
