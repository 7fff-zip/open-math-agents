import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

/-!
Split `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H3` by the short-shift shape
(`1 + p = 2 * q` vs `1 + p = 8 * q`) and strengthen both branches unconditionally:

1. For any unary predecessor `x ∈ S` of `p` (`ordCompl[2] (1 + x) = p`) with `p % 3 = 1` and
   `7 ≤ p`, `Odd ((1 + x).factorization 2)` and `x % 3 = 1` (even exponent forces `3 ∣ x` with
   `x ≥ 27`, contradicting `x.Prime`), and `2 * p - 1 ≤ x`.
2. In the `1 + p = 2 * q` branch (`H1`), `q % 96 = 31`, `p % 192 = 61`, `q % 5 ≠ 3`, `607 ≤ q`,
   `1213 ≤ p`, and `2425 ≤ x`.
3. In the `1 + p = 8 * q` branch (`H2`), `q % 96 = 31`, `p % 768 = 247`, `q % 5 ≠ 2`, `223 ≤ q`,
   `1783 ≤ p`, and `3565 ≤ x`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R1

private lemma pred_odd_exp {x p : ℕ} (hx : x.Prime) (hp7 : 7 ≤ p) (hp3 : p % 3 = 1)
    (hord : ordCompl[2] (1 + x) = p) :
    Odd ((1 + x).factorization 2) ∧ x % 3 = 1 ∧ 2 * p ≤ 1 + x := by
  set k := (1 + x).factorization 2
  have hmul : 2 ^ k * p = 1 + x := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
    rw [hord] at h
    exact h
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hmul
    have hx_odd : Odd x := hx.odd_of_ne_two (by omega)
    have hp_odd : Odd p := by
      have h2 : ¬ 2 ∣ p := hord ▸ Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + x ≠ 0)
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨a, ha⟩ := hx_odd
    obtain ⟨b, hb⟩ := hp_odd
    omega
  have hk_odd : Odd k := by
    by_contra hnot
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnot
    have hj1 : 1 ≤ j := by omega
    have h2k : 2 ^ k % 3 = 1 := by
      rw [hj, show j + j = 2 * j by omega, pow_mul, Nat.pow_mod]
      norm_num
    have h3x : 3 ∣ x := by
      have hmod : (2 ^ k * p) % 3 = 1 := by rw [Nat.mul_mod, h2k, hp3]
      omega
    have hx3 : x = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp h3x).symm
    have h2k4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  have hx3mod : x % 3 = 1 := by
    obtain ⟨j, hj⟩ := hk_odd
    have h2k : 2 ^ k % 3 = 2 := by
      rw [hj, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hmod : (2 ^ k * p) % 3 = 2 := by rw [Nat.mul_mod, h2k, hp3]
    omega
  have h2k2 : 2 ≤ 2 ^ k :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk_pos)
  exact ⟨hk_odd, hx3mod, by nlinarith⟩

private lemma branch_two_props {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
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

private lemma branch_eight_props {p q : ℕ} (hp : p.Prime)
    (hr3 : 3 ≤ ordCompl[2] (1 + q)) (h32 : 32 ∣ 1 + q) (hq3 : q % 3 = 1) (hpq : 1 + p = 8 * q) :
    q % 96 = 31 ∧ p % 768 = 247 ∧ q % 5 ≠ 2 ∧ 223 ≤ q ∧ 1783 ≤ p := by
  have hq96 : q % 96 = 31 := by omega
  have hp768 : p % 768 = 247 := by omega
  have hq5 : q % 5 ≠ 2 := by
    intro h2
    have h5p : 5 ∣ p := by omega
    have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p).symm
    omega
  have hq223 : 223 ≤ q := by
    by_contra hlt
    have hcases : q = 31 ∨ q = 127 := by omega
    rcases hcases with rfl | rfl
    · have h1 : (2 ^ 5 : ℕ).factorization 2 = 5 := by rw [Nat.prime_two.factorization_pow]; simp
      have h2 : (1 + 31 : ℕ) = 2 ^ 5 := by norm_num
      have : ordCompl[2] (1 + 31) = 1 := by rw [h2, h1]; norm_num
      omega
    · have h1 : (2 ^ 7 : ℕ).factorization 2 = 7 := by rw [Nat.prime_two.factorization_pow]; simp
      have h2 : (1 + 127 : ℕ) = 2 ^ 7 := by norm_num
      have : ordCompl[2] (1 + 127) = 1 := by rw [h2, h1]; norm_num
      omega
  exact ⟨hq96, hp768, hq5, hq223, by omega⟩

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 192 = 61 ∧ 1213 ≤ p ∧
        (∃ x ∈ S, ordCompl[2] (1 + x) = p ∧ Odd ((1 + x).factorization 2) ∧ x % 3 = 1 ∧ 2425 ≤ x) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 96 = 31 ∧ q % 5 ≠ 3 ∧ 607 ≤ q ∧
          1 + p = 2 * q)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 768 = 247 ∧ 1783 ≤ p ∧
        (∃ x ∈ S, ordCompl[2] (1 + x) = p ∧ Odd ((1 + x).factorization 2) ∧ x % 3 = 1 ∧ 3565 ≤ x) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 96 = 31 ∧ q % 5 ≠ 2 ∧ 223 ≤ q ∧
          1 + p = 8 * q)).card ≤ K

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H3 := by
  intro h1 h2 c hc hcsq
  obtain ⟨K1, hK1⟩ := h1 c hc hcsq
  obtain ⟨K2, hK2⟩ := h2 c hc hcsq
  refine ⟨K1 + K2, ?_⟩
  intro a S b u ha hScard hSIcc hSp hbal
  let A := S.filter (fun p => p % 3 = 1 ∧ (∃ x ∈ S, ordCompl[2] (1 + x) = p) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧
      (1 + p = 2 * q ∨ 1 + p = 8 * q))
  let A1 := S.filter (fun p => p % 192 = 61 ∧ 1213 ≤ p ∧
    (∃ x ∈ S, ordCompl[2] (1 + x) = p ∧ Odd ((1 + x).factorization 2) ∧ x % 3 = 1 ∧ 2425 ≤ x) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 96 = 31 ∧ q % 5 ≠ 3 ∧ 607 ≤ q ∧
      1 + p = 2 * q)
  let A2 := S.filter (fun p => p % 768 = 247 ∧ 1783 ≤ p ∧
    (∃ x ∈ S, ordCompl[2] (1 + x) = p ∧ Odd ((1 + x).factorization 2) ∧ x % 3 = 1 ∧ 3565 ≤ x) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 96 = 31 ∧ q % 5 ≠ 2 ∧ 223 ≤ q ∧
      1 + p = 8 * q)
  have hsub : A ⊆ A1 ∪ A2 := by
    intro p hp
    obtain ⟨hpS, hp3, ⟨x, hxS, hxord⟩, q, hqS, hrS, h32, hq3, hpq⟩ := Finset.mem_filter.mp hp
    have hr3 : 3 ≤ ordCompl[2] (1 + q) := (Finset.mem_Icc.mp (hSIcc hrS)).1
    rcases hpq with hpq2 | hpq8
    · obtain ⟨hq96, hp192, hq5, hq607, hp1213⟩ :=
        branch_two_props (hSp p hpS).1 (hSp q hqS).1 hr3 h32 hq3 hpq2
      obtain ⟨hxodd, hx3, hx2p⟩ := pred_odd_exp (hSp x hxS).1 (by omega) hp3 hxord
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hpS, hp192, hp1213,
        ⟨x, hxS, hxord, hxodd, hx3, by omega⟩, q, hqS, hrS, h32, hq96, hq5, hq607, hpq2⟩
    · obtain ⟨hq96, hp768, hq5, hq223, hp1783⟩ :=
        branch_eight_props (hSp p hpS).1 hr3 h32 hq3 hpq8
      obtain ⟨hxodd, hx3, hx2p⟩ := pred_odd_exp (hSp x hxS).1 (by omega) hp3 hxord
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hpS, hp768, hp1783,
        ⟨x, hxS, hxord, hxodd, hx3, by omega⟩, q, hqS, hrS, h32, hq96, hq5, hq223, hpq8⟩
  have hA1 : A1.card ≤ K1 := hK1 a S ha hScard hSIcc hSp hbal
  have hA2 : A2.card ≤ K2 := hK2 a S ha hScard hSIcc hSp hbal
  calc A.card ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
    _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    _ ≤ K1 + K2 := Nat.add_le_add hA1 hA2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H3_R1
