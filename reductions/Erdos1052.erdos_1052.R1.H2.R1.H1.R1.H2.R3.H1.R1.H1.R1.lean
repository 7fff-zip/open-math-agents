import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1
import Mathlib

/-! # Mersenne-exponent primality and primitive odd-order factor for `R3.H1.R1.H1`

Absorbing `p ≤ 8190` into `B ≥ 8190` eliminates every base divisor `p ∣ 1 + z` (since `z < 2100`)
and upgrades to `8191 ≤ p`, forcing `(p + 1).factorization 2` to be a prime `≥ 13`.
Using `(-z : ZMod p)` of odd order dividing both `e = n.factorization z` and
`(p - 1) / 2 = 2 ^ ((p + 1).factorization 2 - 1) - 1`, we prove that an odd prime `q` divides
both `n.factorization z` and `2 ^ ((p + 1).factorization 2 - 1) - 1`, and split cleanly by
`z % 3 = 2` (`H1`, where `n.factorization z % 6 = 1` forces `5 ≤ q`, and `z = 5` upgrades to
`43 ≤ n.factorization 5`) versus `z % 3 = 1` (`H2`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1.R1.H1
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    z % 3 = 2 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 6 = 1 → 7 ≤ n.factorization z →
    (z = 5 → 43 ≤ n.factorization 5 ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 → p ∣ 1 + z ^ n.factorization z →
      8191 ≤ p → ¬ p ∣ 1 + z → ((p + 1).factorization 2).Prime → 13 ≤ (p + 1).factorization 2 →
      (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ n.factorization z ∧
        q ∣ 2 ^ ((p + 1).factorization 2 - 1) - 1) →
      p ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    z % 3 = 1 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    Odd (n.factorization z) → 3 ≤ n.factorization z →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 → p ∣ 1 + z ^ n.factorization z →
      8191 ≤ p → ¬ p ∣ 1 + z → ((p + 1).factorization 2).Prime → 13 ≤ (p + 1).factorization 2 →
      (∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ n.factorization z ∧
        q ∣ 2 ^ ((p + 1).factorization 2 - 1) - 1) →
      p ≤ B

lemma sub_one_dvd_pow_sub_one (a m : ℕ) : a - 1 ∣ a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases ha : 1 ≤ a
    · refine ⟨a * c + 1, ?_⟩
      have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
      have h2 : 1 ≤ a ^ (m + 1) := Nat.one_le_pow (m + 1) a ha
      zify [ha, h1, h2] at hc ⊢
      rw [pow_succ']
      linear_combination (a : ℤ) * hc
    · have ha0 : a = 0 := by omega
      subst ha0
      simp

lemma mersenne_exp_prime {p k : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k) (heq : p + 1 = 2 ^ k) :
    k.Prime := by
  let d := k.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ k := Nat.minFac_dvd k
  obtain ⟨m, hm⟩ := hd_dvd
  have hsub_dvd : 2 ^ d - 1 ∣ 2 ^ k - 1 := by
    rw [hm, pow_mul]
    exact sub_one_dvd_pow_sub_one (2 ^ d) m
  have hp_sub : 2 ^ k - 1 = p := by omega
  rw [hp_sub] at hsub_dvd
  have hd2 : 2 ≤ d := hd_prime.two_le
  have hpow4 : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hd2)
  have h_eq_p : p = 2 ^ d - 1 := (hp.dvd_iff_eq (by omega)).mp hsub_dvd
  have hpow_eq : 2 ^ d = 2 ^ k := by omega
  have hdk : d = k := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
  exact hdk ▸ hd_prime

lemma exists_odd_prime_common_div {p k z e : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k)
    (hp_eq : p + 1 = 2 ^ k) (he_odd : Odd e) (hdvd : p ∣ 1 + z ^ e) (hndvd1 : ¬ p ∣ 1 + z) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ e ∧ q ∣ 2 ^ (k - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he_pos : 0 < e := by obtain ⟨_, rfl⟩ := he_odd; omega
  let x : ZMod p := - (z : ZMod p)
  have h0 : ((1 + z ^ e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + z ^ e) p).mpr hdvd
  push_cast at h0
  have hze : (z : ZMod p) ^ e = -1 := by linear_combination h0
  have hxe : x ^ e = 1 := by
    dsimp [x]
    rw [he_odd.neg_pow, hze, neg_neg]
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : e ≠ 0)] at hxe
    exact zero_ne_one hxe
  have hxp1 : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  have hp_sub1 : p - 1 = 2 * (2 ^ (k - 1) - 1) := by omega
  rw [hp_sub1] at hxp1
  have hd_e : orderOf x ∣ e := orderOf_dvd_of_pow_eq_one hxe
  have hd_2m : orderOf x ∣ 2 * (2 ^ (k - 1) - 1) := orderOf_dvd_of_pow_eq_one hxp1
  have hord_odd : Odd (orderOf x) := Odd.of_dvd_nat he_odd hd_e
  have hcop2 : Nat.Coprime (orderOf x) 2 := Nat.coprime_two_right.mpr hord_odd
  have hd_m : orderOf x ∣ 2 ^ (k - 1) - 1 := hcop2.dvd_of_dvd_mul_left hd_2m
  have hord_ne1 : orderOf x ≠ 1 := by
    intro h1
    have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
    have hcast0 : ((1 + z : ℕ) : ZMod p) = 0 := by
      push_cast
      dsimp [x] at hx1
      linear_combination -hx1
    exact hndvd1 ((ZMod.natCast_eq_zero_iff (1 + z) p).mp hcast0)
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hord_ne1
  exact ⟨q, hqp, Odd.of_dvd_nat hord_odd hqd, hqd.trans hd_e, hqd.trans hd_m⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨8190 + B1 + B2, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7 he_odd p hp hmers hdvd
  by_cases hp_big : 8191 ≤ p
  · have hn0 : n ≠ 0 := hn.2.ne'
    have hpp : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
    have hndvd1 : ¬ p ∣ 1 + z := by
      intro h1z
      have := Nat.le_of_dvd (by omega : 0 < 1 + z) h1z
      omega
    have hk13 : 13 ≤ (p + 1).factorization 2 := by
      by_contra hlt
      have hle : 2 ^ (p + 1).factorization 2 ≤ 2 ^ 12 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hk_prime : ((p + 1).factorization 2).Prime :=
      mersenne_exp_prime hpp (by omega) hmers
    obtain ⟨q, hqp, hq_odd, hq_e, hq_m⟩ :=
      exists_odd_prime_common_div hpp (by omega) hmers he_odd hdvd hndvd1
    have hzs : z ^ 2 ∣ n := ((hrep z).mpr rfl).2.2
    have he_ge2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn0).mp hzs
    have he_ge3 : 3 ≤ n.factorization z := by
      have ⟨_, _⟩ := he_odd
      omega
    have hz_not3 : z % 3 ≠ 0 := by
      intro hz0
      rcases hz.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz0) with _ | _ <;> omega
    have hz_mod3 : z % 3 = 2 ∨ z % 3 = 1 := by omega
    rcases hz_mod3 with hz2 | hz1
    · have he_mod6 : n.factorization z % 6 = 1 := hmod hz2 he_odd
      have he_ge7 : 7 ≤ n.factorization z := by omega
      have hq_ne3 : q ≠ 3 := by
        intro hq3
        rw [hq3] at hq_e
        omega
      have hq5 : 5 ≤ q := by
        have ⟨_, _⟩ := hq_odd
        have := hqp.two_le
        omega
      have h5' : z = 5 → 43 ≤ n.factorization 5 ∧
          ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
            n.factorization 5 % (2 * d) ≠ d := by
        intro hz5
        obtain ⟨h5a, h5b⟩ := h5 hz5
        subst z
        refine ⟨?_, h5b⟩
        rcases h5a with h2 | h4 | h41
        · omega
        · omega
        · omega
      have := hB1 n hn z hz hlo hhi hz2 hrep he_mod6 he_ge7 h5' p hp hmers hdvd
        hp_big hndvd1 hk_prime hk13 ⟨q, hqp, hq5, hq_e, hq_m⟩
      omega
    · have hz7 : 7 ≤ z := by omega
      have := hB2 n hn z hz hz7 hhi hz1 hrep h7 he_odd he_ge3 p hp hmers hdvd
        hp_big hndvd1 hk_prime hk13 ⟨q, hqp, hq_odd, hq_e, hq_m⟩
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R1
