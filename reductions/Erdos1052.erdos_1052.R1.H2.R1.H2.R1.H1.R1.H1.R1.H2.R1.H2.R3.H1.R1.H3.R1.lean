import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1.R1.H3.R1
Credit: @ALavault

Refines the nonpure 7933-donor branch by proving unconditionally:
1. Thin-kernel lower bound: every kernel prime z in S satisfies 25000 <= z.
2. Nonpure 7933-supplier structure: any simple prime q with 7933 | 1 + q, Even ((1 + q) / 7933),
   and (1 + q) / 7933 not a power of two satisfies 3538117 <= q and admits an odd prime divisor
   r != 7933 of (1 + q) / 7933 with r in {223, 607, 3967} or 5057 <= r (eliminating 3, 5, 7, 19, 31
   via unique simple-source collisions and 7933 via squarefreeness of simple shifts).
3. Three-way Fermat valuation split on padicValNat 2 n:
   - H1: a % 32 = 16, forcing 65537 in S and 4 | n.factorization 65537 (via 5 | 65537^2 + 1 colliding with 19),
   - H2: a % 128 = 64 (64 <= a), forcing 274177 | n, 274177 in S or 137089 in S,
         67280421310721 in S (certified prime by Lucas primality), and Even (n.factorization 67280421310721),
   - H3: 128 | a, upgrading 48 <= a to 128 <= a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

private lemma one_le_of_ge_48 {a : ℕ} (h : 48 ≤ a) : 1 ≤ a := by omega

private lemma split_16_mod_128 {a : ℕ} (h16 : 16 ∣ a) (hne : a % 64 ≠ 32) (h48 : 48 ≤ a) :
    a % 32 = 16 ∨ (a % 128 = 64 ∧ 64 ≤ a) ∨ (128 ∣ a ∧ 128 ≤ a) := by
  omega

private lemma eq_16_mul_odd {a : ℕ} (hm : a % 32 = 16) : a = 16 * (2 * (a / 32) + 1) := by omega

private lemma eq_64_mul_odd {a : ℕ} (hm : a % 128 = 64) : a = 64 * (2 * (a / 128) + 1) := by omega

private lemma eq_2_mul_odd_of_even_not_4 {e : ℕ} (hev : Even e) (hn4 : ¬ 4 ∣ e) :
    e = 2 * (2 * (e / 4) + 1) := by
  obtain ⟨m, rfl⟩ := hev
  omega

private lemma odd_mult_pow {b c m : ℕ} (hm : Odd m) : b ^ c + 1 ∣ b ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

private lemma zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 =
          ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 =
          ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 =
          ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 =
          ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 =
          ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem kernel_ge_25000 {S : Finset ℕ} (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) : ∀ z ∈ S, 25000 ≤ z := by
  intro z hz
  have hz0 : 0 < z := lt_of_lt_of_le (by decide : 0 < 128) (hadm z hz).1
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (1 + 5 / (w : ℚ)) ≤ ∏ w ∈ S, (1 + 5 / (w : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
      (fun w _ => by positivity)
      (fun w _ _ => le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_singleton] at h1
  by_contra hlt
  have hz' : (z : ℚ) ≤ 24999 := by exact_mod_cast (show z ≤ 24999 by omega)
  have hzpos : (0 : ℚ) < z := by exact_mod_cast hz0
  have hdiv : (5 : ℚ) / 24999 ≤ 5 / (z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzpos hz'
  linarith [h1.trans hthin]

private lemma four_dvd_fac_65537 {n : ℕ} (hUP : Erdos1052.IsUnitaryPerfect n)
    (h19 : 19 ∣ n) (hnsq19 : ¬ 19 ^ 2 ∣ n) (hnsq5 : ¬ 5 ^ 2 ∣ n)
    (h65537_n : 65537 ∣ n) (hev : Even (n.factorization 65537)) :
    4 ∣ n.factorization 65537 := by
  by_contra hn4
  have hn0 : n ≠ 0 := hUP.2.ne'
  have hf19 : n.factorization 19 = 1 := by
    have hp19 : Nat.Prime 19 := by norm_num
    have hpos := hp19.factorization_pos_of_dvd hn0 h19
    have hlt : ¬ 2 ≤ n.factorization 19 := fun h =>
      hnsq19 ((hp19.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have heq := eq_2_mul_odd_of_even_not_4 hev hn4
  have hd_pow : 65537 ^ 2 + 1 ∣ 65537 ^ n.factorization 65537 + 1 := by
    have h := odd_mult_pow (b := 65537) (c := 2) (m := 2 * (n.factorization 65537 / 4) + 1)
      ⟨n.factorization 65537 / 4, rfl⟩
    rwa [← heq] at h
  have hd5_65537 : 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [Nat.add_comm]
    exact dvd_trans (by norm_num : 5 ∣ 65537 ^ 2 + 1) hd_pow
  have hd5_19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by
    rw [hf19]
    norm_num
  have hm19 : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩
  have hm65 : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h65537_n, hn0⟩
  have hsub : ({19, 65537} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hm19, Finset.singleton_subset_iff.mpr hm65⟩
  have hprod_dvd :
      (∏ r ∈ ({19, 65537} : Finset ℕ), (1 + r ^ n.factorization r)) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hUP]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair (by decide : (19 : ℕ) ≠ 65537)] at hprod_dvd
  have h25_2n : 5 ^ 2 ∣ 2 * n :=
    dvd_trans (show 5 ^ 2 ∣ (1 + 19 ^ n.factorization 19) * (1 + 65537 ^ n.factorization 65537) from by
      rw [sq]; exact mul_dvd_mul hd5_19 hd5_65537) hprod_dvd
  exact hnsq5 (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime (5 ^ 2) 2) h25_2n)

private lemma donor_cofactor_extract {q : ℕ} (hdiv : 7933 ∣ 1 + q)
    (hev : Even ((1 + q) / 7933)) (hnot : ∀ t, (1 + q) / 7933 ≠ 2 ^ t) :
    ∃ t r : ℕ, 1 ≤ t ∧ r.Prime ∧ r ≠ 2 ∧ r ∣ (1 + q) / 7933 ∧ r ∣ q + 1 ∧
      2 ^ t * r ∣ (1 + q) / 7933 := by
  set k := (1 + q) / 7933
  have hk_eq : 7933 * k = 1 + q := Nat.mul_div_cancel' hdiv
  have hk0 : k ≠ 0 := by intro h; rw [h] at hk_eq; omega
  obtain ⟨t, d, hd_odd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have ht_z : t = 0 := by omega
    rw [ht_z, pow_zero, one_mul] at hkd
    rw [hkd] at hev
    exact (Nat.not_even_iff_odd.mpr hd_odd) hev
  have hd1 : d ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hkd
    exact hnot t hkd
  have hrp : d.minFac.Prime := Nat.minFac_prime hd1
  have hrd : d.minFac ∣ d := Nat.minFac_dvd d
  have hr2 : d.minFac ≠ 2 := by
    rintro h2
    have h2d : 2 ∣ d := h2 ▸ hrd
    exact hd_odd.not_two_dvd_nat h2d
  have hrk : d.minFac ∣ k := dvd_trans hrd ⟨2 ^ t, by rw [hkd, mul_comm]⟩
  have hpowk : 2 ^ t * d.minFac ∣ k := by
    rw [hkd]
    exact mul_dvd_mul_left (2 ^ t) hrd
  have hrq : d.minFac ∣ q + 1 := by
    rw [Nat.add_comm, ← hk_eq]
    exact dvd_mul_of_dvd_right hrk 7933
  exact ⟨t, d.minFac, ht1, hrp, hr2, hrk, hrq, hpowk⟩

private lemma q_ge_3538117 {q t r : ℕ} (hdiv : 7933 ∣ 1 + q) (ht1 : 1 ≤ t)
    (hr223 : 223 ≤ r) (hpowk : 2 ^ t * r ∣ (1 + q) / 7933) : 3538117 ≤ q := by
  have hk_eq : 7933 * ((1 + q) / 7933) = 1 + q := Nat.mul_div_cancel' hdiv
  have hk_pos : 0 < (1 + q) / 7933 := by omega
  have hle_k : 2 ^ t * r ≤ (1 + q) / 7933 := Nat.le_of_dvd hk_pos hpowk
  have hpow2 : 2 ≤ 2 ^ t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ht1
    simpa using h
  have h446 : 446 ≤ 2 ^ t * r := by nlinarith
  omega

private lemma ne_of_7933_dvd {q c : ℕ} (hdiv : 7933 ∣ 1 + q) (hc : c < 7932) : q ≠ c := by
  intro heq
  subst heq
  have hle : 7933 ≤ 1 + q := Nat.le_of_dvd (by omega) hdiv
  omega

private lemma sq_7933_of_dvd_k {q : ℕ} (hdiv : 7933 ∣ 1 + q) (hrk : 7933 ∣ (1 + q) / 7933) :
    7933 * 7933 ∣ q + 1 := by
  obtain ⟨m, hm⟩ := hrk
  have hk_eq : 7933 * ((1 + q) / 7933) = 1 + q := Nat.mul_div_cancel' hdiv
  refine ⟨m, ?_⟩
  rw [Nat.add_comm, ← hk_eq, hm]
  ring

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 32 = 16 → 48 ≤ padicValNat 2 n →
    65537 ∈ S → 4 ∣ n.factorization 65537 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, 3538117 ≤ q ∧ n.factorization q = 1 ∧ 7933 ∣ 1 + q ∧
      Even ((1 + q) / 7933) ∧ (∀ t, (1 + q) / 7933 ≠ 2 ^ t) ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 7933 ∧ (r ∈ ({223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ r) ∧
        r ∣ (1 + q) / 7933) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 128 = 64 → 64 ≤ padicValNat 2 n →
    274177 ∣ n → (274177 ∈ S ∨ 137089 ∈ S) →
    67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, 3538117 ≤ q ∧ n.factorization q = 1 ∧ 7933 ∣ 1 + q ∧
      Even ((1 + q) / 7933) ∧ (∀ t, (1 + q) / 7933 ≠ 2 ^ t) ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 7933 ∧ (r ∈ ({223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ r) ∧
        r ∣ (1 + q) / 7933) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    128 ∣ padicValNat 2 n → 128 ≤ padicValNat 2 n →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, 3538117 ≤ q ∧ n.factorization q = 1 ∧ 7933 ∣ 1 + q ∧
      Even ((1 + q) / 7933) ∧ (∀ t, (1 + q) / 7933 ≠ 2 ^ t) ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 7933 ∧ (r ∈ ({223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ r) ∧
        r ∣ (1 + q) / 7933) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hUP hnsqf S hS hadm hprod h4 h3 h5 h7 h19 hN h16 hne32 h31 hsmall
    h223 h607 h3967 h48 hthin h8191 h7933 hdonor
  have hS25000 : ∀ z ∈ S, 25000 ≤ z := kernel_ge_25000 hadm hthin
  have not_in_S {x : ℕ} (hx : x < 25000) : x ∉ S := fun hs => (not_le.mpr hx) (hS25000 x hs)
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (one_le_of_ge_48 h48)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hUP hS h2
  obtain ⟨S1, S5, S2, _, _, S4b, _, _⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by norm_num, h5, not_in_S (by norm_num)⟩
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by norm_num, by norm_num, h19, not_in_S (by norm_num)⟩
  have m223 : 223 ∈ P := (hmem 223).mpr ⟨by norm_num, by norm_num, h223, not_in_S (by norm_num)⟩
  have m607 : 607 ∈ P := (hmem 607).mpr ⟨by norm_num, by norm_num, h607, not_in_S (by norm_num)⟩
  have m3967 : 3967 ∈ P := (hmem 3967).mpr ⟨by norm_num, by norm_num, h3967, not_in_S (by norm_num)⟩
  have m7933 : 7933 ∈ P := (hmem 7933).mpr ⟨by norm_num, by norm_num, h7933, not_in_S (by norm_num)⟩
  have hdonor' :
      ∃ q ∈ n.primeFactors, 3538117 ≤ q ∧ n.factorization q = 1 ∧ 7933 ∣ 1 + q ∧
        Even ((1 + q) / 7933) ∧ (∀ t, (1 + q) / 7933 ≠ 2 ^ t) ∧
        ∃ r : ℕ, r.Prime ∧ r ≠ 7933 ∧ (r ∈ ({223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ r) ∧
          r ∣ (1 + q) / 7933 := by
    obtain ⟨q, hqpf, hq2, hqf1, hdiv, hev, hnot⟩ := hdonor
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqpf
    have hqS : q ∉ S := by
      intro hs
      have hsq := ((hS q).mp hs).2.2
      have h2le := (hqp.pow_dvd_iff_le_factorization hUP.2.ne').mp hsq
      rw [hqf1] at h2le
      exact absurd h2le (by decide)
    have hqP : q ∈ P := (hmem q).mpr ⟨hqp, hq2, hqn, hqS⟩
    obtain ⟨t, r, ht1, hrp, hr2, hrk, hrq, hpowk⟩ := donor_cofactor_extract hdiv hev hnot
    have hr_ne7933 : r ≠ 7933 := by
      rintro rfl
      exact S4b 7933 (by norm_num) (by norm_num) (not_in_S (by norm_num)) q hqP
        (sq_7933_of_dvd_k hdiv hrk)
    have hr_cls : r ∈ ({223, 607, 3967} : Finset ℕ) ∨ 5057 ≤ r := by
      by_cases hrS : r ∈ S
      · exact Or.inr (le_trans (by decide : 5057 ≤ 25000) (hS25000 r hrS))
      · have hrP : r ∈ P := S1 r hrp hr2 hrS q hqP hrq
        have hrn : r ∣ n := ((hmem r).mp hrP).2.2.1
        by_cases hlt : r < 5057
        · rcases hsmall r hrp hrn hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hr2
          · exact absurd (S2 3 (by norm_num) (by norm_num) (not_in_S (by norm_num))
              q hqP 5 m5 hrq (by norm_num)) (ne_of_7933_dvd hdiv (by decide))
          · exact absurd (S2 5 (by norm_num) (by norm_num) (not_in_S (by norm_num))
              q hqP 19 m19 hrq (by norm_num)) (ne_of_7933_dvd hdiv (by decide))
          · exact absurd (S2 7 (by norm_num) (by norm_num) (not_in_S (by norm_num))
              q hqP 223 m223 hrq (by norm_num)) (ne_of_7933_dvd hdiv (by decide))
          · exact absurd (S2 19 (by norm_num) (by norm_num) (not_in_S (by norm_num))
              q hqP 607 m607 hrq (by norm_num)) (ne_of_7933_dvd hdiv (by decide))
          · exact absurd (S2 31 (by norm_num) (by norm_num) (not_in_S (by norm_num))
              q hqP 3967 m3967 hrq (by norm_num)) (ne_of_7933_dvd hdiv (by decide))
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
        · exact Or.inr (Nat.le_of_not_lt hlt)
    have hr223 : 223 ≤ r := by
      rcases hr_cls with hmem3 | h5057
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
        rcases hmem3 with rfl | rfl | rfl <;> decide
      · exact le_trans (by decide : 223 ≤ 5057) h5057
    exact ⟨q, hqpf, q_ge_3538117 hdiv ht1 hr223 hpowk, hqf1, hdiv, hev, hnot,
      r, hrp, hr_ne7933, hr_cls, hrk⟩
  rcases split_16_mod_128 h16 hne32 h48 with hm32 | ⟨hm128, h64le⟩ | ⟨h128, h128le⟩
  · have hf4_dvd : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      have heq := eq_16_mul_odd hm32
      have hodd := odd_mult_pow (b := 2) (c := 16) (m := 2 * (padicValNat 2 n / 32) + 1)
        ⟨padicValNat 2 n / 32, rfl⟩
      rw [← heq] at hodd
      exact dvd_trans (by norm_num : 65537 ∣ 2 ^ 16 + 1) hodd
    have hs65 : 65537 ∈ S := by
      by_contra hN65
      have hp65 := S5 65537 (by norm_num) (by norm_num) hN65 hf4_dvd
      have heq := S2 3 (by norm_num) (by norm_num) (not_in_S (by norm_num))
        65537 hp65 5 m5 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    have hev65 : Even (n.factorization 65537) := by
      have hNS := hN S (Finset.Subset.refl S)
        (fun w hw => ⟨((hS w).mp hw).1, (hadm w hw).1, (hadm w hw).2⟩) hprod
      exact hNS.2 65537 hs65 (by norm_num)
    have h65_n : 65537 ∣ n :=
      dvd_trans (dvd_pow_self 65537 (by decide : 2 ≠ 0)) (((hS 65537).mp hs65).2.2)
    have hnsq19 : ¬ 19 ^ 2 ∣ n := fun hsq =>
      not_in_S (by norm_num : 19 < 25000) ((hS 19).mpr ⟨by norm_num, by norm_num, hsq⟩)
    have hnsq5 : ¬ 5 ^ 2 ∣ n := fun hsq =>
      not_in_S (by norm_num : 5 < 25000) ((hS 5).mpr ⟨by norm_num, by norm_num, hsq⟩)
    have h4_65 : 4 ∣ n.factorization 65537 :=
      four_dvd_fac_65537 hUP h19 hnsq19 hnsq5 h65_n hev65
    exact le_trans
      (hA1 n hUP hnsqf S hS hadm hprod h4 h3 h5 h7 h19 hN hm32 h48 hs65 h4_65
        h31 hsmall h223 h607 h3967 hthin hS25000 h8191 h7933 hdonor')
      (le_max_left A1 (max A2 A3))
  · have hf6_dvd : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have heq := eq_64_mul_odd hm128
      have hodd := odd_mult_pow (b := 2) (c := 64) (m := 2 * (padicValNat 2 n / 128) + 1)
        ⟨padicValNat 2 n / 128, rfl⟩
      rwa [← heq] at hodd
    have hf6_fac : (2 : ℕ) ^ 64 + 1 = 274177 * 67280421310721 := by norm_num
    have hd1 : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
      (Dvd.intro 67280421310721 hf6_fac.symm).trans hf6_dvd
    have hd2 : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
      (Dvd.intro_left 274177 hf6_fac.symm).trans hf6_dvd
    have hdvd274 : 274177 ∣ n := by
      by_cases hs : 274177 ∈ S
      · exact dvd_trans (dvd_pow_self 274177 (by decide : 2 ≠ 0)) (((hS 274177).mp hs).2.2)
      · exact ((hmem 274177).mp (S5 274177 (by norm_num) (by norm_num) hs hd1)).2.2.1
    have hor274 : 274177 ∈ S ∨ 137089 ∈ S := by
      by_contra hN274
      rw [not_or] at hN274
      have hp1 := S5 274177 (by norm_num) (by norm_num) hN274.1 hd1
      have hp2 := S1 137089 (by norm_num) (by norm_num) hN274.2 274177 hp1 (by norm_num)
      have heq := S2 5 (by norm_num) (by norm_num) (not_in_S (by norm_num))
        137089 hp2 19 m19 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    have hsC : 67280421310721 ∈ S := by
      by_contra hNC
      have hpC := S5 67280421310721 prime_67280421310721 (by norm_num) hNC hd2
      have heq := S2 3 (by norm_num) (by norm_num) (not_in_S (by norm_num))
        67280421310721 hpC 5 m5 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    have hevC : Even (n.factorization 67280421310721) := by
      have hNS := hN S (Finset.Subset.refl S)
        (fun w hw => ⟨((hS w).mp hw).1, (hadm w hw).1, (hadm w hw).2⟩) hprod
      exact hNS.2 67280421310721 hsC (by norm_num)
    exact le_trans
      (hA2 n hUP hnsqf S hS hadm hprod h4 h3 h5 h7 h19 hN hm128 h64le
        hdvd274 hor274 hsC hevC h31 hsmall h223 h607 h3967 hthin hS25000 h8191 h7933 hdonor')
      ((le_max_left A2 A3).trans (le_max_right A1 (max A2 A3)))
  · exact le_trans
      (hA3 n hUP hnsqf S hS hadm hprod h4 h3 h5 h7 h19 hN h128 h128le
        h31 hsmall h223 h607 h3967 hthin hS25000 h8191 h7933 hdonor')
      ((le_max_right A2 A3).trans (le_max_right A1 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H3_R1
