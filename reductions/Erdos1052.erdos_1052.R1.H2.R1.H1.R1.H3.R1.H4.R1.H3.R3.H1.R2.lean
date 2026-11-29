import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R3.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R3.H1
-- Credit: @ALavault

/-!
# Quadratic 3-Free Kernel Exclusion and Dyadic Fermat Seed Split for `R3.H1`

Orthogonally to `R1` (which splits `d` into its dyadic part `2 ^ t` and odd prime powers without
analyzing `S`), we exploit `¬ 3 ∣ n`, `8 ∣ padicValNat 2 n`, and `2 ≤ n.factorization z` for `z ∈ S`:

1. **Quadratic 3-free sparse-kernel refutation (`quadratic_no_three_contradiction`)**:
   Since `¬ 3 ∣ n`, `3` is absent from the simple-prime leaf product (`β 3 = 1`), and every `z ∈ S`
   contributes `(1 + z ^ e) / z ^ e ≤ (z ^ 2 + 1) / z ^ 2`. Hence no unitary perfect `n` with
   `¬ 3 ∣ n` and `10 ≤ padicValNat 2 n` can satisfy `(∀ z ∈ S, S.card + 3 ≤ z)` and
   `∏ z ∈ S, ((z ^ 2 + 1) / (z * (z - 2 - S.card))) ≤ 69 / 50` (with no `128 ≤ z` floor needed).
2. **8-divisible seed lower bound & `F_5` extraction (`seed_mod3_ge_257`, `fermat_five_mem`)**:
   Every prime `q ≡ 2 (mod 3)` dividing `2 ^ a + 1` with `0 < a` and `a % 8 = 0` satisfies `257 ≤ q`;
   the dyadic Fermat factor `2 ^ (2 ^ a.factorization 2) + 1` contributes a prime `r ∈ S` with
   `r % 3 = 2` and `257 ≤ r`; and `a % 64 = 32` forces `641 ∈ S` and `6700417 ∈ n.primeFactors`.
3. **Minimal two-repeat collapse (`H1`, `S.card = 2`)**:
   `S = {w, r}` with `w ∈ {5, 7, 11, 13}`, `257 ≤ r`, `r % 3 = 2`, `r ∣ 2 ^ (2 ^ a.factorization 2) + 1`,
   `r` the unique `2 mod 3` prime factor of `2 ^ a + 1`, and `¬ r ∣ a`.
4. **Three-or-more repeated primes (`3 ≤ S.card`)**:
   Splits exhaustively into `H2` (`∃ z ∈ S, z < S.card + 3`) and `H3` (`∀ z ∈ S, S.card + 3 ≤ z` with
   quadratic kernel product `> 69 / 50`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (nleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B mersenne_bound kernel_balance master_gen two_dvd_of_isUnitaryPerfect
   exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src two_pow_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (factor_le_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3 (fresh_prime)

lemma zmod113_pow7 : (256 : ZMod 113) ^ 7 = 1 ∧ (1 : ZMod 113) ≠ (-1 : ZMod 113) ^ 7 := by
  decide

lemma seed_mod3_ge_257 {a q : ℕ} (ha0 : 0 < a) (ha8 : a % 8 = 0) (hq : q.Prime) (hq3 : q % 3 = 2)
    (hd : q ∣ 2 ^ a + 1) : 257 ≤ q := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 8 * k := ⟨a / 8, by omega⟩
  have hk0 : 0 < k := by omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (8 * k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
    omega
  have hqgt2 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (2 : ZMod q) ^ k
  have hx8 : x ^ 8 + 1 = 0 := by
    have h0 : ((2 ^ (8 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [mul_comm 8 k, pow_mul] at h0
    simpa [x] using h0
  have hx16 : x ^ 16 = 1 := by
    calc x ^ 16 = (x ^ 8 + 1) * (x ^ 8 - 1) + 1 := by ring
      _ = 1 := by rw [hx8]; ring
  have hx8_ne1 : x ^ 8 ≠ 1 := by
    intro h1
    rw [h1] at hx8
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by simpa [one_add_one_eq_two] using hx8
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have := Nat.le_of_dvd (by decide) hq2'
    omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx16
    norm_num at hx16
  have hd16 : orderOf x ∣ 16 := orderOf_dvd_of_pow_eq_one hx16
  have hnd8 : ¬ orderOf x ∣ 8 := fun hd8 => hx8_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd8)
  have ho16 : orderOf x = 16 :=
    (by decide : ∀ d ≤ 16, d ∣ 16 → ¬ d ∣ 8 → d = 16) (orderOf x)
      (Nat.le_of_dvd (by decide) hd16) hd16 hnd8
  have hdqm1 : 16 ∣ q - 1 := by
    rw [← ho16]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  by_contra hlt
  have hq48 : q % 48 = 17 := by omega
  obtain ⟨u, rfl⟩ : ∃ u, q = 48 * u + 17 := ⟨q / 48, by omega⟩
  have hu5 : u < 5 := by omega
  have h256 : 256 ^ k + 1 = 2 ^ (8 * k) + 1 := by rw [pow_mul]; norm_num
  rw [← h256] at hd
  interval_cases u
  · have hm : (256 ^ k + 1) % 17 = 2 := by rw [Nat.add_mod, Nat.pow_mod]; norm_num
    have h0 := Nat.mod_eq_zero_of_dvd hd
    omega
  · norm_num at hq
  · have h0 : ((256 ^ k + 1 : ℕ) : ZMod 113) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    have hk1 : (256 : ZMod 113) ^ k = -1 := eq_neg_of_add_eq_zero_left h0
    have hk7 : ((256 : ZMod 113) ^ k) ^ 7 = (-1 : ZMod 113) ^ 7 := congrArg (· ^ 7) hk1
    rw [← pow_mul, mul_comm k 7, pow_mul, zmod113_pow7.1, one_pow] at hk7
    exact zmod113_pow7.2 hk7
  · norm_num at hq
  · norm_num at hq

lemma quadratic_no_three_contradiction {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (hm10 : 10 ≤ padicValNat 2 n)
    (hScard : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) :
    False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hsS : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := fact_pos hr
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance hn h2n hsS
  have hM_eq_S : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · exact fun h => h.2
    · intro hz
      obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
      exact ⟨⟨hz2, hzp, (dvd_pow_self z (by decide)).trans hzsq, hn0⟩, hz⟩
  rw [hM_eq_S] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have h3P : ∀ p ∈ P, p ≠ 3 := by
    intro p hp rfl
    exact h3 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  have hK0 : 0 < ∏ z ∈ S, z ^ n.factorization z :=
    Finset.prod_pos fun z hz => pow_pos ((hS z).mp hz).1.pos _
  have hK : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ S, z ^ n.factorization z → c ∈ S := by
    intro c hc hd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hc ((hS z).mp hz).1).mp (hc.dvd_of_dvd_pow hcz)]
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβP : ∀ p ∈ P, β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => if_neg (h3P p hp)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => by
    rw [hβP p hp]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  obtain ⟨L, hLP, hleaf, h2le⟩ := master_gen hP hK hK0 E β hB
    (fun p _ c hc _ _ hne => absurd (hβP c hc) hne)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ L.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨((hS z).mp hz).1, hScard z hz⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have h1β : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    dsimp [β]; norm_num
  have hmleaves : ∏ q ∈ L.filter (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP (Finset.mem_filter.mp hq).1),
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) h1β
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hMval : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) = 8388608 / 5803245 := by
    dsimp [β]; norm_num
  rw [hMval] at hmleaves
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hScard z hz
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ L, β q ≤
      (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) * (8388608 / 5803245) := by
    rw [← hsplit]
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun q hq => (hβpos q (hLP (Finset.mem_filter.mp hq).1)).le) hΛ0
  have hKratio : ((∏ z ∈ S, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ S, z ^ n.factorization z : ℕ) : ℚ) ≤
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    obtain ⟨hzp, _, hzsq⟩ := (hS z).mp hz
    have he2 : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn0).mp hzsq
    have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzp.ne_zero
    have hpow0 : (z : ℚ) ^ n.factorization z ≠ 0 := pow_ne_zero _ hz0
    have h1 : (1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z =
        1 + 1 / (z : ℚ) ^ n.factorization z := by field_simp; ring
    have h2 : (((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2) = 1 + 1 / (z : ℚ) ^ 2 := by field_simp
    rw [h1, h2]
    exact factor_le_two hzp.one_lt.le he2
  have hprodS : (∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2)) *
      (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) =
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hScard z hz
    have hz0 : (z : ℚ) ≠ 0 := by linarith
    have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
    field_simp
  have hm10' : 10 ≤ n.factorization 2 := by rwa [fact2_eq]
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm10'
    have := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKq : (0 : ℚ) < (∏ z ∈ S, z ^ n.factorization z : ℕ) := by exact_mod_cast hK0
  have hKr0 : (0 : ℚ) ≤ ((∏ z ∈ S, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ S, z ^ n.factorization z : ℕ) : ℚ) := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hKL : (((∏ z ∈ S, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ S, z ^ n.factorization z : ℕ) : ℚ)) *
      (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50 := by
    calc _ ≤ (∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2)) *
            (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) :=
          mul_le_mul_of_nonneg_right hKratio hΛ0
      _ = ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) := hprodS
      _ ≤ 69 / 50 := hΛ
  have hstep1 : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      (((∏ z ∈ S, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ S, z ^ n.factorization z : ℕ) : ℚ)) * ∏ q ∈ L, β q ≤
      (1025 / 1024) * (((∏ z ∈ S, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ S, z ^ n.factorization z : ℕ) : ℚ)) *
        ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) * (8388608 / 5803245)) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hT hKr0) hprodL
      (Finset.prod_nonneg fun q hq => (hβpos q (hLP hq)).le) (mul_nonneg (by norm_num) hKr0)
  have hstep2 : (1025 / 1024 : ℚ) * ((((∏ z ∈ S, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ S, z ^ n.factorization z : ℕ) : ℚ)) *
        (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))))) * (8388608 / 5803245) ≤
      (1025 / 1024 : ℚ) * (69 / 50) * (8388608 / 5803245) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKL (by norm_num)) (by norm_num)
  have hlt2 : (1025 / 1024 : ℚ) * (69 / 50) * (8388608 / 5803245) < 2 := by norm_num
  linarith

lemma quad_factor_anti_two {x y : ℕ} (hx : 5 ≤ x) (hxy : x ≤ y) :
    (((y : ℚ) ^ 2 + 1) / ((y : ℚ) * ((y : ℚ) - 2 - 2))) ≤
      (((x : ℚ) ^ 2 + 1) / ((x : ℚ) * ((x : ℚ) - 2 - 2))) := by
  have hxq : (5 : ℚ) ≤ x := by exact_mod_cast hx
  have hxyq : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (y : ℚ) - x)
    (by nlinarith : (0 : ℚ) ≤ 4 * (x : ℚ) * y + x + y - 4)]

lemma fermat_five_mem {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (ha64 : padicValNat 2 n % 64 = 32) :
    641 ∈ S ∧ 6700417 ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hdiv32 : 1 + 2 ^ 32 ∣ 1 + 2 ^ padicValNat 2 n :=
    one_add_pow_dvd_of_odd_mul (show padicValNat 2 n % (2 * 32) = 32 from ha64)
  have hd641 : 641 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq]
    exact (by norm_num : 641 ∣ 1 + 2 ^ 32).trans hdiv32
  have hd670 : 6700417 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq]
    exact (by norm_num : 6700417 ∣ 1 + 2 ^ 32).trans hdiv32
  have h641n : 641 ∣ n :=
    dvd_of_dvd_two_mul (cop2 (by norm_num) (by decide)) (dvd_two_mul_of_src hn h2pf hd641)
  have h670n : 6700417 ∣ n :=
    dvd_of_dvd_two_mul (cop2 (by norm_num) (by decide)) (dvd_two_mul_of_src hn h2pf hd670)
  have h641pf : 641 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h641n, hn0⟩
  have h670pf : 6700417 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h670n, hn0⟩
  have hev := hq2 641 h641pf (by decide)
  have hpos := fact_pos h641pf
  refine ⟨(hS 641).mpr ⟨by norm_num, by decide, ?_⟩, h670pf⟩
  exact ((by norm_num : Nat.Prime 641).pow_dvd_iff_le_factorization hn0).mpr (by omega)

lemma exists_dyadic_seed {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (ha125 : 125 ≤ padicValNat 2 n) (ha8 : padicValNat 2 n % 8 = 0) :
    ∃ r ∈ S, r % 3 = 2 ∧ 257 ≤ r ∧ r ∣ 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 := by
  set a := padicValNat 2 n
  have ha0 : a ≠ 0 := by omega
  set t := a.factorization 2
  have ht3 : 3 ≤ t :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp ⟨a / 8, by omega⟩
  have hmul : 2 ^ t * (a / 2 ^ t) = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hModd : Odd (a / 2 ^ t) := by
    have hnd : ¬ 2 ∣ a / 2 ^ t := Nat.not_dvd_ordCompl Nat.prime_two ha0
    exact Nat.not_even_iff_odd.mp (fun hev => hnd (even_iff_two_dvd.mp hev))
  have h2t_even : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
  have hmod3 : (2 ^ (2 ^ t) + 1) % 3 = 2 := by
    rw [h2t_even, Nat.add_mod, two_pow_even]
  obtain ⟨r, hrp, hrd, hr3⟩ := exists_prime_mod3 _ hmod3
  have hrd_a : r ∣ 2 ^ a + 1 := by
    rw [← hmul, pow_mul]
    have hs := hModd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ t)) 1
    rw [one_pow] at hs
    exact hrd.trans hs
  have hr257 : 257 ≤ r := seed_mod3_ge_257 (by omega) ha8 hrp hr3 hrd_a
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp (by omega))
    (dvd_two_mul_of_src hn h2pf (by rw [fact2_eq, add_comm]; exact hrd_a))
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
  have hev := hq2 r hrpf hr3
  have hpos := fact_pos hrpf
  have hrS : r ∈ S := (hS r).mpr ⟨hrp, by omega,
    (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  exact ⟨r, hrS, hr3, hr257, hrd⟩

/-- Minimal two-repeat kernel (`S.card = 2`): `S = {w, r}` with `w ∈ {5, 7, 11, 13}`, `257 ≤ r`,
`r ∣ 2 ^ (2 ^ a.factorization 2) + 1`, unique `2 mod 3` binary seed prime `r`, and `¬ r ∣ a`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∃ w ∈ ({5, 7, 11, 13} : Finset ℕ), ∃ r ∈ S,
      S = {w, r} ∧ r % 3 = 2 ∧ 257 ≤ r ∧
      r ∣ 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∧ ¬ r ∣ padicValNat 2 n ∧
      ∀ q, q.Prime → q % 3 = 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q = r) →
    ∀ d m : ℕ, Odd m → padicValNat 2 n = d * m →
      (¬ ∃ b p : ℕ, b ≠ 0 ∧ Even b ∧ p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧
        p ∣ 2 ^ b + 1 ∧ d = b * p) → d ≤ C

/-- Three-or-more repeated primes (`3 ≤ S.card`) in the dense regime (`∃ z ∈ S, z < S.card + 3`). -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ r ∈ S, r % 3 = 2 ∧ 257 ≤ r ∧ r ∣ 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∈ n.primeFactors) →
    ∀ d m : ℕ, Odd m → padicValNat 2 n = d * m →
      (¬ ∃ b p : ℕ, b ≠ 0 ∧ Even b ∧ p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧
        p ∣ 2 ^ b + 1 ∧ d = b * p) → d ≤ C

/-- Three-or-more repeated primes (`3 ≤ S.card`) with `∀ z ∈ S, S.card + 3 ≤ z` and heavy
quadratic kernel product `> 69 / 50`. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    69 / 50 < ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ r ∈ S, r % 3 = 2 ∧ 257 ≤ r ∧ r ∣ 2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∈ n.primeFactors) →
    ∀ d m : ℕ, Odd m → padicValNat 2 n = d * m →
      (¬ ∃ b p : ℕ, b ≠ 0 ∧ Even b ∧ p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧
        p ∣ 2 ^ b + 1 ∧ d = b * p) → d ≤ C

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3.H1 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩ ⟨C3, h3⟩
  refine ⟨max C1 (max C2 C3), ?_⟩
  intro n hn S hS hcard _ h3n _ ha125 hsimp hq2 _ hpar hsrc ha8 h16 h32 d m hm ha hnopred
  have hseed := exists_dyadic_seed hn hS hq2 ha125 ha8
  have hf5 : padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∈ n.primeFactors :=
    fermat_five_mem hn hS hq2
  by_cases hc2 : S.card = 2
  · obtain ⟨r, hrS, hr3, hr257, hrd⟩ := hseed
    have her : (S.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrS, hc2]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her
    have hmem_er : w ∈ S.erase r := hw_eq ▸ Finset.mem_singleton_self w
    have hwr : w ≠ r := Finset.ne_of_mem_erase hmem_er
    have hwS : w ∈ S := Finset.mem_of_mem_erase hmem_er
    have hS_pair : S = {w, r} := by
      ext x
      rw [← Finset.insert_erase hrS, hw_eq]
      simp [or_comm]
    have hS_ge5 : ∀ z ∈ S, 5 ≤ z := by
      intro z hz
      obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
      have hz3 : z ≠ 3 := by
        rintro rfl
        exact h3n ((by decide : 3 ∣ 3 ^ 2).trans hzsq)
      have := hzp.two_le
      rcases hzp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hz2
      · omega
    have hwlt17 : w < 17 := by
      by_contra hw17
      push Not at hw17
      have hScard : ∀ z ∈ S, S.card + 3 ≤ z := by
        intro z hz
        rw [hc2]
        exact hS_ge5 z hz
      have hfw := quad_factor_anti_two (by decide : 5 ≤ 17) hw17
      have hfr := quad_factor_anti_two (by decide : 5 ≤ 257) hr257
      have hprod_le : ∏ z ∈ S,
          (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50 := by
        rw [hc2, Nat.cast_ofNat, hS_pair, Finset.prod_pair hwr]
        have hpos_r : (0 : ℚ) ≤ (((r : ℚ) ^ 2 + 1) / ((r : ℚ) * ((r : ℚ) - 2 - 2))) := by
          have hrq : (257 : ℚ) ≤ r := by exact_mod_cast hr257
          exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
        calc (((w : ℚ) ^ 2 + 1) / ((w : ℚ) * ((w : ℚ) - 2 - 2))) *
              (((r : ℚ) ^ 2 + 1) / ((r : ℚ) * ((r : ℚ) - 2 - 2)))
            ≤ (((17 : ℕ) : ℚ) ^ 2 + 1) / (((17 : ℕ) : ℚ) * (((17 : ℕ) : ℚ) - 2 - 2)) *
              ((((257 : ℕ) : ℚ) ^ 2 + 1) / (((257 : ℕ) : ℚ) * (((257 : ℕ) : ℚ) - 2 - 2))) :=
              mul_le_mul hfw hfr hpos_r (by norm_num)
          _ ≤ 69 / 50 := by norm_num
      exact quadratic_no_three_contradiction hn hS h3n (by omega) hScard hprod_le
    have hwp : w.Prime := ((hS w).mp hwS).1
    have hw5 : 5 ≤ w := hS_ge5 w hwS
    have hw_set : w ∈ ({5, 7, 11, 13} : Finset ℕ) := by
      interval_cases w <;> first | decide | (norm_num at hwp)
    have huniq_q : ∀ q, q.Prime → q % 3 = 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q = r := by
      intro q hqp hqm3 hqd
      have hq257 : 257 ≤ q := seed_mod3_ge_257 (by omega) ha8 hqp hqm3 hqd
      have hn0 : n ≠ 0 := hn.2.ne'
      have h2pf : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
      have hqn : q ∣ n := dvd_of_dvd_two_mul (cop2 hqp (by omega))
        (dvd_two_mul_of_src hn h2pf (by rw [fact2_eq, add_comm]; exact hqd))
      have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩
      have hev := hq2 q hqpf hqm3
      have hpos := fact_pos hqpf
      have hqS : q ∈ S := (hS q).mpr ⟨hqp, by omega,
        (hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
      rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl
      · omega
      · rfl
    have hr_not_dvd : ¬ r ∣ padicValNat 2 n := by
      intro hra
      set a := padicValNat 2 n
      have ha0 : a ≠ 0 := by omega
      set t := a.factorization 2
      have hmul : 2 ^ t * (a / 2 ^ t) = a := Nat.ordProj_mul_ordCompl_eq_self a 2
      have hModd : Odd (a / 2 ^ t) := by
        have hnd : ¬ 2 ∣ a / 2 ^ t := Nat.not_dvd_ordCompl Nat.prime_two ha0
        exact Nat.not_even_iff_odd.mp (fun hev => hnd (even_iff_two_dvd.mp hev))
      have hrp : r.Prime := ((hS r).mp hrS).1
      have hcop : Nat.Coprime r (2 ^ t) := (cop2 hrp (by omega)).pow_right t
      have hrM : r ∣ a / 2 ^ t := hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hra)
      obtain ⟨u, hu⟩ := hrM
      have hu_odd : Odd u := (Nat.odd_mul.mp (hu ▸ hModd)).2
      have ht3 : 3 ≤ t :=
        (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp ⟨a / 8, by omega⟩
      have h2t_even : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      have hx3 : (2 ^ (2 ^ t)) % 3 = 1 := by rw [h2t_even]; exact two_pow_even _
      have hx2 : 2 ∣ 2 ^ (2 ^ t) := dvd_pow_self 2 (by positivity)
      obtain ⟨q, hqp, hqm3, _, hqnot, hqbig⟩ :=
        fresh_prime hx3 hx2 hrp (by omega) hr3 hrd
      have hqd_a : q ∣ 2 ^ a + 1 := by
        have ha_eq : a = 2 ^ t * r * u := by rw [← hmul, hu]; ring
        rw [ha_eq, pow_mul, pow_mul]
        have hs := hu_odd.nat_add_dvd_pow_add_pow ((2 ^ (2 ^ t)) ^ r) 1
        rw [one_pow] at hs
        exact hqbig.trans hs
      have hqr : q = r := huniq_q q hqp hqm3 hqd_a
      exact hqnot (hqr ▸ hrd)
    exact (h1 n hn S hS hc2 h3n ha8 ha125 hsimp hq2 hpar hsrc
      ⟨w, hw_set, r, hrS, hS_pair, hr3, hr257, hrd, hr_not_dvd, huniq_q⟩
      d m hm ha hnopred).trans (le_max_left _ _)
  · have hc3 : 3 ≤ S.card := by omega
    by_cases hdense : ∃ z ∈ S, z < S.card + 3
    · exact (h2 n hn S hS hc3 hdense h3n ha8 ha125 hsimp hq2 hseed hpar hsrc
        h16 h32 hf5 d m hm ha hnopred).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hScard : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz => not_lt.mp fun hlt => hdense ⟨z, hz, hlt⟩
      have hgt : 69 / 50 < ∏ z ∈ S,
          (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) := by
        by_contra hle
        exact quadratic_no_three_contradiction hn hS h3n (by omega) hScard (not_lt.mp hle)
      exact (h3 n hn S hS hc3 hScard hgt h3n ha8 ha125 hsimp hq2 hseed hpar hsrc
        h16 h32 hf5 d m hm ha hnopred).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H1_R2
