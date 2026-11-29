import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1

/-!
Prove unconditional modular, order, and chain properties and split `t ≤ 257` vs `263 ≤ t` in
`Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R1.H4.R1.H3`:

1. From `t ∣ Y 0 + 1` and `s 0 % (t - 1) = j` with `¬ t ∣ x + 1`, Fermat's Little Theorem in
   `ZMod t` proves `t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2`.
2. From `d := orderOf (x : ZMod t)` dividing `s 0 * s 0 - 1` but neither `s 0 - 1` nor `s 0 + 1`,
   prove unconditionally `4 ≤ d` and `d ∣ t - 1`.
3. Prove every `q ∈ L` is prime (`3 ≤ q`, `¬ q ∣ c`), and every chain `Q i` (`i ∈ I`) is strictly
   increasing (`StrictMono (Q i)`) and stabilizes modulo 3 (`∀ n ≥ 2, Q i n % 3 = 1 ∧ Odd (e i n)`).
4. Split by `t ≤ 257` (`H1`: explicit `t = 79` or `t = 131` with exact modular constraints) vs
   `257 < t` (`H2`: forces `263 ≤ t` since `258..262` are composite).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H3_R1

open Finset Filter Topology Classical

private lemma y_shift_dvd_const {t u j s_n Y_n : ℕ} (ht : t.Prime) (ht_odd : Odd t)
    (hnot : ¬ t ∣ 2 ^ (2 ^ u) + 1) (hsmod : s_n % (t - 1) = j)
    (hY : (2 ^ (2 ^ u)) ^ s_n + 1 = (2 ^ (2 ^ u) + 1) * Y_n) (hYn : t ∣ Y_n + 1) :
    t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2 := by
  have : Fact t.Prime := ⟨ht⟩
  set x := 2 ^ (2 ^ u)
  have h2_ne0 : (2 : ZMod t) ≠ 0 := by
    intro h0
    have ht2 : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) ht2
    obtain ⟨k, hk⟩ := ht_odd
    have := ht.two_le
    omega
  have hx_ne0 : (x : ZMod t) ≠ 0 := by
    dsimp [x]; push_cast; exact pow_ne_zero _ h2_ne0
  have hx_pow : (x : ZMod t) ^ s_n = (x : ZMod t) ^ j := by
    have hdiv : s_n = (t - 1) * (s_n / (t - 1)) + j := by
      rw [← hsmod]; exact (Nat.div_add_mod s_n (t - 1)).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx_ne0, one_pow, one_mul]
  have hmul : ((x + 1 : ℕ) : ZMod t) * ((Y_n + 1 : ℕ) : ZMod t) =
      ((x ^ j + x + 2 : ℕ) : ZMod t) := by
    have hY' : (x : ZMod t) ^ s_n + 1 = ((x + 1 : ℕ) : ZMod t) * (Y_n : ZMod t) := by
      have := congrArg (Nat.cast (R := ZMod t)) hY
      push_cast at this ⊢
      exact this
    rw [hx_pow] at hY'
    push_cast at hY' ⊢
    linear_combination -hY'
  have h0 : ((Y_n + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hYn
  rw [h0, mul_zero] at hmul
  exact (ZMod.natCast_eq_zero_iff _ _).mp hmul.symm

private lemma order_ge_four_and_dvd {t u s0 : ℕ} (ht : t.Prime) (ht_odd : Odd t)
    (hs0 : 1 ≤ s0)
    (hdvd2 : orderOf ((2 ^ (2 ^ u) : ℕ) : ZMod t) ∣ s0 * s0 - 1)
    (hnd1 : ¬ orderOf ((2 ^ (2 ^ u) : ℕ) : ZMod t) ∣ s0 - 1)
    (hnd2 : ¬ orderOf ((2 ^ (2 ^ u) : ℕ) : ZMod t) ∣ s0 + 1) :
    4 ≤ orderOf ((2 ^ (2 ^ u) : ℕ) : ZMod t) ∧
      orderOf ((2 ^ (2 ^ u) : ℕ) : ZMod t) ∣ t - 1 := by
  have : Fact t.Prime := ⟨ht⟩
  set x := 2 ^ (2 ^ u)
  set d := orderOf ((x : ℕ) : ZMod t)
  have h2_ne0 : (2 : ZMod t) ≠ 0 := by
    intro h0
    have ht2 : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) ht2
    obtain ⟨k, hk⟩ := ht_odd
    have := ht.two_le
    omega
  have hx_ne0 : ((x : ℕ) : ZMod t) ≠ 0 := by
    dsimp [x]; push_cast; exact pow_ne_zero _ h2_ne0
  have hd_dvd : d ∣ t - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx_ne0)
  have hd_pos : 0 < d := by
    have : 0 < t - 1 := by have := ht.two_le; omega
    exact Nat.pos_of_dvd_of_pos hd_dvd this
  have hd4 : 4 ≤ d := by
    by_contra hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with hd1 | hd2 | hd3
    · rw [hd1] at hnd1; exact hnd1 (one_dvd _)
    · rw [hd2] at hdvd2 hnd1 hnd2
      have hfac : s0 * s0 - 1 = (s0 - 1) * (s0 + 1) := by
        zify [hs0, show 1 ≤ s0 * s0 by nlinarith]; ring
      rw [hfac] at hdvd2
      rcases Nat.prime_two.dvd_mul.mp hdvd2 with h | h
      · exact hnd1 h
      · exact hnd2 h
    · rw [hd3] at hdvd2 hnd1 hnd2
      have hfac : s0 * s0 - 1 = (s0 - 1) * (s0 + 1) := by
        zify [hs0, show 1 ≤ s0 * s0 by nlinarith]; ring
      rw [hfac] at hdvd2
      rcases Nat.prime_three.dvd_mul.mp hdvd2 with h | h
      · exact hnd1 h
      · exact hnd2 h
  exact ⟨hd4, hd_dvd⟩

private lemma chain_props {Q e : ℕ → ℕ}
    (hprime : ∀ n, (Q n).Prime ∧ 3 ≤ Q n)
    (hstep : ∀ n, 0 < e n ∧ Q (n + 1) + 1 = 2 ^ (e n) * Q n) :
    StrictMono Q ∧ ∀ n, 2 ≤ n → Q n % 3 = 1 ∧ Odd (e n) := by
  have hlt_step : ∀ n, Q n < Q (n + 1) := by
    intro n
    have h3 := (hprime n).2
    have he1 := (hstep n).1
    have h2e : 2 ≤ 2 ^ (e n) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he1)
    have heq := (hstep n).2
    nlinarith
  have hmono : StrictMono Q := strictMono_nat_of_lt_succ hlt_step
  have hgt3 : ∀ n, 1 ≤ n → 3 < Q n := by
    intro n hn
    have h0 := (hprime 0).2
    have hlt : Q 0 < Q n := hmono (by omega)
    omega
  have hstep_mod : ∀ n, 1 ≤ n → Q (n + 1) % 3 = 1 := by
    intro n hn
    have hq_gt3 : 3 < Q n := hgt3 n hn
    have hq_pr : (Q n).Prime := (hprime n).1
    have hq1_pr : (Q (n + 1)).Prime := (hprime (n + 1)).1
    have hq1_gt3 : 3 < Q (n + 1) := hgt3 (n + 1) (by omega)
    have heq := (hstep n).2
    have hq_ne0 : Q n % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ Q n := Nat.dvd_of_mod_eq_zero h0
      have := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp h3dvd).symm
      omega
    have hq1_ne0 : Q (n + 1) % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ Q (n + 1) := Nat.dvd_of_mod_eq_zero h0
      have := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq1_pr).mp h3dvd).symm
      omega
    by_cases hodd : Odd (e n)
    · obtain ⟨k, hk⟩ := hodd
      have h2e : 2 ^ (e n) % 3 = 2 := by
        rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have hm : (2 ^ (e n) * Q n) % 3 = (2 * (Q n % 3)) % 3 := by
        rw [Nat.mul_mod, h2e]
      omega
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      have h2e : 2 ^ (e n) % 3 = 1 := by
        rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
        norm_num
      have hm : (2 ^ (e n) * Q n) % 3 = (1 * (Q n % 3)) % 3 := by
        rw [Nat.mul_mod, h2e]
      omega
  refine ⟨hmono, fun n hn => ?_⟩
  have hqn1 : Q n % 3 = 1 := by
    have h := hstep_mod (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at h
  have hodd_en : Odd (e n) := by
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
    have h2e : 2 ^ (e n) % 3 = 1 := by
      rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
      norm_num
    have heq := (hstep n).2
    have hmod : (2 ^ (e n) * Q n) % 3 = 1 := by rw [Nat.mul_mod, h2e, hqn1]
    have h3dvd : 3 ∣ Q (n + 1) := by omega
    have := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hprime (n + 1)).1).mp h3dvd).symm
    have := hgt3 (n + 1) (by omega)
    omega
  exact ⟨hqn1, hodd_en⟩

private def BaseHyp (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ) : Prop :=
  let x := 2 ^ (2 ^ u)
  let σ (v : ℕ) := ∏ q ∈ v.primeFactors, (1 + q ^ v.factorization q)
  Odd c ∧ (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) ∧ t ∈ c.primeFactors ∧ j.Coprime (t - 1) ∧
  (∀ n, let a := 2 ^ u * s n * s n
        let v := 2 ^ a * c
        (s n).Prime ∧ Odd (s n) ∧ max (x + 1) t < s n ∧ s n % (t - 1) = j ∧
        x ^ (s n) + 1 = (x + 1) * Y n ∧ (x ^ (s n)) ^ (s n) + 1 = (x ^ (s n) + 1) * Z n ∧
        Y n ∈ S n ∧ Z n ∈ S n ∧ Y n ≠ Z n ∧ 4 ≤ (S n).card ∧ S n ⊆ Icc 3 (σ v) ∧
        (∀ q ∈ S n, q.Prime ∧ ¬ q ∣ v) ∧ σ v * (∏ q ∈ S n, (1 + q)) = 2 * v * (∏ q ∈ S n, q)) ∧
  (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) ∧
  (∀ q ∈ L, q.Prime ∧ 3 ≤ q ∧ ¬ q ∣ c) ∧
  Tendsto (fun K : ℕ => ∏ q ∈ (range (2 ^ K)).filter (· ∈ L), ((q : ℝ) + 1) / q) atTop (𝓝 (2 * (c : ℝ) / σ c)) ∧
  (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧ L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
    (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
    (∀ i ∈ I, StrictMono (Q i)) ∧ (∀ i ∈ I, ∀ n, 2 ≤ n → Q i n % 3 = 1 ∧ Odd (e i n)) ∧
    ∀ i ∈ I, ∀ n, 0 < e i n ∧ Q i (n + 1) + 1 = 2 ^ (e i n) * Q i n) ∧
  ¬ t ∣ x + 1 ∧ t ∣ x ^ j + x + 2 ∧
  4 ≤ orderOf (x : ZMod t) ∧ orderOf (x : ZMod t) ∣ t - 1 ∧
  (∀ n, let d := orderOf (x : ZMod t)
        t ∣ Y n + 1 ∧ t ∣ Z n + 1 ∧ d ∣ s n * s n - 1 ∧ ¬ d ∣ s n - 1 ∧ ¬ d ∣ s n + 1) ∧
  (∀ E : Finset ℕ, (E : Set ℕ) ⊆ L → (σ c * (∏ q ∈ E, (1 + q))).factorization t + 2 ≤ c.factorization t)

def H1 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    let x := 2 ^ (2 ^ u)
    BaseHyp c u t j s Y Z S L →
    ((t = 79 ∧ (x % 79 = 4 ∨ x % 79 = 73) ∧ j % 39 = 25 ∧ u % 6 = 1) ∨
     (t = 131 ∧ x % 131 = 91 ∧ j % 65 = 14 ∧ u % 12 = 10)) →
    ¬ Tendsto s atTop atTop

def H2 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    BaseHyp c u t j s Y Z S L →
    263 ≤ t →
    ¬ Tendsto s atTop atTop

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 c u t j s Y Z S L x σ hc hcsq ht hcop hall hev htend hchains hnot hsmall hord_all hbudg
  have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_odd : Odd t := hc.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hconst : t ∣ x ^ j + x + 2 :=
    y_shift_dvd_const ht_pr ht_odd hnot (hall 0).2.2.2.1 (hall 0).2.2.2.2.1 (hord_all 0).1
  have hord4 : 4 ≤ orderOf (x : ZMod t) ∧ orderOf (x : ZMod t) ∣ t - 1 :=
    order_ge_four_and_dvd ht_pr ht_odd (hall 0).1.pos (hord_all 0).2.2.1
      (hord_all 0).2.2.2.1 (hord_all 0).2.2.2.2
  have hL_props : ∀ q ∈ L, q.Prime ∧ 3 ≤ q ∧ ¬ q ∣ c := by
    intro q hqL
    obtain ⟨n, hn⟩ := (hev q).exists
    have hqSn : q ∈ S n := hn.mpr hqL
    have halln := hall n
    have hq_pr : q.Prime := (halln.2.2.2.2.2.2.2.2.2.2.2.1 q hqSn).1
    have hq_notv : ¬ q ∣ 2 ^ (2 ^ u * s n * s n) * c :=
      (halln.2.2.2.2.2.2.2.2.2.2.2.1 q hqSn).2
    have hq_3 : 3 ≤ q := (mem_Icc.mp (halln.2.2.2.2.2.2.2.2.2.2.1 hqSn)).1
    exact ⟨hq_pr, hq_3, fun hd => hq_notv (dvd_mul_of_dvd_right hd _)⟩
  have hchains' :
      ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧ L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, StrictMono (Q i)) ∧ (∀ i ∈ I, ∀ n, 2 ≤ n → Q i n % 3 = 1 ∧ Odd (e i n)) ∧
        ∀ i ∈ I, ∀ n, 0 < e i n ∧ Q i (n + 1) + 1 = 2 ^ (e i n) * Q i n := by
    obtain ⟨I, D, Q, e, hI, hL, hD, hdisjC, hst⟩ := hchains
    have hcp : ∀ i ∈ I, StrictMono (Q i) ∧ ∀ n, 2 ≤ n → Q i n % 3 = 1 ∧ Odd (e i n) := by
      intro i hi
      apply chain_props
      · intro n
        have hqL : Q i n ∈ L := by rw [hL]; exact Or.inr ⟨i, hi, n, rfl⟩
        exact ⟨(hL_props _ hqL).1, (hL_props _ hqL).2.1⟩
      · exact hst i hi
    exact ⟨I, D, Q, e, hI, hL, hD, hdisjC, fun i hi => (hcp i hi).1, fun i hi => (hcp i hi).2, hst⟩
  have hbase : BaseHyp c u t j s Y Z S L :=
    ⟨hc, hcsq, ht, hcop, hall, hev, hL_props, htend, hchains', hnot, hconst,
      hord4.1, hord4.2, hord_all, hbudg⟩
  by_cases ht257 : t ≤ 257
  · exact h1 c u t j s Y Z S L hbase (hsmall ht257)
  · have ht263 : 263 ≤ t := by
      by_contra hlt
      have hcases : t = 258 ∨ t = 259 ∨ t = 260 ∨ t = 261 ∨ t = 262 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd ht_pr (by norm_num)
    exact h2 c u t j s Y Z S L hbase ht263

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H3_R1
