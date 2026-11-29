import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1

/-!
Eliminate the per-`n` disjunction `(t ∣ Y n + 1 ∧ ¬ t ∣ Z n + 1) ∨ (t ∣ Z n + 1 ∧ ¬ t ∣ Y n + 1)`
and strengthen chain properties in `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R1.H4.R1.H2`:

1. Since `s n % (t - 1) = j` and `t` is an odd prime with `¬ t ∣ x + 1`, Fermat's Little Theorem in
   `ZMod t` gives `x ^ (s n) ≡ x ^ j (mod t)`, hence `(x + 1) * (Y n + 1) ≡ x ^ j + x + 2 (mod t)`
   for every `n`. Therefore `t ∣ Y n + 1 ↔ t ∣ x ^ j + x + 2` independently of `n`!
2. Prove unconditionally that `11 ≤ t`, every `q ∈ L` is prime with `3 ≤ q` and `¬ q ∣ c`, and
   every chain `Q i` (`i ∈ I`) is strictly increasing (`StrictMono (Q i)`) and stabilizes modulo 3
   (`∀ n ≥ 2, Q i n % 3 = 1 ∧ Odd (e i n)`).
3. Split into two uniform global cases:
   - `H1`: `t ∣ x ^ j + x + 2` and `∀ n, t ∣ Y n + 1 ∧ ¬ t ∣ Z n + 1`.
   - `H2`: `¬ t ∣ x ^ j + x + 2` and `∀ n, t ∣ Z n + 1 ∧ ¬ t ∣ Y n + 1`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H2_R1

open Finset Filter Topology Classical

private lemma y_shift_iff_const {t u j s_n Y_n : ℕ} (ht : t.Prime) (ht_odd : Odd t)
    (hnot : ¬ t ∣ 2 ^ (2 ^ u) + 1) (hsmod : s_n % (t - 1) = j)
    (hY : (2 ^ (2 ^ u)) ^ s_n + 1 = (2 ^ (2 ^ u) + 1) * Y_n) :
    t ∣ Y_n + 1 ↔ t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2 := by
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
  have hx1_ne0 : ((x + 1 : ℕ) : ZMod t) ≠ 0 := fun h =>
    hnot ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hmul : ((x + 1 : ℕ) : ZMod t) * ((Y_n + 1 : ℕ) : ZMod t) =
      ((x ^ j + x + 2 : ℕ) : ZMod t) := by
    have hY' : (x : ZMod t) ^ s_n + 1 = ((x + 1 : ℕ) : ZMod t) * (Y_n : ZMod t) := by
      have := congrArg (Nat.cast (R := ZMod t)) hY
      push_cast at this ⊢
      exact this
    rw [hx_pow] at hY'
    push_cast at hY' ⊢
    linear_combination -hY'
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h0
    rw [h0, mul_zero] at hmul
    exact hmul.symm
  · intro h0
    rw [h0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hx1_ne0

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
  Odd c ∧ (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) ∧ t ∈ c.primeFactors ∧ 11 ≤ t ∧
  j.Coprime (t - 1) ∧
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
  ¬ t ∣ x + 1 ∧ t ∉ ([3, 5, 7, 13, 17, 31, 41, 61, 89, 97, 113, 127, 151, 157, 193, 223, 229, 233, 241, 257] : List ℕ) ∧
  (∀ E : Finset ℕ, (E : Set ℕ) ⊆ L → (σ c * (∏ q ∈ E, (1 + q))).factorization t + 1 ≤ c.factorization t)

def H1 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    BaseHyp c u t j s Y Z S L →
    t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2 →
    (∀ n, t ∣ Y n + 1 ∧ ¬ t ∣ Z n + 1) →
    ¬ Tendsto s atTop atTop

def H2 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    BaseHyp c u t j s Y Z S L →
    ¬ t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2 →
    (∀ n, t ∣ Z n + 1 ∧ ¬ t ∣ Y n + 1) →
    ¬ Tendsto s atTop atTop

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 c u t j s Y Z S L x σ hc hcsq ht hcop hall hev htend hchains hnot hlist hdisj hbudg
  have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_odd : Odd t := hc.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have ht11 : 11 ≤ t := by
    by_contra hlt
    obtain ⟨k, hk⟩ := ht_odd
    have h2 := ht_pr.two_le
    have hcases : t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hlist (by decide)
    · exact hlist (by decide)
    · exact hlist (by decide)
    · exact absurd ht_pr (by decide)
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
    ⟨hc, hcsq, ht, ht11, hcop, hall, hev, hL_props, htend, hchains', hnot, hlist, hbudg⟩
  have hiff : ∀ n, t ∣ Y n + 1 ↔ t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2 := fun n =>
    y_shift_iff_const ht_pr ht_odd hnot (hall n).2.2.2.1 (hall n).2.2.2.2.1
  by_cases hconst : t ∣ (2 ^ (2 ^ u)) ^ j + 2 ^ (2 ^ u) + 2
  · refine h1 c u t j s Y Z S L hbase hconst (fun n => ?_)
    have hYn : t ∣ Y n + 1 := (hiff n).mpr hconst
    rcases hdisj n with h | h
    · exact h
    · exact absurd hYn h.2
  · refine h2 c u t j s Y Z S L hbase hconst (fun n => ?_)
    have hYn : ¬ t ∣ Y n + 1 := fun h => hconst ((hiff n).mp h)
    rcases hdisj n with h | h
    · exact absurd h.1 hYn
    · exact h

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H2_R1
