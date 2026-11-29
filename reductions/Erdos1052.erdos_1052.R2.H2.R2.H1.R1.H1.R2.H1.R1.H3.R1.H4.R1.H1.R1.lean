import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1

/-!
Chain monotonicity, mod-3 stabilization, Fermat-factor order divisibility, and Fermat-tier split
for `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R1.H4.R1.H1`:

1. From eventual membership `∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L`, every `q ∈ L` is prime with
   `3 ≤ q` and `¬ q ∣ c`.
2. Every chain `Q i` (`i ∈ I`) with `Q i (n + 1) + 1 = 2 ^ (e i n) * Q i n` and `0 < e i n` is
   strictly increasing (`StrictMono (Q i)`), and stabilizes modulo 3: for all `n ≥ 2`,
   `Q i n % 3 = 1` and `Odd (e i n)` (since `Q i 1 > 3`, and `2 ^ e * q ≡ 1 (mod 3)` would make
   `3 ∣ Q i (n + 1)` with `Q i (n + 1) > 3`).
3. From `t ∣ 2 ^ (2 ^ u) + 1` with `t` an odd prime, `orderOf (2 : ZMod t) = 2 ^ (u + 1)`, hence
   `2 ^ (u + 1) ∣ t - 1`.
4. Split by `u ≤ 3` vs `4 ≤ u`:
   - `H1` (`u ≤ 3`): forces `t = 2 ^ (2 ^ u) + 1` and `t ∈ ({3, 5, 17, 257} : Finset ℕ)`.
   - `H2` (`4 ≤ u`): forces `32 ∣ t - 1`, `2 ^ (u + 1) ∣ t - 1`, and `353 ≤ t` (since
     `257 < t` from the excluded-prime premise, and `289 = 17 ^ 2`, `321 = 3 * 107` are composite).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H1_R1

open Finset Filter Topology Classical

private lemma fermat_factor_order_dvd {t u : ℕ} (ht : t.Prime) (ht_odd : Odd t)
    (hdvd : t ∣ 2 ^ (2 ^ u) + 1) :
    2 ^ (u + 1) ∣ t - 1 := by
  have : Fact t.Prime := ⟨ht⟩
  have h2_neg : (2 : ZMod t) ^ (2 ^ u) = -1 := by
    have h0 : ((2 ^ (2 ^ u) + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_one : (2 : ZMod t) ^ (2 ^ (u + 1)) = 1 := by
    rw [pow_succ, pow_mul, h2_neg]
    norm_num
  have hord_dvd : orderOf (2 : ZMod t) ∣ 2 ^ (u + 1) := orderOf_dvd_of_pow_eq_one h2_one
  have hne_one : (2 : ZMod t) ^ (2 ^ u) ≠ 1 := by
    rw [h2_neg]
    intro heq
    have h2z : (2 : ZMod t) = 0 := by
      have : (1 : ZMod t) + 1 = 0 := by
        calc (1 : ZMod t) + 1 = (-1 : ZMod t) + 1 := by rw [heq]
          _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    have ht2 : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h2z)
    have hle := Nat.le_of_dvd (by decide) ht2
    obtain ⟨k, hk⟩ := ht_odd
    have := ht.two_le
    omega
  have hnot_dvd : ¬ orderOf (2 : ZMod t) ∣ 2 ^ u := fun hd =>
    hne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_top : k = u + 1 := by
    by_contra hne
    have hk_u : k ≤ u := by omega
    exact hnot_dvd (hk_eq ▸ Nat.pow_dvd_pow 2 hk_u)
  have hord_eq : orderOf (2 : ZMod t) = 2 ^ (u + 1) := hk_eq.trans (by rw [hk_top])
  have h2_ne0 : (2 : ZMod t) ≠ 0 := by
    intro h0
    have ht2 : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) ht2
    obtain ⟨m, hm⟩ := ht_odd
    have := ht.two_le
    omega
  have hfermat : (2 : ZMod t) ^ (t - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  rw [← hord_eq]
  exact orderOf_dvd_of_pow_eq_one hfermat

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
  t ∣ x + 1 ∧ 2 ^ (u + 1) ∣ t - 1 ∧
  (∀ n, t ∣ s n + 1 ∧ ∀ k : ℕ, (t ^ k ∣ Y n + 1 ∧ t ^ k ∣ Z n + 1) ↔ t ^ k ∣ x + 1 ∧ t ^ k ∣ s n + 1) ∧
  (∀ E : Finset ℕ, (E : Set ℕ) ⊆ L → (σ c * (∏ q ∈ E, (1 + q))).factorization t + ((x + 1).factorization t + 2) ≤ c.factorization t)

def H1 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    BaseHyp c u t j s Y Z S L →
    u ≤ 3 → t = 2 ^ (2 ^ u) + 1 → t ∈ ({3, 5, 17, 257} : Finset ℕ) →
    ¬ Tendsto s atTop atTop

def H2 : Prop :=
  ∀ (c u t j : ℕ) (s Y Z : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : Set ℕ),
    BaseHyp c u t j s Y Z S L →
    4 ≤ u → 32 ∣ t - 1 → 353 ≤ t →
    ¬ Tendsto s atTop atTop

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 c u t j s Y Z S L x σ hc hcsq ht hcop hall hev htend hchains htdvd hlist hts hbudg
  have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_odd : Odd t := hc.of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  have hord : 2 ^ (u + 1) ∣ t - 1 := fermat_factor_order_dvd ht_pr ht_odd htdvd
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
    obtain ⟨I, D, Q, e, hI, hL, hD, hdisj, hst⟩ := hchains
    have hcp : ∀ i ∈ I, StrictMono (Q i) ∧ ∀ n, 2 ≤ n → Q i n % 3 = 1 ∧ Odd (e i n) := by
      intro i hi
      apply chain_props
      · intro n
        have hqL : Q i n ∈ L := by rw [hL]; exact Or.inr ⟨i, hi, n, rfl⟩
        exact ⟨(hL_props _ hqL).1, (hL_props _ hqL).2.1⟩
      · exact hst i hi
    exact ⟨I, D, Q, e, hI, hL, hD, hdisj, fun i hi => (hcp i hi).1, fun i hi => (hcp i hi).2, hst⟩
  have hbase : BaseHyp c u t j s Y Z S L :=
    ⟨hc, hcsq, ht, hcop, hall, hev, hL_props, htend, hchains', htdvd, hord, hts, hbudg⟩
  by_cases hu3 : u ≤ 3
  · have htx : t = x + 1 ∧ t ∈ ({3, 5, 17, 257} : Finset ℕ) := by
      have hcases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have hx : x + 1 = 3 := by decide
        rw [hx] at htdvd
        have heq : t = 3 := ((Nat.prime_dvd_prime_iff_eq ht_pr (by decide)).mp htdvd)
        exact ⟨by omega, by simp [heq]⟩
      · have hx : x + 1 = 5 := by decide
        rw [hx] at htdvd
        have heq : t = 5 := ((Nat.prime_dvd_prime_iff_eq ht_pr (by decide)).mp htdvd)
        exact ⟨by omega, by simp [heq]⟩
      · have hx : x + 1 = 17 := by decide
        rw [hx] at htdvd
        have heq : t = 17 := ((Nat.prime_dvd_prime_iff_eq ht_pr (by decide)).mp htdvd)
        exact ⟨by omega, by simp [heq]⟩
      · have hx : x + 1 = 257 := by decide
        rw [hx] at htdvd
        have heq : t = 257 := ((Nat.prime_dvd_prime_iff_eq ht_pr (by norm_num)).mp htdvd)
        exact ⟨by omega, by simp [heq]⟩
    exact h1 c u t j s Y Z S L hbase hu3 htx.1 htx.2
  · have hu4 : 4 ≤ u := by omega
    have h32 : 32 ∣ t - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (show 5 ≤ u + 1 by omega)) hord
    have hx_gt : 257 < x + 1 := by
      have h16 : 16 ≤ 2 ^ u :=
        le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hu4)
      have h216 : 2 ^ 16 ≤ 2 ^ (2 ^ u) := Nat.pow_le_pow_right (by decide) h16
      have : 257 < 2 ^ 16 := by decide
      dsimp [x]; omega
    have ht_ge353 : 353 ≤ t := by
      by_contra hlt
      have ht_pos := ht_pr.two_le
      have hcases : t = 33 ∨ t = 65 ∨ t = 97 ∨ t = 129 ∨ t = 161 ∨ t = 193 ∨
          t = 225 ∨ t = 257 ∨ t = 289 ∨ t = 321 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ht_pr (by norm_num)
      · exact absurd ht_pr (by norm_num)
      · have := hlist (by decide); omega
      · exact absurd ht_pr (by norm_num)
      · exact absurd ht_pr (by norm_num)
      · have := hlist (by decide); omega
      · exact absurd ht_pr (by norm_num)
      · have := hlist (by decide); omega
      · exact absurd ht_pr (by norm_num)
      · exact absurd ht_pr (by norm_num)
    exact h2 c u t j s Y Z S L hbase hu4 h32 ht_ge353

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H4_R1_H1_R1
