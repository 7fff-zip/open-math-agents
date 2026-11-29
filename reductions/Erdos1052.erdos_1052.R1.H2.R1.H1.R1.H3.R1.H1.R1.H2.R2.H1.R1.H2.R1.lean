import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

/-! # Fermat-prime splitting and Subbarao-Warren floor when `v_3(n) = 2`, `v_5(n) = 1`, `v_2(n)` even

In the `v_3(n) = 2`, `v_5(n) = 1`, `¬ Odd (padicValNat 2 n)` kernel:
* Disjointness of `S` (`2 ≤ S.card`) and the simple primes `≥ 5` (`8 ≤ card`) gives at least `10`
  odd prime factors of `n`, so `card_odd_primeFactors_le` forces `9 ≤ padicValNat 2 n`.
* Since `2 ∈ n.primeFactors` and `¬ 5 ∣ 2 ^ n.factorization 2 + 1`, `padicValNat 2 n % 4 = 2` is
  impossible, forcing `4 ∣ padicValNat 2 n` and hence `12 ≤ padicValNat 2 n`.
* Splitting `4 ∣ padicValNat 2 n` modulo `32` forces the Fermat primes `17`, `257`, `65537`:
  - `padicValNat 2 n % 8 = 4`: `12 ≤ padicValNat 2 n`, `17 ∈ S`, `4 ∣ n.factorization 17`, and `4 ≤ n.factorization 17`
    (via `¬ 9 ∣ 17 ^ e + 1` and `¬ 5 ∣ 17 ^ e + 1`);
  - `padicValNat 2 n % 16 = 8`: `24 ≤ padicValNat 2 n` and `257 ∈ n.primeFactors`;
  - `padicValNat 2 n % 32 = 16`: `16 ≤ padicValNat 2 n` and `65537 ∈ n.primeFactors`;
  - `32 ∣ padicValNat 2 n`: `32 ≤ padicValNat 2 n`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H2
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1 (charge_one)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, p ≠ 5 → ¬ 9 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ 5 → q ≠ 5 → p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 3 ∣ q ^ n.factorization q + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    12 ≤ padicValNat 2 n → padicValNat 2 n % 8 = 4 →
    17 ∈ S → 4 ∣ n.factorization 17 → 4 ≤ n.factorization 17 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, p ≠ 5 → ¬ 9 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ 5 → q ≠ 5 → p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 3 ∣ q ^ n.factorization q + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    24 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 →
    257 ∈ n.primeFactors →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, p ≠ 5 → ¬ 9 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ 5 → q ≠ 5 → p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 3 ∣ q ^ n.factorization q + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    65537 ∈ n.primeFactors →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors, p ≠ 5 → ¬ 9 ∣ p ^ n.factorization p + 1) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ 5 → q ≠ 5 → p ≠ q →
      3 ∣ p ^ n.factorization p + 1 → ¬ 3 ∣ q ^ n.factorization q + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 3 → ¬ 5 ∣ p ^ n.factorization p + 1) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

lemma fermat_dvd_of_mod {b d q a : ℕ} (ha : a % (2 * d) = d) (hd : q ∣ b ^ d + 1) :
    q ∣ b ^ a + 1 := by
  have hdiv := Nat.div_add_mod a (2 * d)
  rw [ha] at hdiv
  have heq : a = d * (2 * (a / (2 * d)) + 1) := by linarith
  rw [heq, pow_mul]
  have hodd : Odd (2 * (a / (2 * d)) + 1) := ⟨a / (2 * d), rfl⟩
  have hdvd := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 hodd
  rw [one_pow] at hdvd
  exact hd.trans hdvd

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n hn S hS hc h3e h5e hno_odd hcnt h9 hpair h5 h7 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  -- Step 1: 9 ≤ padicValNat 2 n via disjointness of S and the 8 simple primes ≥ 5
  let F := (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)
  have hF_card : 8 ≤ F.card := hcnt
  have hS_sub : S ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    obtain ⟨hpp, hp2, hpsq⟩ := (hS p).mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpsq, hn0⟩, hp2⟩
  have hF_sub : F ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    obtain ⟨hp1, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hppf, hp5⟩ := Finset.mem_filter.mp hp1
    exact Finset.mem_filter.mpr ⟨hppf, by omega⟩
  have hdisj : Disjoint S F := by
    refine Finset.disjoint_left.mpr fun p hpS hpF => ?_
    obtain ⟨hpp, _, hpsq⟩ := (hS p).mp hpS
    have hge2 : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn0).mp hpsq
    have heq1 : n.factorization p = 1 := (Finset.mem_filter.mp hpF).2
    omega
  have hcard10 : 10 ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card := by
    have hu : (S ∪ F).card ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card :=
      Finset.card_le_card (Finset.union_subset hS_sub hF_sub)
    rw [Finset.card_union_of_disjoint hdisj] at hu
    omega
  have hv2_ge9 : 9 ≤ padicValNat 2 n := by
    have hsw := card_odd_primeFactors_le hn
    omega
  -- Step 2: 4 ∣ padicValNat 2 n (excluding % 4 = 2 via ¬ 5 ∣ 2 ^ v_2 + 1)
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hno5_2 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := by
    have := h5 2 hm2 (by decide)
    rwa [hf2] at this
  have hv2_even : padicValNat 2 n % 2 = 0 := by
    by_contra hmod
    exact hno_odd (Nat.odd_iff.mpr (by omega))
  have hv2_div4 : 4 ∣ padicValNat 2 n := by
    by_contra hnd4
    have hmod4 : padicValNat 2 n % (2 * 2) = 2 := by omega
    exact hno5_2 (fermat_dvd_of_mod hmod4 (by decide))
  have hv2_ge12 : 12 ≤ padicValNat 2 n := by omega
  -- Step 3: Split 4 ∣ padicValNat 2 n modulo 32
  have hcases : padicValNat 2 n % 8 = 4 ∨ padicValNat 2 n % 16 = 8 ∨
      padicValNat 2 n % 32 = 16 ∨ 32 ∣ padicValNat 2 n := by omega
  rcases hcases with hc8 | hc16 | hc32 | hd32
  · -- Branch 1: v_2 % 8 = 4 -> 17 ∈ S and 4 ∣ n.factorization 17
    have hp17 : (17 : ℕ).Prime := by norm_num
    have hd17 : (17 : ℕ) ^ 1 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [hf2, pow_one]
      exact fermat_dvd_of_mod (d := 4) hc8 (by decide)
    have hf17_pos : 1 ≤ n.factorization 17 :=
      charge_one hn hp17 (by decide) hm2 hd17
    have hm17 : 17 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hno9_17 : ¬ 9 ∣ 17 ^ n.factorization 17 + 1 := h9 17 hm17 (by decide)
    have hf17_even : n.factorization 17 % 2 = 0 := by
      by_contra ho17
      have hmod2 : n.factorization 17 % (2 * 1) = 1 := by omega
      exact hno9_17 (fermat_dvd_of_mod hmod2 (by decide))
    have hf17_div4 : 4 ∣ n.factorization 17 := by
      by_contra hnd4_17
      have hmod4_17 : n.factorization 17 % (2 * 2) = 2 := by omega
      exact h5 17 hm17 (by decide) (fermat_dvd_of_mod hmod4_17 (by decide))
    have hf17_ge4 : 4 ≤ n.factorization 17 := by omega
    have h17S : 17 ∈ S := (hS 17).mpr ⟨hp17, by decide,
      (hp17.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    have := h1 n hn S hS hc h3e h5e hcnt h9 hpair h5 h7 hv2_ge12 hc8 h17S hf17_div4 hf17_ge4
    omega
  · -- Branch 2: v_2 % 16 = 8 -> 24 ≤ v_2 and 257 ∈ n.primeFactors
    have hp257 : (257 : ℕ).Prime := by norm_num
    have hd257 : (257 : ℕ) ^ 1 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [hf2, pow_one]
      exact fermat_dvd_of_mod (d := 8) hc16 (by decide)
    have hf257_pos : 1 ≤ n.factorization 257 :=
      charge_one hn hp257 (by decide) hm2 hd257
    have hm257 : 257 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have := h2 n hn S hS hc h3e h5e hcnt h9 hpair h5 h7 (by omega) hc16 hm257
    omega
  · -- Branch 3: v_2 % 32 = 16 -> 16 ≤ v_2 and 65537 ∈ n.primeFactors
    have hp65537 : (65537 : ℕ).Prime := by norm_num
    have hd65537 : (65537 : ℕ) ^ 1 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [hf2, pow_one]
      exact fermat_dvd_of_mod (d := 16) hc32 (by decide)
    have hf65537_pos : 1 ≤ n.factorization 65537 :=
      charge_one hn hp65537 (by decide) hm2 hd65537
    have hm65537 : 65537 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have := h3 n hn S hS hc h3e h5e hcnt h9 hpair h5 h7 (by omega) hc32 hm65537
    omega
  · -- Branch 4: 32 ∣ v_2 -> 32 ≤ v_2
    have := h4 n hn S hS hc h3e h5e hcnt h9 hpair h5 h7 (by omega) hd32
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H2_R1
