import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R2
-- Credit: @drdedge

/-!
# Full Prime-Regime Decomposition and Square-Free Kummer Reduction (`R3.H2.R3.H2.R1.H2.R1.H2.R2`)

Previously we needed cofinally many `k` admitting `n > k` such that at every prime `p`,
`∑_{i ≤ k} padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p`.

This file proves unconditionally inside `main` (via `small_sum_le`, `pow_dvd_succ_carries`,
`carries_le_centralBinom`, `large_prime_sum_le`, and `carry_of_digit`) that on a factorial-power
progression `n = B! ^ (k + 1) * (t + 1) - 1` with `B ≥ 2 * k + 2`:
1. Every small prime `p ≤ k + 1` satisfies `p ^ (k + 1) ∣ n + 1`, so Legendre's valuation sum
   gives `∑_{i ≤ k} padicValNat p (n - i) ≤ k + 1` while the `k + 1` trailing base-`p` digits
   `p - 1` of `n` generate at least `k + 1` carries in `n + n`, discharging `p ≤ k + 1`
   unconditionally;
2. Every medium prime `k + 1 < p ≤ B` satisfies `¬ p ∣ n - i` for all `i ≤ k` (since `p ∣ n + 1`
   and `i + 1 ≤ k + 1 < p`), vanishing the entire window sum unconditionally;
3. Every large prime `p > B` divides at most one window term `n - i` (`large_prime_sum_le`);
   removing prime squares `p ^ 2 ∣ n - i` via the unconditional progression square-sieve bound
   `H1` collapses `padicValNat p (n - i)` to `1`, where a single upper-half base-`p` digit
   `p ≤ 2 * ((n / p ^ r) % p)` supplies `1 ≤ (Nat.centralBinom n).factorization p`.

It now suffices to prove `H2` (together with the unconditional progression square-sieve bound `H1`):
for cofinally many `k`, single upper-half base-`p` digit windows on `n = B! ^ (k + 1) * (t + 1) - 1`
outnumber `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2

open Finset
open scoped Classical

lemma lt_two_pow_self_aux (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := lt_two_pow_self_aux (k + 1)
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) := by
    rw [hsum]
    exact (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

lemma small_sum_le {p k n : ℕ} (hp : p.Prime) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e]
  have hsum_eq :
      (∑ i ∈ range (k + 1), (n - i).factorization p) =
        ∑ i ∈ range (k + 1), (i + 1).factorization p := by
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by
      rw [mem_range] at hi
      omega
    exact valuation_sub_eq_of_pow_dvd hp hik hkn hdvd
  rw [hsum_eq, ← factorial_factorization_eq_sum (k + 1) p]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self (k + 1) (p - 1))

lemma large_prime_sum_le {p k n B : ℕ} (hp : p.Prime)
    (hpk : k + 1 < p) (hkn : k < n)
    (hB : ∀ i ≤ k, padicValNat p (n - i) ≤ B) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ B := by
  have e : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m => (Nat.factorization_def m hp).symm
  simp only [e] at hB ⊢
  by_cases hex : ∃ i ∈ range (k + 1), (n - i).factorization p ≠ 0
  · rcases hex with ⟨i0, hi0_mem, hi0_ne⟩
    have hi0_lt : i0 < k + 1 := mem_range.mp hi0_mem
    have hsingle : (∑ i ∈ range (k + 1), (n - i).factorization p) =
        (n - i0).factorization p := by
      refine sum_eq_single i0 ?_ ?_
      · intro j hj_mem hj_ne
        have hj_lt : j < k + 1 := mem_range.mp hj_mem
        by_contra hj_nz
        have hd_i0 : p ^ 1 ∣ n - i0 :=
          (hp.pow_dvd_iff_le_factorization (show n - i0 ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_i0
        have hd_j : p ^ 1 ∣ n - j :=
          (hp.pow_dvd_iff_le_factorization (show n - j ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_j
        by_cases hlt : i0 < j
        · have hdiff : (n - j) + (j - i0) = n - i0 := by omega
          rw [← hdiff] at hd_i0
          have hd_sub : p ∣ j - i0 := (Nat.dvd_add_iff_right hd_j).mpr hd_i0
          have hple : p ≤ j - i0 := Nat.le_of_dvd (by omega) hd_sub
          omega
        · have hdiff : (n - i0) + (i0 - j) = n - j := by omega
          rw [← hdiff] at hd_j
          have hd_sub : p ∣ i0 - j := (Nat.dvd_add_iff_right hd_i0).mpr hd_j
          have hple : p ≤ i0 - j := Nat.le_of_dvd (by omega) hd_sub
          omega
      · intro hnot
        exact absurd hi0_mem hnot
    rw [hsingle]
    exact hB i0 (by omega)
  · have hzero : ∀ i ∈ range (k + 1), (n - i).factorization p = 0 := by
      intro i hi
      by_contra hnz
      exact hex ⟨i, hi, hnz⟩
    rw [sum_eq_zero hzero]
    exact Nat.zero_le B

lemma pow_dvd_succ_carries {p n L : ℕ} (hp : p.Prime) (_hn : 0 < n) (hdvd : p ^ L ∣ n + 1) :
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Icc 1 L ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
    obtain ⟨m, hm⟩ := dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm
      · exact hpos
    have hpj_ge2 : 2 ≤ p ^ j :=
      hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
    have hdecomp : n = (p ^ j - 1) + p ^ j * (m - 1) := by
      have hmul : p ^ j * m = p ^ j * (m - 1) + p ^ j := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by
      rw [hmod]
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, ?_⟩, hcarry⟩
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
  calc
    L = (Icc 1 L).card := by simp
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      card_le_card hsub

lemma carries_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      (Nat.centralBinom n).factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  apply card_le_card
  intro j hj
  obtain ⟨hI, hc⟩ := mem_filter.mp hj
  obtain ⟨hj1, hjlog⟩ := mem_Icc.mp hI
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, Nat.lt_succ_of_le hjlog⟩, by omega⟩

lemma carry_of_digit {q p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((q / p ^ r) % p)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card := by
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  apply card_pos.mpr
  refine ⟨r + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hcarry⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt
    (hcarry.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H1 : Prop :=
  ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Cofinal single-digit window surplus on factorial-power progressions above the square-sieve loss. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hkK, B, T, hB, hmany⟩ := h2 K
  obtain ⟨t, hgood, hclean⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (h1 k B T hB) hmany)
  obtain ⟨ht, hwindow⟩ := mem_filter.mp hgood
  let M := B.factorial ^ (k + 1)
  let n := M * (t + 1) - 1
  have hbase : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k < n := by dsimp [n]; omega
  have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
  have halign (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) : p ^ (k + 1) ∣ n + 1 := by
    rw [hn1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) _) _
  have hnotdvd_leB (p i : ℕ) (hp : p.Prime) (hkp : k + 1 < p) (hpB : p ≤ B) (hi : i ≤ k) :
      ¬ p ∣ n - i := by
    intro hd
    have hp1 : p ∣ n + 1 := (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (halign p hp hpB)
    have hoff : p ∣ i + 1 := by
      have hsub := Nat.dvd_sub hp1 hd
      rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
    have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
    omega
  refine ⟨k, hkK, n, hkn, fun p hp => ?_⟩
  by_cases hpk : p ≤ k + 1
  · have hdvd := halign p hp (by omega)
    exact (small_sum_le hp hkn hdvd).trans
      ((pow_dvd_succ_carries hp (by omega) hdvd).trans (carries_le_centralBinom hp))
  · by_cases hpB : p ≤ B
    · have hzero : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
        intro i hi
        exact padicValNat.eq_zero_of_not_dvd
          (hnotdvd_leB p i hp (by omega) hpB (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      rw [sum_eq_zero hzero]
      exact Nat.zero_le _
    · by_cases hex : ∃ i ≤ k, p ∣ n - i
      · obtain ⟨i0, hi0, hd0⟩ := hex
        obtain ⟨r, hr⟩ := hwindow p hp (by omega) i0 hi0 hd0
        have hsum_le1 : ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1 := by
          refine large_prime_sum_le hp (by omega) hkn (fun i hi => ?_)
          by_cases hdi : p ∣ n - i
          · have hne : n - i ≠ 0 := by omega
            have hsq : ¬ p ^ 2 ∣ n - i := fun hs =>
              hclean (mem_filter.mpr ⟨ht, p, hp, by omega, i, hi, hs⟩)
            rw [← Nat.factorization_def _ hp]
            exact Nat.lt_succ_iff.mp
              (lt_of_not_ge fun hge => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr hge))
          · rw [padicValNat.eq_zero_of_not_dvd hdi]
            exact Nat.zero_le 1
        exact hsum_le1.trans ((carry_of_digit hp hr).trans (carries_le_centralBinom hp))
      · simp only [not_exists, not_and] at hex
        have hzero : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
          intro i hi
          exact padicValNat.eq_zero_of_not_dvd (hex i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        rw [sum_eq_zero hzero]
        exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2
