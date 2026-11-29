import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2

/-!
Reduce `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R2.H2` by parametrizing
`n = B.factorial ^ (k + 1) * (u + 1) - 1` with `k ≥ max K 2` and `B ≥ k + 1`:
1. Closes the entire first conjunct (`p ≤ k + 1`) unconditionally: proves
   `(n.descFactorial (k + 1)).factorization p = ((k + 1)!).factorization p ≤ k + 1 ≤ n.centralBinom.factorization p`.
2. Closes `k + 1 < p ≤ B` unconditionally via `¬ p ∣ n - i`.
3. For `B < p` with `¬ p ^ 2 ∣ n - i`, collapses `padicValNat p (n - i) ≤ 1` and decouples into
   pure divisibility `p ∣ n.centralBinom` density (`H1`, free of `descFactorial`, `padicValNat`,
   and `factorization`) and an unconditional elementary prime-square exception bound (`H2`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1

open Finset
open scoped Classical

private lemma carry_term_eq_one {n p j : ℕ} (hp : p.Prime)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  set M := p ^ j
  set q := n / M
  set r := n % M
  have hdivmod : M * q + r = n := Nat.div_add_mod n M
  have hr_lt : r < M := Nat.mod_lt n hpj_pos
  have h2n_eq : 2 * n = (2 * r - M) + M * (2 * q + 1) := by
    have hmul : M * (2 * q + 1) = 2 * (M * q) + M := by ring
    omega
  have h2r_lt : 2 * r - M < M := by omega
  have hdiv2 : (2 * n) / M = 2 * q + 1 := by
    rw [h2n_eq, Nat.add_mul_div_left _ _ hpj_pos, Nat.div_eq_of_lt h2r_lt, zero_add]
  omega

private lemma mod_eq_pred_of_dvd_succ {n M : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n)
    (hdvd : M ∣ n + 1) : n % M = M - 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hn_eq : n = (M - 1) + M * (q - 1) := by
    have : M * q = M + M * (q - 1) := by
      calc M * q = M * (1 + (q - 1)) := by congr 1; omega
        _ = M + M * (q - 1) := by ring
    omega
  rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma k_succ_le_centralBinom_fac {n k p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    k + 1 ≤ n.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_mul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at h1
    exact h1
  have hcb_ne : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hval_eq :
      n.centralBinom.factorization p + 2 * n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
    have h := congrArg (fun x => x.factorization p) hcb_mul
    rw [Nat.factorization_mul (mul_ne_zero hcb_ne hfac_ne) hfac_ne,
      Nat.factorization_mul hcb_ne hfac_ne, Finsupp.add_apply, Finsupp.add_apply] at h
    omega
  have hlog_n : Nat.log p n < 2 * n + 1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
    have h3 : p ^ n ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hlog_2n : Nat.log p (2 * n) < 2 * n + 1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have h1 : 2 * n < 2 ^ (2 * n) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * n) ≤ p ^ (2 * n) := Nat.pow_le_pow_left hp.two_le (2 * n)
    have h3 : p ^ (2 * n) ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [Nat.factorization_def n.factorial hp, Nat.factorization_def (2 * n).factorial hp,
    padicValNat_factorial hlog_n, padicValNat_factorial hlog_2n] at hval_eq
  have hsum_eq :
      ∑ j ∈ Ico 1 (2 * n + 1), (2 * n) / p ^ j =
      2 * (∑ j ∈ Ico 1 (2 * n + 1), n / p ^ j) +
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hle : 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      rw [Nat.le_div_iff_mul_le hpos]
      have := Nat.div_mul_le_self n (p ^ j)
      linarith
    omega
  have hcb_sum : n.centralBinom.factorization p =
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by omega
  rw [hcb_sum]
  have hsub : Icc 1 (k + 1) ⊆ Ico 1 (2 * n + 1) := by
    intro j hj
    rcases mem_Icc.mp hj with ⟨hj1, hjk⟩
    exact mem_Ico.mpr ⟨hj1, by omega⟩
  calc k + 1 = (Icc 1 (k + 1)).card := by simp [Nat.card_Icc]
    _ = ∑ _j ∈ Icc 1 (k + 1), 1 := by simp
    _ = ∑ j ∈ Icc 1 (k + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        apply sum_congr rfl
        intro j hj
        rcases mem_Icc.mp hj with ⟨hj1, hjk⟩
        have hpj_dvd : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hjk) hdvd
        have hpj2 : 2 ≤ p ^ j := by
          have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
          have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
          omega
        have hmod := mod_eq_pred_of_dvd_succ hpj2 (by omega) hpj_dvd
        exact (carry_term_eq_one hp (by omega)).symm
    _ ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        sum_le_sum_of_subset hsub

private lemma two_pow_mul_sum_div_le (m b : ℕ) :
    2 ^ b * (∑ j ∈ Ico 1 (b + 1), m / 2 ^ j) ≤ (2 ^ b - 1) * m := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hmem : b + 1 ∉ Ico 1 (b + 1) := by simp
    have hins : Ico 1 (b + 1 + 1) = insert (b + 1) (Ico 1 (b + 1)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hins, sum_insert hmem, mul_add]
    have hdiv : 2 ^ (b + 1) * (m / 2 ^ (b + 1)) ≤ m := Nat.mul_div_le m (2 ^ (b + 1))
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, Nat.mul_comm]
    have h1 : 2 ^ (b + 1) * (∑ j ∈ Ico 1 (b + 1), m / 2 ^ j) ≤ 2 * ((2 ^ b - 1) * m) := by
      rw [hpow, mul_assoc]
      exact Nat.mul_le_mul_left 2 ih
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hsub : 2 * ((2 ^ b - 1) * m) + m = (2 ^ (b + 1) - 1) * m := by
      zify [h2b, show 1 ≤ 2 ^ (b + 1) by omega]
      ring
    omega

private lemma factorial_factorization_le (m p : ℕ) (hp : p.Prime) :
    m.factorial.factorization p ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have hlog : Nat.log p m < m + 1 := by
    by_cases hm : m = 0
    · subst hm; simp
    · apply Nat.log_lt_of_lt_pow hm
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
      have h3 : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
  rw [padicValNat_factorial hlog]
  have hle2 : ∑ j ∈ Ico 1 (m + 1), m / p ^ j ≤ ∑ j ∈ Ico 1 (m + 1), m / 2 ^ j := by
    apply sum_le_sum
    intro j _
    exact Nat.div_le_div_left (Nat.pow_le_pow_left hp.two_le j) (by positivity)
  have hmul := two_pow_mul_sum_div_le m m
  have hlt : 2 ^ m * (∑ j ∈ Ico 1 (m + 1), m / 2 ^ j) ≤ 2 ^ m * m :=
    le_trans hmul (Nat.mul_le_mul_right m (Nat.sub_le _ _))
  have hle3 := Nat.le_of_mul_le_mul_left hlt (by positivity : 0 < 2 ^ m)
  omega

private lemma sub_factorization_eq_succ {n i k p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hik : i ≤ k) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hlt_pow : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hne1 : n - i ≠ 0 := by omega
  have hne2 : i + 1 ≠ 0 := by omega
  have hle_k : (i + 1).factorization p ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ (i + 1).factorization p := by omega
    have hd : p ^ (k + 1) ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hne2).mpr hge
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hle_n : (n - i).factorization p ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ (n - i).factorization p := by omega
    have hd : p ^ (k + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization hne1).mpr hge
    have heq : (n - i) + (i + 1) = n + 1 := by omega
    have hd2 : p ^ (k + 1) ∣ i + 1 := (Nat.dvd_add_right hd).mp (heq ▸ hdvd)
    have := Nat.le_of_dvd (by omega) hd2
    omega
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hne2).mp
    have hd1 : p ^ ((n - i).factorization p) ∣ n - i := Nat.ordProj_dvd (n - i) p
    have hdn1 : p ^ ((n - i).factorization p) ∣ n + 1 :=
      dvd_trans (pow_dvd_pow p (by omega)) hdvd
    have heq : (n - i) + (i + 1) = n + 1 := by omega
    exact (Nat.dvd_add_right hd1).mp (heq ▸ hdn1)
  · apply (hp.pow_dvd_iff_le_factorization hne1).mp
    have hd2 : p ^ ((i + 1).factorization p) ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
    have hdn1 : p ^ ((i + 1).factorization p) ∣ n + 1 :=
      dvd_trans (pow_dvd_pow p (by omega)) hdvd
    have heq : (n - i) + (i + 1) = n + 1 := by omega
    exact (Nat.dvd_add_left hd2).mp (heq ▸ hdn1)

private lemma descFactorial_fac_eq_factorial {n k p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_add_one_eq_factorial,
    Nat.factorization_prod (fun i hi => by have := mem_range.mp hi; omega),
    Nat.factorization_prod (fun i _ => by omega),
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro i hi
  exact sub_factorization_eq_succ hp hkn (by have := mem_range.mp hi; omega) hdvd

private lemma padicValNat_le_one_of_not_sq {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m ≤ 1 := by
  rw [← Nat.factorization_def m hp]
  by_contra hgt
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))

private lemma k_lt_param_n {k B u : ℕ} (hk : 2 ≤ k) (hB : k + 1 ≤ B) :
    k < B.factorial ^ (k + 1) * (u + 1) - 1 := by
  have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow_ge : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : k + 2 ≤ B.factorial ^ 2 := by nlinarith
  have hmul : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma not_dvd_sub_of_dvd_succ {n i p : ℕ} (hi : i < n)
    (hdvd : p ∣ n + 1) (hlt : i + 1 < p) : ¬ p ∣ n - i := by
  intro hsub
  have heq : (n - i) + (i + 1) = n + 1 := by omega
  have hi1 : p ∣ i + 1 := (Nat.dvd_add_right hsub).mp (heq ▸ hdvd)
  exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hi1

def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i → p ∣ n.centralBinom

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hkge, C, hC2, hB⟩ := h1 K
  have hKk : K ≤ k := le_trans (le_max_left K 2) hkge
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hkge
  obtain ⟨B₀, hB₀⟩ := h2 k hk2 C hC2
  obtain ⟨B, hBge, hT⟩ := hB B₀
  have hBk : k + 1 ≤ B := le_trans (le_max_right B₀ (k + 1)) hBge
  obtain ⟨T₀, hT₀⟩ := hB₀ B hBge
  obtain ⟨T, hTge, S, hST, hScard, hcb⟩ := hT T₀
  let Bad := (range T).filter (fun u =>
    let n := B.factorial ^ (k + 1) * (u + 1) - 1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)
  have hBad : C * Bad.card ≤ T := hT₀ T hTge
  have hlt_card : Bad.card < S.card := by nlinarith
  have hne : (S \ Bad).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    have := card_le_card hemp
    omega
  obtain ⟨u, hu⟩ := hne
  rw [mem_sdiff] at hu
  rcases hu with ⟨huS, huBad⟩
  let A := B.factorial ^ (k + 1)
  let n := A * (u + 1) - 1
  have hkn : k < n := k_lt_param_n hk2 hBk
  have hApos : 1 ≤ A * (u + 1) := by
    have : 1 ≤ B.factorial := Nat.factorial_pos B
    have : 1 ≤ A := Nat.one_le_pow (k + 1) B.factorial (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : n + 1 = A * (u + 1) := by omega
  refine ⟨k, hKk, n, hkn, ?_, ?_⟩
  · intro p hp hpk
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpfac (k + 1)) (u + 1)
    rw [descFactorial_fac_eq_factorial hp hkn hppow]
    exact le_trans (factorial_factorization_le (k + 1) p hp)
      (k_succ_le_centralBinom_fac hp hkn hppow)
  · intro p hp hkp i hik
    by_cases hpB : p ≤ B
    · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hpA : p ∣ A := dvd_pow hpfac (by omega)
      have hpn1 : p ∣ n + 1 := by
        rw [hn1]
        exact dvd_mul_of_dvd_left hpA (u + 1)
      rw [padicValNat.eq_zero_of_not_dvd (not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega))]
      exact Nat.zero_le _
    · have hBp : B < p := by omega
      by_cases hpdvd : p ∣ n - i
      · have hnsq : ¬ p ^ 2 ∣ n - i := by
          intro hsq
          apply huBad
          simp only [Bad, mem_filter]
          exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
        have hval1 : padicValNat p (n - i) ≤ 1 := padicValNat_le_one_of_not_sq hp (by omega) hnsq
        have hcb_dvd : p ∣ n.centralBinom := hcb u huS p hp hBp i hik hpdvd
        have hcb1 : 1 ≤ n.centralBinom.factorization p :=
          hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hcb_dvd
        omega
      · rw [padicValNat.eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1
