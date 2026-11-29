import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1

/-!
Reduce `Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R1.H2` by parametrizing
`n = B.factorial ^ (k + 1) * (u + 1) - 1` with `B ≥ 2 * k` (for `5 ≤ k`):
1. Closes the entire first conjunct (`p ≤ k`) unconditionally: proves
   `∑ i ∈ range (k + 1), padicValNat p (n - i) = ((k + 1)!).factorization p ≤ k + 1 ≤ card`.
2. Closes the entire second conjunct (`k < p ≤ 2 * k`) unconditionally (`p = k + 1` via
   `padicValNat p (n - i) ≤ k + 1 ≤ card`; `k + 1 < p ≤ 2 * k` via `¬ p ∣ n - i`) and closes
   `2 * k < p ≤ B` via `¬ p ∣ n - i`.
3. For `B < p` with `p ∣ n - i` and `¬ p ^ 2 ∣ n - i`, proves `padicValNat p (n - i) = 1` and
   eliminates `Nat.log`, `padicValNat`, and `card` via a single cofactor-carry witness
   `1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)`, decoupling into `H1` and `H2`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1

open Finset
open scoped Classical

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

private lemma sum_padicValNat_eq_factorial {n k p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = ((k + 1).factorial).factorization p := by
  have hprod_fac : (k + 1).factorial = ∏ i ∈ range (k + 1), (i + 1) := by
    rw [Finset.prod_range_add_one_eq_factorial]
  rw [hprod_fac, Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro i hi
  rw [← Nat.factorization_def (n - i) hp]
  exact sub_factorization_eq_succ hp hkn (by have := mem_range.mp hi; omega) hdvd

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

private lemma k_succ_le_carry_card {n k p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    k + 1 ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Icc 1 (k + 1) ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rcases mem_Icc.mp hj with ⟨hj1, hjk⟩
    have hpj_dvd : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hjk) hdvd
    have hpj_le : p ^ j ≤ 2 * n := by
      have := Nat.le_of_dvd (by omega) hpj_dvd
      omega
    have hj_log : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpj_le
    have hpj2 : 2 ≤ p ^ j := by
      have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
      have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
      omega
    have hmod : n % p ^ j = p ^ j - 1 := mod_eq_pred_of_dvd_succ hpj2 hn hpj_dvd
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hj1, hj_log⟩, by omega⟩
  have hcard := card_le_card hsub
  simpa [Nat.card_Icc] using hcard

private lemma one_le_cofactor_carry_card {q p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (q % p ^ j)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * q))).filter (fun j' => p ^ j' ≤ 2 * (q % p ^ j'))).card := by
  have hmod_le : q % p ^ j ≤ q := Nat.mod_le q (p ^ j)
  have hpj_le : p ^ j ≤ 2 * q := by omega
  have hj_le : j ≤ Nat.log p (2 * q) := Nat.le_log_of_pow_le hp.one_lt hpj_le
  have hmem : j ∈ (Icc 1 (Nat.log p (2 * q))).filter (fun j' => p ^ j' ≤ 2 * (q % p ^ j')) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hj_le⟩, hcarry⟩
  exact card_pos.mpr ⟨j, hmem⟩

private lemma padicValNat_eq_one_of_dvd_not_sq {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hdvd : p ∣ m) (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m = 1 := by
  rw [← Nat.factorization_def m hp]
  have hpos : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hdvd
  have hle : m.factorization p ≤ 1 := by
    by_contra hgt
    exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))
  omega

private lemma k_lt_param_n {k B u : ℕ} (hk : 5 ≤ k) (hB : 2 * k ≤ B) :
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
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hC2, hB⟩ := h1 k hk
  obtain ⟨B₀, hB₀⟩ := h2 k hk C hC2
  obtain ⟨B, hBge, hT⟩ := hB B₀
  have hB2k : 2 * k ≤ B := le_trans (le_max_right B₀ (2 * k)) hBge
  obtain ⟨T₀, hT₀⟩ := hB₀ B hBge
  obtain ⟨T, hTge, S, hST, hScard, hcarry⟩ := hT T₀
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
  have hkn : k < n := k_lt_param_n hk hB2k
  have hApos : 1 ≤ A * (u + 1) := by
    have : 1 ≤ B.factorial := Nat.factorial_pos B
    have : 1 ≤ A := Nat.one_le_pow (k + 1) B.factorial (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : n + 1 = A * (u + 1) := by omega
  refine ⟨n, hkn, ?_, ?_, ?_⟩
  · intro p hp hpk
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpfac (k + 1)) (u + 1)
    rw [sum_padicValNat_eq_factorial hp hkn hppow]
    exact le_trans (factorial_factorization_le (k + 1) p hp)
      (k_succ_le_carry_card hp (by omega) hppow)
  · intro p hp hkp hp2k i hik hpdvd
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpfac (k + 1)) (u + 1)
    have hpn1 : p ∣ n + 1 := dvd_trans (dvd_pow_self p (by omega)) hppow
    by_cases hi_lt : i + 1 < p
    · exact absurd hpdvd (not_dvd_sub_of_dvd_succ (by omega) hpn1 hi_lt)
    · have hval : padicValNat p (n - i) ≤ k + 1 := by
        have hmem : i ∈ range (k + 1) := mem_range.mpr (by omega)
        calc padicValNat p (n - i)
            ≤ ∑ i' ∈ range (k + 1), padicValNat p (n - i') :=
              single_le_sum (f := fun i' => padicValNat p (n - i'))
                (fun _ _ => Nat.zero_le _) hmem
          _ = ((k + 1).factorial).factorization p := sum_padicValNat_eq_factorial hp hkn hppow
          _ ≤ k + 1 := factorial_factorization_le (k + 1) p hp
      exact le_trans hval (k_succ_le_carry_card hp (by omega) hppow)
  · intro p hp h2kp i hik hpdvd
    by_cases hpB : p ≤ B
    · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hpA : p ∣ A := dvd_pow hpfac (by omega)
      have hpn1 : p ∣ n + 1 := by
        rw [hn1]
        exact dvd_mul_of_dvd_left hpA (u + 1)
      exact absurd hpdvd (not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega))
    · have hBp : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := by
        intro hsq
        apply huBad
        simp only [Bad, mem_filter]
        exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
      have hval1 : padicValNat p (n - i) = 1 :=
        padicValNat_eq_one_of_dvd_not_sq hp (by omega) hpdvd hnsq
      obtain ⟨j, hj1, hjc⟩ := hcarry u huS p hp hBp i hik hpdvd
      rw [hval1, pow_one]
      exact one_le_cofactor_carry_card hp hj1 hjc

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1
