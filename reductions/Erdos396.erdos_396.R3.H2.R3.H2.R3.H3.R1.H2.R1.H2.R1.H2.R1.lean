import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

private noncomputable def carries (p n : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card

private lemma centralBinom_factorization_eq_carries {p n : ℕ} (hp : p.Prime) :
    (n.centralBinom).factorization p = carries p n := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  simpa [carries] using
    (Nat.factorization_choose' (n := n) (k := n) (b := Nat.log p (n + n) + 1) hp (by omega))

private lemma mod_eq_sub_one_of_dvd_succ {m n : ℕ} (hm : 2 ≤ m) (hd : m ∣ n + 1) :
    n % m = m - 1 := by
  rcases hd with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hn : n = m * (q - 1) + (m - 1) := by
    have : m * q = m * (q - 1) + m := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [mul_add, mul_one]
    omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma small_prime_le_carries {k n p i : ℕ} (hp : p.Prime) (hn : k < n) (hi : i ≤ k)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p ≤ carries p n := by
  have hlt : (n - i).factorization p < k + 1 := by
    by_contra hge
    have hle : k + 1 ≤ (n - i).factorization p := by omega
    have hni_ne : n - i ≠ 0 := by omega
    have hpow_dvd : p ^ (k + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization hni_ne).mpr hle
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    have hdvd_i1 : p ^ (k + 1) ∣ i + 1 :=
      (Nat.dvd_add_right hpow_dvd).mp (hsum.symm ▸ hdvd)
    have hle_i1 : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd_i1
    have h2pow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2le : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hcarries : k + 1 ≤ carries p n := by
    have hpow_le : p ^ (k + 1) ≤ n + n := by
      have hle_n1 : p ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hlog : k + 1 ≤ Nat.log p (n + n) :=
      Nat.le_log_of_pow_le hp.one_lt hpow_le
    have hsub : Finset.Ico 1 (k + 2) ⊆
        (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      have hjdvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
      have hpj2 : 2 ≤ p ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hmod : n % p ^ j = p ^ j - 1 := mod_eq_sub_one_of_dvd_succ hpj2 hjdvd
      rw [hmod]
      omega
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hcard
    dsimp [carries]
    omega
  omega

/-- Density bound for simple large primes (`v_p(n - i) = 1`, `p > k + 1`) along `n = t * M - 1`: for all large `N`, fewer than `N / 2` values of `t ∈ [1, N]` fail the Kummer carry condition. -/
def H1 : Prop :=
  ∀ k M : ℕ, 1 ≤ k → 0 < M → (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ M) →
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      2 * ((Finset.Icc 1 N).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ ∃ i ≤ k,
          (t * M - 1 - i).factorization p = 1 ∧ carries p (t * M - 1) = 0)).card < N

/-- Density bound for repeated large primes (`2 ≤ v_p(n - i)`, `p > k + 1`) along `n = t * M - 1`: for all large `N`, fewer than `N / 2` values of `t ∈ [1, N]` fail the Kummer carry condition. -/
def H2 : Prop :=
  ∀ k M : ℕ, 1 ≤ k → 0 < M → (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ M) →
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      2 * ((Finset.Icc 1 N).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ ∃ i ≤ k,
          2 ≤ (t * M - 1 - i).factorization p ∧
          carries p (t * M - 1) < (t * M - 1 - i).factorization p)).card < N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  let k := K + 1
  let M := (k + 1).factorial * ∏ p ∈ (Finset.range (k + 2)).filter Nat.Prime, p ^ (k + 1)
  have hk1 : 1 ≤ k := by omega
  have hM_pos : 0 < M := by
    apply Nat.mul_pos (Nat.factorial_pos _)
    exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hM_pow : ∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ M := by
    intro p hp hple
    apply dvd_mul_of_dvd_right
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hM_fact : (k + 1).factorial ∣ M := dvd_mul_right _ _
  have hM_gt : k + 1 < M := by
    have h2dvd : 2 ^ (k + 1) ∣ M := hM_pow 2 Nat.prime_two (by omega)
    have h2le : 2 ^ (k + 1) ≤ M := Nat.le_of_dvd hM_pos h2dvd
    have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨N₁, hN₁⟩ := h1 k M hk1 hM_pos hM_pow
  obtain ⟨N₂, hN₂⟩ := h2 k M hk1 hM_pos hM_pow
  let N := max (max N₁ N₂) 1
  let bad₁ := (Finset.Icc 1 N).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ ∃ i ≤ k,
      (t * M - 1 - i).factorization p = 1 ∧ carries p (t * M - 1) = 0)
  let bad₂ := (Finset.Icc 1 N).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ ∃ i ≤ k,
      2 ≤ (t * M - 1 - i).factorization p ∧
      carries p (t * M - 1) < (t * M - 1 - i).factorization p)
  have hb1 : 2 * bad₁.card < N := hN₁ N (le_trans (le_max_left N₁ N₂) (le_max_left _ _))
  have hb2 : 2 * bad₂.card < N := hN₂ N (le_trans (le_max_right N₁ N₂) (le_max_left _ _))
  have hcard_lt : (bad₁ ∪ bad₂).card < (Finset.Icc 1 N).card := by
    have h1' : (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le bad₁ bad₂
    have h2' : (Finset.Icc 1 N).card = N := by simp
    omega
  have hnot_sub : ¬ Finset.Icc 1 N ⊆ bad₁ ∪ bad₂ := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, htIcc, ht_not⟩ := Finset.not_subset.mp hnot_sub
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htIcc).1
  have ht_not1 : t ∉ bad₁ := fun h => ht_not (Finset.mem_union_left _ h)
  have ht_not2 : t ∉ bad₂ := fun h => ht_not (Finset.mem_union_right _ h)
  let n := t * M - 1
  have hn_succ : n + 1 = t * M := by
    have : 1 ≤ t * M := Nat.mul_pos (by omega) hM_pos
    omega
  have hn_gt : k < n := by
    have : M ≤ t * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  refine ⟨k, by omega, n, hn_gt, ?_, ?_⟩
  · rw [hn_succ]
    exact dvd_mul_of_dvd_right hM_fact t
  · intro i hi
    have hni_ne : n - i ≠ 0 := by omega
    have hcb_ne : n.centralBinom ≠ 0 := Nat.ne_of_gt (Nat.centralBinom_pos n)
    rw [← Nat.factorization_le_iff_dvd hni_ne hcb_ne]
    intro p
    by_cases hp : p.Prime
    · rw [centralBinom_factorization_eq_carries hp]
      by_cases hple : p ≤ k + 1
      · apply small_prime_le_carries hp hn_gt hi
        rw [hn_succ]
        exact dvd_mul_of_dvd_right (hM_pow p hp hple) t
      · have hpgt : k + 1 < p := by omega
        by_cases hv0 : (n - i).factorization p = 0
        · omega
        · by_cases hv1 : (n - i).factorization p = 1
          · have hcar : carries p n ≠ 0 := by
              intro hc0
              exact ht_not1 (Finset.mem_filter.mpr ⟨htIcc, p, hp, hpgt, i, hi, hv1, hc0⟩)
            omega
          · have hv2 : 2 ≤ (n - i).factorization p := by omega
            by_contra hlt
            have hlt' : carries p n < (n - i).factorization p := by omega
            exact ht_not2 (Finset.mem_filter.mpr ⟨htIcc, p, hp, hpgt, i, hi, hv2, hlt'⟩)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
