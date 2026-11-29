import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2

/-!
Reduce `Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2` by parametrizing
`n = B.factorial ^ (k + 1) * (u + 1) - 1` with `k ≥ max K 2`, `B ≥ k + 1`, and `L := fun _ => k + 1`:
1. Closes the entire `p ≤ B` conjunct unconditionally: proves `p ^ (k + 1) ∣ n + 1` and
   `(n.descFactorial (k + 1)).factorization p = ((k + 1)!).factorization p ≤ k + 1`.
2. For `B < p`, closes all primes not dividing any `n - i` (`i ≤ k`) trivially and proves
   `(n.descFactorial (k + 1)).factorization p ≤ 1` whenever `¬ p ^ 2 ∣ n - i` for all `i ≤ k`.
3. Converts a single carry witness `1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)` to `1 ≤ card`, decoupling
   into `H1` (free of `L`, `descFactorial`, `factorization`, and `card`) and an unconditional
   elementary prime-square exception bound `H2`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1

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

private lemma one_le_carry_card_ico {n p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    1 ≤ ((Ico 1 (2 * n + 1)).filter fun j' => p ^ j' ≤ 2 * (n % p ^ j')).card := by
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2j : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
  have hj_lt_2j : j < 2 ^ j := Nat.lt_two_pow_self
  have hmem : j ∈ (Ico 1 (2 * n + 1)).filter (fun j' => p ^ j' ≤ 2 * (n % p ^ j')) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by omega⟩, hcarry⟩
  exact card_pos.mpr ⟨j, hmem⟩

private lemma unique_dvd_in_window {k n p i₁ i₂ : ℕ} (hkn : k < n) (hkp : k + 1 < p)
    (hi₁ : i₁ < k + 1) (hi₂ : i₂ < k + 1) (hd₁ : p ∣ n - i₁) (hd₂ : p ∣ n - i₂) :
    i₁ = i₂ := by
  by_cases hle : i₁ ≤ i₂
  · have hsub : (n - i₁) - (n - i₂) = i₂ - i₁ := by omega
    have hd : p ∣ i₂ - i₁ := hsub ▸ Nat.dvd_sub hd₁ hd₂
    by_contra hne
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  · have hsub : (n - i₂) - (n - i₁) = i₁ - i₂ := by omega
    have hd : p ∣ i₁ - i₂ := hsub ▸ Nat.dvd_sub hd₂ hd₁
    exact absurd hd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

private lemma descFactorial_fac_le_one {k n p : ℕ} (hkn : k < n) (hp : p.Prime) (hkp : k + 1 < p)
    (hnsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by have := mem_range.mp hi; omega),
    Finsupp.finsetSum_apply]
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hd₀⟩ := hex
    have hzero : ∀ i ∈ range (k + 1), i ≠ i₀ → (n - i).factorization p = 0 := by
      intro i hi hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hne (unique_dvd_in_window hkn hkp (mem_range.mp hi) (mem_range.mp hi₀) hd hd₀)
    rw [sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
    have hi₀_le : i₀ ≤ k := by have := mem_range.mp hi₀; omega
    by_contra hgt
    exact hnsq i₀ hi₀_le ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
  · push Not at hex
    have h0 : ∑ i ∈ range (k + 1), (n - i).factorization p = 0 := by
      apply sum_eq_zero
      intro i hi
      exact Nat.factorization_eq_zero_of_not_dvd (hex i hi)
    omega

private lemma k_lt_param_n {k B u : ℕ} (hk : 2 ≤ k) (hB : k + 1 ≤ B) :
    k < B.factorial ^ (k + 1) * (u + 1) - 1 := by
  have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow_ge : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : k + 2 ≤ B.factorial ^ 2 := by nlinarith
  have hmul : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hkge, C, hC2, hB⟩ := h1 K
  have hKk : K ≤ k := le_trans (le_max_left K 2) hkge
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hkge
  obtain ⟨B₀, hB₀⟩ := h2 k hk2 C hC2
  obtain ⟨B, hBge, hT⟩ := hB B₀
  have hBk : k + 1 ≤ B := le_trans (le_max_right B₀ (k + 1)) hBge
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
  have hkn : k < n := k_lt_param_n hk2 hBk
  have hApos : 1 ≤ A * (u + 1) := by
    have : 1 ≤ B.factorial := Nat.factorial_pos B
    have : 1 ≤ A := Nat.one_le_pow (k + 1) B.factorial (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : n + 1 = A * (u + 1) := by omega
  refine ⟨k, hKk, B, n, hkn, fun _ => k + 1, ?_, ?_⟩
  · intro p hp hpB
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpfac (k + 1)) (u + 1)
    refine ⟨hppow, ?_⟩
    dsimp only
    rw [descFactorial_fac_eq_factorial hp hkn hppow]
    exact factorial_factorization_le (k + 1) p hp
  · intro p hp hBp
    by_cases hex : ∃ i ≤ k, p ∣ n - i
    · obtain ⟨i₀, hi₀, hd₀⟩ := hex
      have hnsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i := by
        intro i hik hsq
        apply huBad
        simp only [Bad, mem_filter]
        exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
      have hdesc1 : (n.descFactorial (k + 1)).factorization p ≤ 1 :=
        descFactorial_fac_le_one hkn hp (by omega) hnsq
      obtain ⟨j, hj1, hjc⟩ := hcarry u huS p hp hBp i₀ hi₀ hd₀
      exact le_trans hdesc1 (one_le_carry_card_ico hp hj1 hjc)
    · push Not at hex
      rw [Nat.descFactorial_eq_prod_range,
        Nat.factorization_prod (fun i hi => by have := mem_range.mp hi; omega),
        Finsupp.finsetSum_apply]
      have h0 : ∑ i ∈ range (k + 1), (n - i).factorization p = 0 := by
        apply sum_eq_zero
        intro i hi
        exact Nat.factorization_eq_zero_of_not_dvd (hex i (by have := mem_range.mp hi; omega))
      rw [h0]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1
