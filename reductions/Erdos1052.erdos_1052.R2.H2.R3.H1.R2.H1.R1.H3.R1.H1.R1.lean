import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

/-!
Eliminate `m = 5` (`q = 31`) and split `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H1` by the
2-adic valuation `e := (1 + p).factorization 2` (`e = 1` vs `5 ≤ e`):

1. By `odd_ledger` and `shift_frequency` from the parent module, at most one `p ∈ S` satisfies
   `31 ∣ 1 + p` when `31 ∈ S`, so the `m = 5` (`q = 31`) contribution is at most `1`.
2. For all remaining elements, `m.Prime ∧ m % 4 = 1 ∧ m ≠ 5` forces `13 ≤ m`, `8191 ≤ q`, and
   `q % 120 = 31`.
3. Since `Odd e` and `e ≠ 3`, either `e = 1` (`H1`: `1 + p = 2 * q`, `p % 240 = 61`, `16381 ≤ p`)
   or `5 ≤ e` (`H2`: `32 ∣ 1 + p`, `262111 ≤ p`).
4. Monotonicity of `N(h) := (range (h + 1)).biUnion (fun i => up^[i] E)` in `h` lets us combine
   `(h1, K1)` and `(h2, K2)` into `(max h1 h2, 1 + K1 + K2)`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1
open scoped Classical

private lemma q_props_of_m_ne_five {q m : ℕ} (hm : m.Prime) (hm4 : m % 4 = 1) (hm5 : m ≠ 5)
    (h1q : 1 + q = 2 ^ m) :
    13 ≤ m ∧ 8191 ≤ q ∧ q % 120 = 31 := by
  have hm13 : 13 ≤ m := by
    by_contra hlt
    have hcases : m = 1 ∨ m = 9 := by omega
    rcases hcases with rfl | rfl
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
  have hq8191 : 8191 ≤ q := by
    have hpow : 8192 ≤ 2 ^ m :=
      le_trans (by decide : 8192 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) hm13)
    omega
  have h8 : 8 ∣ 1 + q := by
    rw [h1q]
    exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ m)
  have hq3 : q % 3 = 1 := by
    have hmod : 2 ^ m % 3 = 2 := by
      have hk : m = 2 * (m / 2) + 1 := by omega
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  have hq5 : q % 5 = 1 := by
    have hmod : 2 ^ m % 5 = 2 := by
      have hk : m = 4 * (m / 4) + 1 := by omega
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  exact ⟨hm13, hq8191, by omega⟩

private def GoodPair (a p q : ℕ) : Prop :=
  let m := (1 + q).factorization 2
  let e := (1 + p).factorization 2
  1 + q = 2 ^ m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m - 1) ∧ ¬ IsSquare ((2 : ℕ) ^ e + 1) ∧
  e ≠ 3 ∧ 1 + p + 2 ^ e = 2 ^ (e + m) ∧ IsSquare (1 + p + 2 ^ e) ∧ m % 4 = 1 ∧
  13 ≤ m ∧ 8191 ≤ q ∧ q % 120 = 31 ∧
  (∀ (l : ℕ) (x : ℕ → ℕ), x 0 = q → (∀ i < l, x (i + 1) + 1 = 2 ^ e * x i) →
    (∀ i ≤ l, (x i).Prime) → l < if q ∣ 2 ^ e - 1 then q else m) ∧
  (∀ (l : ℕ) (x : ℕ → ℕ), x 0 = q → (∀ i < l, x (i + 1) + 1 = 2 * x i) →
    (x l).Prime → x l ∣ 2 ^ a + 1 → a.factorization 2 ≤ l)

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let σ := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
      let u := ∏ v ∈ b.primeFactors, (1 + v ^ b.factorization v)
      let d := fun v => ordCompl[2] (1 + v)
      let j := fun v : ℕ => (1 + v).factorization 2
      let E := S.filter (fun v => v % 3 ≠ 1 ∨ ∃ r ∈ (1 + v).primeFactors, r ≠ 2 ∧ (r ∉ S ∨ r % 3 ≠ 1))
      let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r ∣ 1 + v))
      let N := (range (h + 1)).biUnion (fun i => up^[i] E)
      let X := S.filter (fun p => ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ σ ∧ ∃ t ∈ S, p < t ∧ p ∣ 1 + t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 240 = 61 ∧ 16381 ≤ p ∧ j p = 1 ∧
        ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ 1 + p = 2 * q ∧ GoodPair a p q)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let σ := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
      let u := ∏ v ∈ b.primeFactors, (1 + v ^ b.factorization v)
      let d := fun v => ordCompl[2] (1 + v)
      let j := fun v : ℕ => (1 + v).factorization 2
      let E := S.filter (fun v => v % 3 ≠ 1 ∨ ∃ r ∈ (1 + v).primeFactors, r ≠ 2 ∧ (r ∉ S ∨ r % 3 ≠ 1))
      let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r ∣ 1 + v))
      let N := (range (h + 1)).biUnion (fun i => up^[i] E)
      let X := S.filter (fun p => ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ σ ∧ ∃ t ∈ S, p < t ∧ p ∣ 1 + t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ 262111 ≤ p ∧ Odd (j p) ∧ 5 ≤ j p ∧
        32 ∣ 1 + p ∧ ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ GoodPair a p q)).card ≤ K

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 c hc hcsq
  obtain ⟨h₁, K₁, hK₁⟩ := h1 c hc hcsq
  obtain ⟨h₂, K₂, hK₂⟩ := h2 c hc hcsq
  refine ⟨max h₁ h₂, 1 + K₁ + K₂, ?_⟩
  intro a S b σ u d j E up N X ha hScard hSIcc hSp hbal
  let N₁ := (range (h₁ + 1)).biUnion (fun i => up^[i] E)
  let N₂ := (range (h₂ + 1)).biUnion (fun i => up^[i] E)
  have hN₁_sub : N₁ ⊆ N :=
    biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ (le_max_left h₁ h₂)))
  have hN₂_sub : N₂ ⊆ N :=
    biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ (le_max_right h₁ h₂)))
  let A := X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
    ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧
      let m := j q
      let e := j p
      1 + q = 2 ^ m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m - 1) ∧ ¬ IsSquare ((2 : ℕ) ^ e + 1) ∧ e ≠ 3 ∧
      1 + p + 2 ^ e = 2 ^ (e + m) ∧ IsSquare (1 + p + 2 ^ e) ∧ m % 4 = 1 ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0 = q → (∀ i < l, x (i + 1) + 1 = 2 ^ e * x i) →
        (∀ i ≤ l, (x i).Prime) → l < if q ∣ 2 ^ e - 1 then q else m) ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0 = q → (∀ i < l, x (i + 1) + 1 = 2 * x i) →
        (x l).Prime → x l ∣ 2 ^ a + 1 → a.factorization 2 ≤ l))
  let A0 := S.filter (fun p => 31 ∈ S ∧ 31 ∣ 1 + p)
  let A1 := X.filter (fun p => σ < p ∧ p ∉ N₁ ∧ p % 240 = 61 ∧ 16381 ≤ p ∧ j p = 1 ∧
    ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ 1 + p = 2 * q ∧ GoodPair a p q)
  let A2 := X.filter (fun p => σ < p ∧ p ∉ N₂ ∧ p % 3 = 1 ∧ 262111 ≤ p ∧ Odd (j p) ∧ 5 ≤ j p ∧
    32 ∣ 1 + p ∧ ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ GoodPair a p q)
  have hA0 : A0.card ≤ 1 := by
    by_cases h31 : 31 ∈ S
    · have hu0 : u ≠ 0 := (Finset.prod_pos (fun _ _ => by omega)).ne'
      have hled := odd_ledger hc.pos.ne' hu0 (fun p hp => (hSp p hp).1) hbal
        (by decide : Nat.Prime 31) (by decide)
      have hfreq := shift_frequency (S := S) (r := 31) (by decide : Nat.Prime 31)
      have hnot31 : ¬ 31 ∣ c := fun hd => (hSp 31 h31).2 (dvd_mul_of_dvd_right hd _)
      have hcfac : c.factorization 31 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot31
      have hA0_eq : A0 = S.filter (fun p => 31 ∣ 1 + p) := by
        ext p; simp [A0, h31]
      rw [hA0_eq]
      rw [hcfac, if_pos h31, zero_add] at hled
      omega
    · have hA0_emp : A0 = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        exact h31 (mem_filter.mp hp).2.1
      simp [hA0_emp]
  have hsub : A ⊆ A0 ∪ (A1 ∪ A2) := by
    intro p hp
    obtain ⟨hpX, hσp, hpN, hp3, hodd_e, q, hqS, hq3, hdq, hqp_dvd, hdp,
      h1q, hm_pr, hm_odd, hcop, hnsq, he3, hpow_eq, hsq, hm4, hchain1, hchain2⟩ :=
      mem_filter.mp hp
    have hpS : p ∈ S := (mem_filter.mp hpX).1
    by_cases hm5 : j q = 5
    · have hq31 : q = 31 := by rw [hm5] at h1q; omega
      subst hq31
      apply mem_union_left
      exact mem_filter.mpr ⟨hpS, hqS, hqp_dvd⟩
    · obtain ⟨hm13, hq8191, hq120⟩ := q_props_of_m_ne_five hm_pr hm4 hm5 h1q
      have hgp : GoodPair a p q :=
        ⟨h1q, hm_pr, hm_odd, hcop, hnsq, he3, hpow_eq, hsq, hm4, hm13, hq8191, hq120,
          hchain1, hchain2⟩
      have hmul : 2 ^ j p * q = 1 + p := by
        have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
        rw [show ordCompl[2] (1 + p) = q from hdp] at h
        exact h
      by_cases he1 : j p = 1
      · have h1p2q : 1 + p = 2 * q := by rw [he1, pow_one] at hmul; exact hmul.symm
        apply mem_union_right
        apply mem_union_left
        exact mem_filter.mpr ⟨hpX, hσp, fun h => hpN (hN₁_sub h), by omega, by omega, he1,
          q, hqS, hq3, hdq, hqp_dvd, hdp, h1p2q, hgp⟩
      · have he5 : 5 ≤ j p := by obtain ⟨k, hk⟩ := hodd_e; omega
        have h32 : 32 ∣ 1 + p := by
          have : 2 ^ 5 ∣ 1 + p := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr he5
          simpa using this
        have h2e32 : 32 ≤ 2 ^ j p :=
          le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) he5)
        have hp262 : 262111 ≤ p := by nlinarith
        apply mem_union_right
        apply mem_union_right
        exact mem_filter.mpr ⟨hpX, hσp, fun h => hpN (hN₂_sub h), hp3, hp262, hodd_e, he5, h32,
          q, hqS, hq3, hdq, hqp_dvd, hdp, hgp⟩
  have hA1 : A1.card ≤ K₁ := hK₁ a S ha hScard hSIcc hSp hbal
  have hA2 : A2.card ≤ K₂ := hK₂ a S ha hScard hSIcc hSp hbal
  calc A.card
      ≤ (A0 ∪ (A1 ∪ A2)).card := card_le_card hsub
    _ ≤ A0.card + (A1 ∪ A2).card := card_union_le _ _
    _ ≤ A0.card + (A1.card + A2.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ 1 + K₁ + K₂ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R1
