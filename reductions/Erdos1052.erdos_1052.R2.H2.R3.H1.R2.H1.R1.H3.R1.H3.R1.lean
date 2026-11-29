import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

/-!
Eliminate `q ∈ {7, 31, 127}` and split `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H3` by
the number of odd prime factors of `1 + p` (`(d p).primeFactors.card = 2` vs `3 ≤ (d p).primeFactors.card`):

1. For every Mersenne prime `q ∈ S` (`3 < q`, `ordCompl[2] (1 + q) = 1`), `1 + q = 2 ^ m` with
   `m = (1 + q).factorization 2` odd and `3 ≤ m`. By `odd_ledger` and `shift_frequency`, the cases
   `m ∈ {3, 5, 7}` (`q ∈ {7, 31, 127}`) contribute at most `3` elements total, while `m = 9`
   (`q = 511 = 7 * 73`) and `m = 11` (`q = 2047 = 23 * 89`) contradict `q.Prime`. Hence every
   remaining element has `13 ≤ m`, `8191 ≤ q`, and `q % 24 = 7`.
2. Split the remaining elements by `(d p).primeFactors.card`:
   - `H1` (`(d p).primeFactors.card = 2`): forces `(d p).primeFactors = {q, r}`, `d p = q * r`,
     `1 + p = 2 ^ (j p) * q * r`, `7 ≤ r`, and `114673 ≤ p`.
   - `H2` (`3 ≤ (d p).primeFactors.card`): yields a third distinct prime `w ∈ (d p).primeFactors`
     with `w ∈ S`, `w % 3 = 1`, `7 ≤ w`, and `q * r * w ∣ d p`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H3_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1
open scoped Classical

private lemma single_prime_shift_le_one {a c u r : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hu : u ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2)
    (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => r ∈ S ∧ r ∣ 1 + p)).card ≤ 1 := by
  by_cases hrS : r ∈ S
  · have hled := odd_ledger hc.pos.ne' hu (fun p hp => (hSp p hp).1) hbal hr hr2
    have hfreq := shift_frequency (S := S) (r := r) hr
    have hnotc : ¬ r ∣ c := fun hd => (hSp r hrS).2 (dvd_mul_of_dvd_right hd _)
    have hcfac : c.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnotc
    have heq : S.filter (fun p => r ∈ S ∧ r ∣ 1 + p) = S.filter (fun p => r ∣ 1 + p) := by
      ext p; simp [hrS]
    rw [heq]
    rw [hcfac, if_pos hrS, zero_add] at hled
    omega
  · have hemp : S.filter (fun p => r ∈ S ∧ r ∣ 1 + p) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      exact hrS (mem_filter.mp hp).2.1
    simp [hemp]

private lemma mersenne_ge_8191 {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hord : ordCompl[2] (1 + q) = 1) (hq7 : q ≠ 7) (hq31 : q ≠ 31) (hq127 : q ≠ 127) :
    13 ≤ (1 + q).factorization 2 ∧ 8191 ≤ q ∧ q % 24 = 7 := by
  set m := (1 + q).factorization 2
  have h1q : 1 + q = 2 ^ m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hord, mul_one] at h
    exact h.symm
  have hm_odd : Odd m := by
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
    have hmod : 2 ^ m % 3 = 1 := by
      rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
      norm_num
    have h3q : 3 ∣ q := by omega
    have := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
    omega
  have hm13 : 13 ≤ m := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hm_odd
    have hcases : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 := by omega
    rcases hcases with hm | hm | hm | hm | hm | hm
    · rw [hm] at h1q; omega
    · rw [hm] at h1q; omega
    · rw [hm] at h1q; omega
    · rw [hm] at h1q; omega
    · have : q = 511 := by rw [hm] at h1q; omega
      rw [this] at hq; exact absurd hq (by norm_num)
    · have : q = 2047 := by rw [hm] at h1q; omega
      rw [this] at hq; exact absurd hq (by norm_num)
  have hq8191 : 8191 ≤ q := by
    have hpow : 8192 ≤ 2 ^ m :=
      le_trans (by decide : 8192 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) hm13)
    omega
  have h8 : 8 ∣ 1 + q := by
    rw [h1q]
    exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ m)
  have hq3m : q % 3 = 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hmod : 2 ^ m % 3 = 2 := by
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  exact ⟨hm13, hq8191, by omega⟩

private lemma prime_mod3_one_ge_seven {r : ℕ} (hr : r.Prime) (hr3 : r % 3 = 1) : 7 ≤ r := by
  by_contra hlt
  have hcases : r = 1 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)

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
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧ 114673 ≤ p ∧
        ∃ q ∈ S, 8191 ≤ q ∧ q % 24 = 7 ∧ d q = 1 ∧ q ∣ 1 + p ∧
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ 7 ≤ r ∧ d p = q * r ∧ 1 + p = 2 ^ j p * (q * r))).card ≤ K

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
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
        ∃ q ∈ S, 8191 ≤ q ∧ q % 24 = 7 ∧ d q = 1 ∧ q ∣ 1 + p ∧
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ 7 ≤ r ∧
        ∃ w ∈ S, w ≠ q ∧ w ≠ r ∧ w % 3 = 1 ∧ 7 ≤ w ∧ q * r * w ∣ d p ∧
          3 ≤ (d p).primeFactors.card ∧ d p = ∏ v ∈ (d p).primeFactors, v ∧
          ∀ z ∈ (d p).primeFactors, z ∈ S ∧ z % 3 = 1 ∧ (d p).factorization z = 1)).card ≤ K

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 c hc hcsq
  obtain ⟨h₁, K₁, hK₁⟩ := h1 c hc hcsq
  obtain ⟨h₂, K₂, hK₂⟩ := h2 c hc hcsq
  refine ⟨max h₁ h₂, 3 + K₁ + K₂, ?_⟩
  intro a S b σ u d j E up N X ha hScard hSIcc hSp hbal
  let N₁ := (range (h₁ + 1)).biUnion (fun i => up^[i] E)
  let N₂ := (range (h₂ + 1)).biUnion (fun i => up^[i] E)
  have hN₁_sub : N₁ ⊆ N :=
    biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ (le_max_left h₁ h₂)))
  have hN₂_sub : N₂ ⊆ N :=
    biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ (le_max_right h₁ h₂)))
  let A := X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
    ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧
      ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ q * r ∣ d p ∧ 14 * q ≤ 1 + p ∧
        2 ≤ (d p).primeFactors.card ∧ (d p).primeFactors = S.filter (fun z => z ∣ 1 + p) ∧
        d p = ∏ v ∈ (d p).primeFactors, v ∧
        ∀ z ∈ (d p).primeFactors, z ∈ S ∧ z % 3 = 1 ∧ (d p).factorization z = 1)
  let A7 := S.filter (fun p => 7 ∈ S ∧ 7 ∣ 1 + p)
  let A31 := S.filter (fun p => 31 ∈ S ∧ 31 ∣ 1 + p)
  let A127 := S.filter (fun p => 127 ∈ S ∧ 127 ∣ 1 + p)
  let A1 := X.filter (fun p => σ < p ∧ p ∉ N₁ ∧ p % 3 = 1 ∧ Odd (j p) ∧ 114673 ≤ p ∧
    ∃ q ∈ S, 8191 ≤ q ∧ q % 24 = 7 ∧ d q = 1 ∧ q ∣ 1 + p ∧
    ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ 7 ≤ r ∧ d p = q * r ∧ 1 + p = 2 ^ j p * (q * r))
  let A2 := X.filter (fun p => σ < p ∧ p ∉ N₂ ∧ p % 3 = 1 ∧ Odd (j p) ∧
    ∃ q ∈ S, 8191 ≤ q ∧ q % 24 = 7 ∧ d q = 1 ∧ q ∣ 1 + p ∧
    ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ 7 ≤ r ∧
    ∃ w ∈ S, w ≠ q ∧ w ≠ r ∧ w % 3 = 1 ∧ 7 ≤ w ∧ q * r * w ∣ d p ∧
      3 ≤ (d p).primeFactors.card ∧ d p = ∏ v ∈ (d p).primeFactors, v ∧
      ∀ z ∈ (d p).primeFactors, z ∈ S ∧ z % 3 = 1 ∧ (d p).factorization z = 1)
  have hu0 : u ≠ 0 := (Finset.prod_pos (fun _ _ => by omega)).ne'
  have hA7 : A7.card ≤ 1 :=
    single_prime_shift_le_one hc hu0 (by decide : Nat.Prime 7) (by decide) hSp hbal
  have hA31 : A31.card ≤ 1 :=
    single_prime_shift_le_one hc hu0 (by decide : Nat.Prime 31) (by decide) hSp hbal
  have hA127 : A127.card ≤ 1 :=
    single_prime_shift_le_one hc hu0 (by decide : Nat.Prime 127) (by decide) hSp hbal
  have hsub : A ⊆ (A7 ∪ (A31 ∪ A127)) ∪ (A1 ∪ A2) := by
    intro p hp
    obtain ⟨hpX, hσp, hpN, hp3, hodd_e, q, hqS, hq3, hdq, hqp_dvd,
      r, hrS, hrq, hr3, hqr_dvd, _, hpf_ge2, _, hdp_prod, hdp_all⟩ := mem_filter.mp hp
    have hpS : p ∈ S := (mem_filter.mp hpX).1
    by_cases hq7 : q = 7
    · subst hq7
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpS, hqS, hqp_dvd⟩))
    · by_cases hq31 : q = 31
      · subst hq31
        exact mem_union_left _ (mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨hpS, hqS, hqp_dvd⟩)))
      · by_cases hq127 : q = 127
        · subst hq127
          exact mem_union_left _ (mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨hpS, hqS, hqp_dvd⟩)))
        · obtain ⟨_, hq8191, hq24⟩ :=
            mersenne_ge_8191 (hSp q hqS).1 hq3 hdq hq7 hq31 hq127
          have hr7 : 7 ≤ r := prime_mod3_one_ge_seven (hSp r hrS).1 hr3
          have hdp_pos : 0 < d p := Nat.ordCompl_pos 2 (by omega)
          have hq_mem : q ∈ (d p).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨(hSp q hqS).1, dvd_trans (dvd_mul_right q r) hqr_dvd, hdp_pos.ne'⟩
          have hr_mem : r ∈ (d p).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨(hSp r hrS).1, dvd_trans (dvd_mul_left r q) hqr_dvd, hdp_pos.ne'⟩
          have hqr_sub : ({q, r} : Finset ℕ) ⊆ (d p).primeFactors := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact hq_mem
            · rw [mem_singleton.mp hx']; exact hr_mem
          have hqr_card : ({q, r} : Finset ℕ).card = 2 := card_pair hrq.symm
          by_cases hcard2 : (d p).primeFactors.card = 2
          · have hpf_eq : (d p).primeFactors = {q, r} :=
              (eq_of_subset_of_card_le hqr_sub (by omega)).symm
            have hdp_eq : d p = q * r := by
              rw [hdp_prod, hpf_eq, prod_pair hrq.symm]
            have h1p_eq : 1 + p = 2 ^ j p * (q * r) := by
              have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
              rw [show ordCompl[2] (1 + p) = d p from rfl, hdp_eq] at h
              exact h.symm
            have h2e2 : 2 ≤ 2 ^ j p := by
              have : 1 ≤ j p := by obtain ⟨k, hk⟩ := hodd_e; omega
              exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
            have hp114 : 114673 ≤ p := by nlinarith
            exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
              ⟨hpX, hσp, fun h => hpN (hN₁_sub h), hp3, hodd_e, hp114,
                q, hqS, hq8191, hq24, hdq, hqp_dvd, r, hrS, hrq, hr3, hr7, hdp_eq, h1p_eq⟩))
          · have hcard3 : 3 ≤ (d p).primeFactors.card := by omega
            have hdiff_ne : ((d p).primeFactors \ {q, r}).Nonempty := by
              rw [← card_pos, card_sdiff_of_subset hqr_sub, hqr_card]
              omega
            obtain ⟨w, hw⟩ := hdiff_ne
            obtain ⟨hw_pf, hw_not⟩ := mem_sdiff.mp hw
            have hwq : w ≠ q := fun h => hw_not (by simp [h])
            have hwr : w ≠ r := fun h => hw_not (by simp [h])
            obtain ⟨hwS, hw3, _⟩ := hdp_all w hw_pf
            have hw7 : 7 ≤ w := prime_mod3_one_ge_seven (hSp w hwS).1 hw3
            have hqrw_dvd : q * r * w ∣ d p := by
              have hsub3 : ({q, r, w} : Finset ℕ) ⊆ (d p).primeFactors := by
                intro x hx
                rcases mem_insert.mp hx with rfl | hx'
                · exact hq_mem
                · rcases mem_insert.mp hx' with rfl | hx''
                  · exact hr_mem
                  · rw [mem_singleton.mp hx'']; exact hw_pf
              have hdvd_prod := prod_dvd_prod_of_subset {q, r, w} (d p).primeFactors (fun x => x) hsub3
              rw [← hdp_prod] at hdvd_prod
              have hprod3 : ∏ x ∈ ({q, r, w} : Finset ℕ), x = q * r * w := by
                rw [prod_insert (by simp [hrq.symm, hwq.symm]), prod_pair hwr.symm, mul_assoc]
              rwa [hprod3] at hdvd_prod
            exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
              ⟨hpX, hσp, fun h => hpN (hN₂_sub h), hp3, hodd_e,
                q, hqS, hq8191, hq24, hdq, hqp_dvd, r, hrS, hrq, hr3, hr7,
                w, hwS, hwq, hwr, hw3, hw7, hqrw_dvd, hcard3, hdp_prod, hdp_all⟩))
  have hA1 : A1.card ≤ K₁ := hK₁ a S ha hScard hSIcc hSp hbal
  have hA2 : A2.card ≤ K₂ := hK₂ a S ha hScard hSIcc hSp hbal
  calc A.card
      ≤ ((A7 ∪ (A31 ∪ A127)) ∪ (A1 ∪ A2)).card := card_le_card hsub
    _ ≤ (A7 ∪ (A31 ∪ A127)).card + (A1 ∪ A2).card := card_union_le _ _
    _ ≤ (A7.card + (A31 ∪ A127).card) + (A1.card + A2.card) :=
        Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
    _ ≤ (A7.card + (A31.card + A127.card)) + (A1.card + A2.card) :=
        Nat.add_le_add_right (Nat.add_le_add_left (card_union_le _ _) _) _
    _ ≤ 3 + K₁ + K₂ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H3_R1
