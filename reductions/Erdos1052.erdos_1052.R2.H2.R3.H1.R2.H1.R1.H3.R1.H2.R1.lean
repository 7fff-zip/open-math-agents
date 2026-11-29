import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

/-!
Eliminate `m ∈ {3, 7, 11}` and split `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H2` on the
terminal-edge disjunction `(d t / s) % 5 ≠ 1 ∨ Even (j t)`:

1. By `odd_ledger` and `shift_frequency`, `q = 7` (`m = 3`) and `q = 127` (`m = 7`) each contribute
   at most `1` element to the filter. Moreover `m = 11` gives `q = 2047 = 23 * 89`, contradicting
   `q.Prime`. Hence every remaining element has `19 ≤ m`, `524287 ≤ q`, `q % 120 = 7`, and
   `1048573 ≤ p`.
2. Split the remaining elements by the terminal condition on `t ∈ S` (`s < t ∧ s ∣ 1 + t`):
   - `H1`: `(d t / s) % 5 ≠ 1`, which forces `d t ≠ s` and `2 * s ≤ d t` (composite odd part).
   - `H2`: `Even (j t)`, which forces `2 ≤ j t` and `4 ∣ 1 + t` (since `t` is an odd prime).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1
open scoped Classical

private lemma q_props_mod4_three {q m : ℕ} (hq : q.Prime) (hm : m.Prime) (hm4 : m % 4 = 3)
    (hm3 : m ≠ 3) (hm7 : m ≠ 7) (h1q : 1 + q = 2 ^ m) :
    19 ≤ m ∧ 524287 ≤ q ∧ q % 120 = 7 := by
  have hm19 : 19 ≤ m := by
    by_contra hlt
    have hcases : m = 11 ∨ m = 15 := by omega
    rcases hcases with rfl | rfl
    · have hq2047 : q = 2047 := by omega
      rw [hq2047] at hq
      exact absurd hq (by norm_num)
    · exact absurd hm (by decide)
  have hq524 : 524287 ≤ q := by
    have hpow : 524288 ≤ 2 ^ m :=
      le_trans (by decide : 524288 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) hm19)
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
  have hq5 : q % 5 = 2 := by
    have hmod : 2 ^ m % 5 = 3 := by
      have hk : m = 4 * (m / 4) + 3 := by omega
      rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  exact ⟨hm19, hq524, by omega⟩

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

private def CorePred (p q : ℕ) : Prop :=
  let m := (1 + q).factorization 2
  let e := (1 + p).factorization 2
  1 + q = 2 ^ m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m - 1) ∧ ¬ IsSquare ((2 : ℕ) ^ e + 1) ∧
  e ≠ 3 ∧ 1 + p + 2 ^ e = 2 ^ (e + m) ∧ IsSquare (1 + p + 2 ^ e) ∧ m % 4 = 3 ∧
  19 ≤ m ∧ 524287 ≤ q ∧ q % 120 = 7 ∧ 1048573 ≤ p ∧ p % 5 = 3 ∧ e % 4 = 1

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
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
        ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ CorePred p q ∧
        let U := fun r t : ℕ => t ∈ S ∧ r < t ∧ r ∣ d t ∧ (d t / r) % 5 = 1 ∧ Odd (j t)
        ∃ s ∈ S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s % 5 = 3 ∧ ¬ s ∣ 2 ^ a + 1 ∧
          ∃ t ∈ S, s < t ∧ s ∣ 1 + t ∧ (d t / s) % 5 ≠ 1 ∧ d t ≠ s ∧ 2 * s ≤ d t)).card ≤ K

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
        ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ CorePred p q ∧
        let U := fun r t : ℕ => t ∈ S ∧ r < t ∧ r ∣ d t ∧ (d t / r) % 5 = 1 ∧ Odd (j t)
        ∃ s ∈ S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s % 5 = 3 ∧ ¬ s ∣ 2 ^ a + 1 ∧
          ∃ t ∈ S, s < t ∧ s ∣ 1 + t ∧ Even (j t) ∧ 2 ≤ j t ∧ 4 ∣ 1 + t)).card ≤ K

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H2 := by
  intro h1 h2 c hc hcsq
  obtain ⟨h₁, K₁, hK₁⟩ := h1 c hc hcsq
  obtain ⟨h₂, K₂, hK₂⟩ := h2 c hc hcsq
  refine ⟨max h₁ h₂, 2 + K₁ + K₂, ?_⟩
  intro a S b σ u d j E up N X ha hScard hSIcc hSp hbal
  let N₁ := (range (h₁ + 1)).biUnion (fun i => up^[i] E)
  let N₂ := (range (h₂ + 1)).biUnion (fun i => up^[i] E)
  have hN₁_sub : N₁ ⊆ N :=
    biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ (le_max_left h₁ h₂)))
  have hN₂_sub : N₂ ⊆ N :=
    biUnion_subset_biUnion_of_subset_left _ (range_mono (Nat.succ_le_succ (le_max_right h₁ h₂)))
  let U := fun r t : ℕ => t ∈ S ∧ r < t ∧ r ∣ d t ∧ (d t / r) % 5 = 1 ∧ Odd (j t)
  let A := X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
    ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧
      let m := j q
      let e := j p
      1 + q = 2 ^ m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m - 1) ∧ ¬ IsSquare ((2 : ℕ) ^ e + 1) ∧
      e ≠ 3 ∧ 1 + p + 2 ^ e = 2 ^ (e + m) ∧ IsSquare (1 + p + 2 ^ e) ∧ m % 4 = 3 ∧
      p % 5 = 3 ∧ e % 4 = 1 ∧
      ∃ s ∈ S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s % 5 = 3 ∧ ¬ s ∣ 2 ^ a + 1 ∧
        ∃ t ∈ S, s < t ∧ s ∣ 1 + t ∧ ((d t / s) % 5 ≠ 1 ∨ Even (j t)))
  let A7 := S.filter (fun p => 7 ∈ S ∧ 7 ∣ 1 + p)
  let A127 := S.filter (fun p => 127 ∈ S ∧ 127 ∣ 1 + p)
  let A1 := X.filter (fun p => σ < p ∧ p ∉ N₁ ∧ p % 3 = 1 ∧ Odd (j p) ∧
    ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ CorePred p q ∧
      ∃ s ∈ S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s % 5 = 3 ∧ ¬ s ∣ 2 ^ a + 1 ∧
        ∃ t ∈ S, s < t ∧ s ∣ 1 + t ∧ (d t / s) % 5 ≠ 1 ∧ d t ≠ s ∧ 2 * s ≤ d t)
  let A2 := X.filter (fun p => σ < p ∧ p ∉ N₂ ∧ p % 3 = 1 ∧ Odd (j p) ∧
    ∃ q ∈ S, 3 < q ∧ d q = 1 ∧ q ∣ 1 + p ∧ d p = q ∧ CorePred p q ∧
      ∃ s ∈ S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s % 5 = 3 ∧ ¬ s ∣ 2 ^ a + 1 ∧
        ∃ t ∈ S, s < t ∧ s ∣ 1 + t ∧ Even (j t) ∧ 2 ≤ j t ∧ 4 ∣ 1 + t)
  have hu0 : u ≠ 0 := (Finset.prod_pos (fun _ _ => by omega)).ne'
  have hA7 : A7.card ≤ 1 :=
    single_prime_shift_le_one hc hu0 (by decide : Nat.Prime 7) (by decide) hSp hbal
  have hA127 : A127.card ≤ 1 :=
    single_prime_shift_le_one hc hu0 (by decide : Nat.Prime 127) (by decide) hSp hbal
  have hsub : A ⊆ (A7 ∪ A127) ∪ (A1 ∪ A2) := by
    intro p hp
    obtain ⟨hpX, hσp, hpN, hp3, hodd_e, q, hqS, hq3, hdq, hqp_dvd, hdp,
      h1q, hm_pr, hm_odd, hcop, hnsq, he3, hpow_eq, hsq, hm4, hp5, he4,
      s, hsS, hpath, hps, hs5, hs2a, t, htS, hst, hst_dvd, hterm⟩ := mem_filter.mp hp
    have hpS : p ∈ S := (mem_filter.mp hpX).1
    by_cases hm3 : j q = 3
    · have hq7 : q = 7 := by rw [hm3] at h1q; omega
      subst hq7
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpS, hqS, hqp_dvd⟩))
    · by_cases hm7 : j q = 7
      · have hq127 : q = 127 := by rw [hm7] at h1q; omega
        subst hq127
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpS, hqS, hqp_dvd⟩))
      · obtain ⟨hm19, hq524, hq120⟩ :=
          q_props_mod4_three (hSp q hqS).1 hm_pr hm4 hm3 hm7 h1q
        have hmul : 2 ^ j p * q = 1 + p := by
          have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
          rw [show ordCompl[2] (1 + p) = q from hdp] at h
          exact h
        have h2e2 : 2 ≤ 2 ^ j p := by
          have he1 : 1 ≤ j p := by omega
          exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he1)
        have hp1048 : 1048573 ≤ p := by nlinarith
        have hcp : CorePred p q :=
          ⟨h1q, hm_pr, hm_odd, hcop, hnsq, he3, hpow_eq, hsq, hm4, hm19, hq524, hq120,
            hp1048, hp5, he4⟩
        rcases hterm with hmod5 | heven_t
        · have hs_not2 : ¬ 2 ∣ s := by
            have := (hSp s hsS).1.odd_of_ne_two (by have := (mem_Icc.mp (hSIcc hsS)).1; omega)
            obtain ⟨k, hk⟩ := this; omega
          have hsdvd_dt : s ∣ d t := Nat.dvd_ordCompl_of_dvd_not_dvd hst_dvd hs_not2
          have hdt_ne : d t ≠ s := by
            intro heq
            rw [heq, Nat.div_self (hSp s hsS).1.pos] at hmod5
            exact hmod5 (by decide)
          have h2s_le : 2 * s ≤ d t := by
            obtain ⟨k, hk⟩ := hsdvd_dt
            have hk_pos : 0 < k := by
              have hdt_pos : 0 < d t := Nat.ordCompl_pos 2 (by omega)
              rcases Nat.eq_zero_or_pos k with rfl | hpos
              · simp at hk; omega
              · exact hpos
            have hk_ne1 : k ≠ 1 := by intro h1; rw [h1, mul_one] at hk; exact hdt_ne hk
            have hk2 : 2 ≤ k := by omega
            rw [hk, mul_comm]
            exact Nat.mul_le_mul_left s hk2
          exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
            ⟨hpX, hσp, fun h => hpN (hN₁_sub h), hp3, hodd_e,
              q, hqS, hq3, hdq, hqp_dvd, hdp, hcp,
              s, hsS, hpath, hps, hs5, hs2a, t, htS, hst, hst_dvd, hmod5, hdt_ne, h2s_le⟩))
        · have ht_odd : Odd t :=
            (hSp t htS).1.odd_of_ne_two (by have := (mem_Icc.mp (hSIcc htS)).1; omega)
          have h2t : 2 ∣ 1 + t := by obtain ⟨k, hk⟩ := ht_odd; omega
          have hjt1 : 1 ≤ j t := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2t
          have hjt2 : 2 ≤ j t := by obtain ⟨k, hk⟩ := heven_t; omega
          have h4t : 4 ∣ 1 + t := by
            have : 2 ^ 2 ∣ 1 + t := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hjt2
            simpa using this
          exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
            ⟨hpX, hσp, fun h => hpN (hN₂_sub h), hp3, hodd_e,
              q, hqS, hq3, hdq, hqp_dvd, hdp, hcp,
              s, hsS, hpath, hps, hs5, hs2a, t, htS, hst, hst_dvd, heven_t, hjt2, h4t⟩))
  have hA1 : A1.card ≤ K₁ := hK₁ a S ha hScard hSIcc hSp hbal
  have hA2 : A2.card ≤ K₂ := hK₂ a S ha hScard hSIcc hSp hbal
  calc A.card
      ≤ ((A7 ∪ A127) ∪ (A1 ∪ A2)).card := card_le_card hsub
    _ ≤ (A7 ∪ A127).card + (A1 ∪ A2).card := card_union_le _ _
    _ ≤ (A7.card + A127.card) + (A1.card + A2.card) :=
        Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
    _ ≤ 2 + K₁ + K₂ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H2_R1
