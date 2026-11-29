import OMAReductions.R_Erdos396_erdos_396_R4

-- Reduction Erdos396.erdos_396.R4.H2.R6 of step Erdos396.erdos_396.R4.H2

/-!
# Extended Primorial-Power Buffer, Prime-Square Sieve, and Cofactor Invariance (`R4.H2.R6`)

Target `OMA.R_Erdos396_erdos_396_R4.H2` asks, for every `k`, for an integer `n > k` such that
`p ^ (k + 1) ∣ n + 1` for all primes `p ≤ k + 1` and
`(n - i).factorization p ≤ (Nat.centralBinom n).factorization p` for all primes `p > k + 1` and
`i ≤ k`.

We prove unconditionally:
1. **Extended primorial-power progression and medium-prime buffer annihilation
   (`primorial_pow_ge_succ_succ`, `buffer_prime_factorization_zero`)**:
   fixing a prime cutoff `B ≥ 2 * k + 2` and setting
   `M = ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)`, every candidate
   `n = M * (t + 1) - 1` satisfies `k < n`, `p ^ (k + 1) ∣ n + 1` for all `p ≤ k + 1`, and
   `(n - i).factorization p = 0` for every medium buffer prime `k + 1 < p ≤ B` and `i ≤ k`.
2. **Finite-window prime-square progression sieve (`square_sieve_progression`)**:
   every prime `p > B` is coprime to `M`, so for each shift `i ≤ k` the square congruence
   `p ^ 2 ∣ (M * (t + 1) - 1) - i` hits at most `T / p ^ 2 + 1` indices `t ∈ range T` and is
   empty above `Nat.sqrt (M * T)`. Discrete telescoping
   `T / (m + 1) ^ 2 + T / (m + 1) ≤ T / m` bounds the prime-square exceptional set by
   `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
3. **Shift-affine cofactor localization (`main`)**:
   outside the prime-square exceptional set, every prime `p > B` dividing `n - i` satisfies
   `(n - i).factorization p ≤ 1` and `n = p * ((n - i) / p) + i` with `2 * i < p`. Applying
   shift-affine Kummer invariance (`H1`) equates `(Nat.centralBinom n).factorization p` with
   `(Nat.centralBinom ((n - i) / p)).factorization p`, reducing `R4.H2` to cofactor divisibility
   `p ∣ Nat.centralBinom ((n - i) / p)` (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R6

open Finset

/-- Shift-affine Kummer valuation invariance: for every prime `p`, cofactor `q`, and remainder
`i` with `2 * i < p` (no carry out of the units digit on doubling `p * q + i`),
`(Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p`. -/
def H1 : Prop :=
  ∀ p q i : ℕ, p.Prime → 2 * i < p →
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p

/-- Cofactor central-binomial divisibility on an extended primorial-power progression:
for each `k`, there exist a prime buffer `B ≥ 2 * k + 2`, a window length `T`, and a subset
`G ⊆ Finset.range T` outnumbering the prime-square sieve bound
`(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` such that for every `t ∈ G`, prime `p > B`, and
`i ≤ k` with `p ∣ (M * (t + 1) - 1) - i`, `p` divides `Nat.centralBinom ((n - i) / p)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        ∀ i : ℕ, i ≤ k → p ∣ n - i →
          p ∣ Nat.centralBinom ((n - i) / p)

lemma primorial_pow_ge_succ_succ {k B : ℕ} (hB : 2 * k + 2 ≤ B) :
    k + 2 ≤ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) := by
  have h2_mem : 2 ∈ (Finset.Icc 1 B).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have h2_dvd : 2 ^ (k + 1) ∣ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) :=
    Finset.dvd_prod_of_mem _ h2_mem
  have hpos : 0 < ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) :=
    Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos (k + 1)
  have hle : 2 ^ (k + 1) ≤ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) :=
    Nat.le_of_dvd hpos h2_dvd
  have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  omega

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : p ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

lemma primorial_pow_prime_dvd_le {k B p : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) : p ≤ B := by
  obtain ⟨q, hq_mem, hp_qpow⟩ := prime_dvd_finset_prod hp hd
  obtain ⟨hq_Icc, hqP⟩ := Finset.mem_filter.mp hq_mem
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp (hp.dvd_of_dvd_pow hp_qpow)
  exact hpq ▸ (Finset.mem_Icc.mp hq_Icc).2

lemma buffer_prime_factorization_zero {k n p i : ℕ} (hkn : k < n) (hpk : k + 1 < p)
    (hdvd : p ∣ n + 1) (hi : i ≤ k) :
    (n - i).factorization p = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd fun hni => ?_
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hpi1 : p ∣ i + 1 := (Nat.dvd_add_iff_right hni).mpr (hsum ▸ hdvd)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpi1
  omega

lemma congruence_hit_card_le {M d i T : ℕ} (hd : 0 < d) (hM : i + 2 ≤ M) (hcop : M.Coprime d) :
    ((Finset.range T).filter (fun t => d ∣ (M * (t + 1) - 1) - i)).card ≤ T / d + 1 := by
  let S := (Finset.range T).filter (fun t => d ∣ (M * (t + 1) - 1) - i)
  change S.card ≤ T / d + 1
  by_cases hne : S.Nonempty
  · let t0 := S.min' hne
    have ht0_mem : t0 ∈ S := Finset.min'_mem S hne
    have ht0_dvd : d ∣ (M * (t0 + 1) - 1) - i := (Finset.mem_filter.mp ht0_mem).2
    have h_dvd_diff : ∀ t ∈ S, d ∣ t - t0 := by
      intro t ht
      have ht_le : t0 ≤ t := Finset.min'_le S t ht
      have ht_dvd : d ∣ (M * (t + 1) - 1) - i := (Finset.mem_filter.mp ht).2
      have hMt0 : i + 2 ≤ M * (t0 + 1) :=
        hM.trans (Nat.le_mul_of_pos_right M (by omega))
      have hMt : i + 2 ≤ M * (t + 1) :=
        hM.trans (Nat.le_mul_of_pos_right M (by omega))
      have hmul_step : M * (t0 + 1) + M * (t - t0) = M * (t + 1) := by
        rw [← Nat.mul_add, show (t0 + 1) + (t - t0) = t + 1 by omega]
      have hdiff_eq : ((M * (t0 + 1) - 1) - i) + M * (t - t0) = (M * (t + 1) - 1) - i := by
        omega
      have hd_prod : d ∣ M * (t - t0) :=
        (Nat.dvd_add_iff_right ht0_dvd).mpr (hdiff_eq.symm ▸ ht_dvd)
      exact hcop.symm.dvd_of_dvd_mul_left hd_prod
    let φ : ℕ → ℕ := fun t => (t - t0) / d
    have hinj : Set.InjOn φ (S : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have h1 : t0 ≤ t1 := Finset.min'_le S t1 ht1
      have h2 : t0 ≤ t2 := Finset.min'_le S t2 ht2
      have hd1 : d * φ t1 = t1 - t0 := Nat.mul_div_cancel' (h_dvd_diff t1 ht1)
      have hd2 : d * φ t2 = t2 - t0 := Nat.mul_div_cancel' (h_dvd_diff t2 ht2)
      rw [heq] at hd1
      omega
    have hsub : S.image φ ⊆ Finset.range (T / d + 1) := by
      intro y hy
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
      have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp htS).1
      have hle_div : (t - t0) / d ≤ T / d := Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle_div)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma div_sq_add_div_le (T m : ℕ) (hm : 0 < m) :
    T / (m + 1) ^ 2 + T / (m + 1) ≤ T / m := by
  have h1 : T / (m + 1) ^ 2 ≤ T / (m * (m + 1)) :=
    Nat.div_le_div_left (by nlinarith : m * (m + 1) ≤ (m + 1) ^ 2) (Nat.mul_pos hm (by omega))
  let q := T / (m * (m + 1))
  let r := T % (m * (m + 1))
  have hT : m * (m + 1) * q + r = T := Nat.div_add_mod T (m * (m + 1))
  have hdiv_m : T / m = (m + 1) * q + r / m := by
    rw [← hT, show m * (m + 1) * q + r = r + m * ((m + 1) * q) by ring,
      Nat.add_mul_div_left _ _ hm, add_comm]
  have hdiv_m1 : T / (m + 1) = m * q + r / (m + 1) := by
    rw [← hT, show m * (m + 1) * q + r = r + (m + 1) * (m * q) by ring,
      Nat.add_mul_div_left _ _ (by omega), add_comm]
  have hr_le : r / (m + 1) ≤ r / m := Nat.div_le_div_left (by omega) hm
  calc
    T / (m + 1) ^ 2 + T / (m + 1)
      ≤ q + (m * q + r / (m + 1)) := Nat.add_le_add h1 (le_of_eq hdiv_m1)
    _ ≤ (m + 1) * q + r / m := by nlinarith
    _ = T / m := hdiv_m.symm

lemma sum_div_sq_add_tail_le (T B : ℕ) (hB : 0 < B) :
    ∀ L : ℕ, (∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2)) + T / (B + L) ≤ T / B
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, Nat.add_assoc]
    have hstep := div_sq_add_div_le T (B + L) (by omega)
    have hrew : B + (L + 1) = B + L + 1 := by omega
    rw [hrew]
    exact (Nat.add_le_add_left hstep _).trans (sum_div_sq_add_tail_le T B hB L)

lemma square_sieve_progression {k B T : ℕ} (hB : 2 * k + 2 ≤ B) :
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∃ bad : Finset ℕ,
      bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ (M * (t + 1) - 1) - i → t ∈ bad := by
  classical
  let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hM_ge : k + 2 ≤ M := primorial_pow_ge_succ_succ hB
  let L := Nat.sqrt (M * T)
  let hit : ℕ → ℕ → Finset ℕ := fun i j =>
    if (B + j + 1).Prime then
      (Finset.range T).filter (fun t => (B + j + 1) ^ 2 ∣ (M * (t + 1) - 1) - i)
    else ∅
  let bad := (Finset.range (k + 1)).biUnion (fun i => (Finset.range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have h_each : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range L,
        (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      intro i hi j _
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      dsimp [hit]
      split_ifs with hp
      · have hnot_dvd : ¬ (B + j + 1) ∣ M := fun hd => by
          have hle := primorial_pow_prime_dvd_le hp hd
          omega
        have hcop : M.Coprime ((B + j + 1) ^ 2) :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right 2
        exact congruence_hit_card_le (by positivity) (by omega) hcop
      · simp
    have h_inner : ∀ i ∈ Finset.range (k + 1),
        ((Finset.range L).biUnion (hit i)).card ≤ T / B + L + 1 := by
      intro i hi
      calc
        ((Finset.range L).biUnion (hit i)).card
          ≤ ∑ j ∈ Finset.range L, (hit i j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2 + 1) :=
            Finset.sum_le_sum (h_each i hi)
        _ = (∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2)) + L := by
            rw [Finset.sum_add_distrib]; simp
        _ ≤ T / B + L + 1 := by
            have hsum_le : ∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2) ≤ T / B :=
              (Nat.le_add_right _ (T / (B + L))).trans (sum_div_sq_add_tail_le T B (by omega) L)
            exact (Nat.add_le_add_right hsum_le L).trans (Nat.le_succ _)
    calc
      bad.card ≤ ∑ i ∈ Finset.range (k + 1), ((Finset.range L).biUnion (hit i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + L + 1) := Finset.sum_le_sum h_inner
      _ = (k + 1) * (T / B + L + 1) := by simp
  · intro t htT i hik p hp hpB hsq
    have hMt_pos : k + 2 ≤ M * (t + 1) := hM_ge.trans (Nat.le_mul_of_pos_right M (by omega))
    have hMt_le : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hni_pos : 0 < (M * (t + 1) - 1) - i := by omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hni_pos hsq).trans (by omega)
    have hp_le_L : p ≤ L := Nat.le_sqrt'.mpr (by simpa [pow_two] using hp2_le)
    let j := p - (B + 1)
    have hj_eq : B + j + 1 = p := by dsimp [j]; omega
    have hj_lt : j < L := by dsimp [j]; omega
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    dsimp [hit]
    rw [hj_eq, if_pos hp]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, hsq⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨B, hB, T, G, hGT, hsize, hgood⟩ := h2 k
  let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hM_ge : k + 2 ≤ M := primorial_pow_ge_succ_succ hB
  obtain ⟨bad, hbad_card, hbad_mem⟩ := square_sieve_progression (T := T) hB
  have hnot_sub : ¬ G ⊆ bad := fun hsub =>
    (hbad_card.trans_lt hsize).not_ge (Finset.card_le_card hsub)
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  let n := M * (t + 1) - 1
  have hMt_ge : k + 2 ≤ M * (t + 1) := hM_ge.trans (Nat.le_mul_of_pos_right M (by omega))
  have hkn : k < n := by dsimp [n]; omega
  have hn1_eq : n + 1 = M * (t + 1) := by dsimp [n]; omega
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hpk
    have hp_mem : p ∈ (Finset.Icc 1 B).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, by omega⟩, hp⟩
    rw [hn1_eq]
    exact (Finset.dvd_prod_of_mem (fun q => q ^ (k + 1)) hp_mem).trans (dvd_mul_right M (t + 1))
  · intro p hp hpk i hik
    by_cases hpB : p ≤ B
    · have hp_mem : p ∈ (Finset.Icc 1 B).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpB⟩, hp⟩
      have hp_dvd_n1 : p ∣ n + 1 := by
        rw [hn1_eq]
        exact (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans
          ((Finset.dvd_prod_of_mem (fun q => q ^ (k + 1)) hp_mem).trans (dvd_mul_right M (t + 1)))
      rw [buffer_prime_factorization_zero hkn hpk hp_dvd_n1 hik]
      exact Nat.zero_le _
    · by_cases hp_ni : p ∣ n - i
      · have hnot_sq : ¬ p ^ 2 ∣ n - i := fun hsq =>
          ht_not_bad (hbad_mem t (Finset.mem_range.mp (hGT htG)) i hik p hp (by omega) hsq)
        have hni_nz : n - i ≠ 0 := by omega
        have hfac_le1 : (n - i).factorization p ≤ 1 := by
          by_contra hge2
          exact hnot_sq ((hp.pow_dvd_iff_le_factorization hni_nz).mpr (by omega))
        let q := (n - i) / p
        have hni_eq : p * q = n - i := Nat.mul_div_cancel' hp_ni
        have hn_eq : n = p * q + i := by omega
        have h2i_lt : 2 * i < p := by omega
        have hp_dvd_cb : p ∣ Nat.centralBinom q := hgood t htG p hp (by omega) i hik hp_ni
        have hcb_pos : 1 ≤ (Nat.centralBinom q).factorization p :=
          hp.factorization_pos_of_dvd (Nat.centralBinom_pos q).ne' hp_dvd_cb
        have hcb_eq : (Nat.centralBinom n).factorization p =
            (Nat.centralBinom q).factorization p := by
          rw [hn_eq]
          exact h1 p q i hp h2i_lt
        rw [hcb_eq]
        exact hfac_le1.trans hcb_pos
      · rw [Nat.factorization_eq_zero_of_not_dvd hp_ni]
        exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R4_H2_R6
