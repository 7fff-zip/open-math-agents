import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1

open Finset

namespace OMA.Helpers

private lemma geom_quarter_le (n : ℕ) :
    ∑ i ∈ range n, ((1 / 4 : ℚ) ^ i) ≤ 4 / 3 := by
  have h : ∑ i ∈ range n, ((1 / 4 : ℚ) ^ i) = (4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ n) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hnn : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ n := by positivity
  linarith

private lemma prod_one_add_mul_one_sub_sum_le (T : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ q ∈ T, 0 ≤ x q) (hsum : ∑ q ∈ T, x q ≤ 1) :
    (1 - ∑ q ∈ T, x q) * ∏ q ∈ T, (1 + x q) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have hxs : ∀ q ∈ s, 0 ≤ x q := fun q hq => hx q (mem_insert_of_mem hq)
    rw [sum_insert ha] at hsum ⊢
    rw [prod_insert ha]
    have hs_nonneg : 0 ≤ ∑ q ∈ s, x q := sum_nonneg hxs
    have hs_le : ∑ q ∈ s, x q ≤ 1 := by linarith
    have ih' := ih hxs hs_le
    have hprod_nn : 0 ≤ ∏ q ∈ s, (1 + x q) := prod_nonneg (fun q hq => by linarith [hxs q hq])
    have hstep : (1 - (x a + ∑ q ∈ s, x q)) * (1 + x a) ≤ 1 - ∑ q ∈ s, x q := by
      nlinarith
    calc (1 - (x a + ∑ q ∈ s, x q)) * ((1 + x a) * ∏ q ∈ s, (1 + x q))
        = ((1 - (x a + ∑ q ∈ s, x q)) * (1 + x a)) * ∏ q ∈ s, (1 + x q) := by ring
      _ ≤ (1 - ∑ q ∈ s, x q) * ∏ q ∈ s, (1 + x q) :=
          mul_le_mul_of_nonneg_right hstep hprod_nn
      _ ≤ 1 := ih'

private lemma pow_two_add_one_dvd_of_mod32 {a : ℕ} (ha : a % 32 = 16) :
    65537 ∣ 2 ^ a + 1 := by
  have hk : a = 16 * (2 * (a / 32) + 1) := by omega
  rw [hk, pow_mul]
  have hodd : Odd (2 * (a / 32) + 1) := ⟨a / 32, rfl⟩
  have h := hodd.nat_add_dvd_pow_add_pow (2 ^ 16) 1
  simpa using h

private lemma prime_dvd_finset_prod_eq {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ ∏ q ∈ P, q) : r ∈ P := by
  obtain ⟨q, hqP, hq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd
  have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr (hP q hqP)).mp hq
  exact heq ▸ hqP

private lemma factorization_prod_prime_of_not_mem {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p : ℕ} (hp : p.Prime) (hpT : p ∉ T) : (∏ s ∈ T, s).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  exact hpT (prime_dvd_finset_prod_eq hT hp hd)

private lemma factorization_prod_prime_of_mem {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime)
    {p : ℕ} (hpT : p ∈ T) : (∏ s ∈ T, s).factorization p = 1 := by
  classical
  have hp : p.Prime := hT p hpT
  rw [← Finset.mul_prod_erase T (fun s => s) hpT]
  have hne : (∏ s ∈ T.erase p, s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun s hs => (hT s (Finset.mem_of_mem_erase hs)).ne_zero)
  rw [Nat.factorization_mul hp.ne_zero hne, Finsupp.add_apply, hp.factorization_self]
  have h0 : (∏ s ∈ T.erase p, s).factorization p = 0 :=
    factorization_prod_prime_of_not_mem (fun s hs => hT s (Finset.mem_of_mem_erase hs)) hp
      (Finset.notMem_erase p T)
  omega

private lemma mersenne_ge_31_form {q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q)
    (hfee : ordCompl[2] (q + 1) = 1) :
    ∃ j : ℕ, q + 1 = 2 ^ (2 * j + 5) := by
  set e := (q + 1).factorization 2
  have hpow : 2 ^ e = q + 1 := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [hfee, mul_one] at h
    exact h
  have he_ge4 : 4 ≤ e := by
    by_contra hlt
    push_neg at hlt
    have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have he_ne4 : e ≠ 4 := by
    intro h4
    rw [h4] at hpow
    have hq15 : q = 15 := by omega
    rw [hq15] at hq
    exact absurd hq (by decide)
  have he_ge5 : 5 ≤ e := by omega
  have he_odd : e % 2 = 1 := by
    by_contra hne
    have heven : e = 2 * (e / 2) := by omega
    have hmod : 2 ^ e % 3 = 1 := by
      rw [heven, pow_mul, Nat.pow_mod]
      norm_num
    have hd3 : 3 ∣ q := by omega
    have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd3).symm
    omega
  refine ⟨(e - 5) / 2, ?_⟩
  have he_eq : 2 * ((e - 5) / 2) + 5 = e := by omega
  rw [he_eq, hpow]

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro a S b u ha hp hE
  have ha16 : 16 ≤ a := by omega
  have ha0 : 0 < a := by omega
  obtain ⟨hps, hnot3139, hbal⟩ := Core42255027.balance_of_test ha0 hp hE
  let F : Finset ℕ := {5, 19, 23, 137, 151, 547, 4831, 9661}
  have hFsub : F ⊆ S := Core3139Seed.block_subset (fun p h => (hps p h).1) hbal
  let P : Finset ℕ := S \ F
  have hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q) :=
    Core3139Seed.nat_balance hbal hFsub
  have hPprime : ∀ q ∈ P, q.Prime := fun q hq => (hps q (Finset.sdiff_subset hq)).1
  -- Force G = {7, 11, 83, 331, 65537} into P
  have force_P : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ 1565001 →
      r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) → r ∈ P := by
    intro r hr hr2 hrc hd
    rw [hnat] at hd
    rcases hr.dvd_mul.mp hd with hleft | hprod
    · rcases hr.dvd_mul.mp hleft with hpow2 | hcore
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow2)) hr2
      · exact absurd hcore hrc
    · exact OMA.Helpers.prime_dvd_finset_prod_eq hPprime hr hprod
  have h65537 : 65537 ∈ P := force_P 65537 (by norm_num) (by decide) (by norm_num)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (OMA.Helpers.pow_two_add_one_dvd_of_mod32 ha) _) _)
  have h11 : 11 ∈ P := force_P 11 (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_right (dvd_trans (⟨5958, by norm_num⟩ : 11 ∣ 65537 + 1) (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) h65537)) _)
  have h331 : 331 ∈ P := force_P 331 (by norm_num) (by decide) (by norm_num)
    (dvd_mul_of_dvd_right (dvd_trans (⟨198, by norm_num⟩ : 331 ∣ 65537 + 1) (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) h65537)) _)
  have h83 : 83 ∈ P := force_P 83 (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_right (dvd_trans (⟨4, by norm_num⟩ : 83 ∣ 331 + 1) (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) h331)) _)
  have h7 : 7 ∈ P := force_P 7 (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_right (dvd_trans (⟨12, by norm_num⟩ : 7 ∣ 83 + 1) (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) h83)) _)
  let G : Finset ℕ := {7, 11, 83, 331, 65537}
  have hGsub : G ⊆ P := by
    simp [G, Finset.insert_subset_iff, h7, h11, h83, h331, h65537]
  let T : Finset ℕ := P \ G
  -- Cancel G from hnat
  have hG_num : ∏ q ∈ G, (q + 1) = 175461479424 := by
    simp only [G]
    norm_num
  have hG_den : ∏ q ∈ G, q = 138638346077 := by
    simp only [G]
    norm_num
  have hbalT : (2 ^ a + 1) * 2 ^ 31 * (∏ q ∈ T, (q + 1)) =
      2 ^ (a + 1) * 1266240377 * (∏ q ∈ T, q) := by
    rw [← Finset.prod_sdiff (f := fun q : ℕ => q + 1) hGsub,
        ← Finset.prod_sdiff (f := fun q : ℕ => q) hGsub, hG_num, hG_den] at hnat
    change (2 ^ a + 1) * 2 ^ 21 * ((∏ q ∈ T, (q + 1)) * 175461479424) =
      2 ^ (a + 1) * 1565001 * ((∏ q ∈ T, q) * 138638346077) at hnat
    nlinarith only [hnat]
  -- Extract 65537 * m = 2^a + 1 to get exact divisibility with budget 139^2
  obtain ⟨m, hm⟩ := OMA.Helpers.pow_two_add_one_dvd_of_mod32 ha
  have hbalT_m : m * 2 ^ 30 * (∏ q ∈ T, (q + 1)) = 2 ^ a * 139 ^ 2 * (∏ q ∈ T, q) := by
    have h1 : (65537 * m) * 2 ^ 31 * (∏ q ∈ T, (q + 1)) =
        (2 * 2 ^ a) * (65537 * 139 ^ 2) * (∏ q ∈ T, q) := by
      rw [← hm, ← pow_succ']
      simpa only [show (65537 * 139 ^ 2 : ℕ) = 1266240377 by decide] using hbalT
    nlinarith only [h1]
  -- Basic facts about primes in T
  have hT_sub_S : T ⊆ S := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => (hps q (hT_sub_S hq)).1
  have hT_ne2 : ∀ q ∈ T, q ≠ 2 := fun q hq => (hps q (hT_sub_S hq)).2
  have hT_ne3 : ∀ q ∈ T, q ≠ 3 := fun q hq => by
    have h := hnot3139 q (hT_sub_S hq)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h.1
  have hT_ne139 : ∀ q ∈ T, q ≠ 139 := fun q hq => by
    have h := hnot3139 q (hT_sub_S hq)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h.2
  have hT_ge13 : ∀ q ∈ T, 13 ≤ q := by
    intro q hq
    have hqP : q ∈ P := Finset.sdiff_subset hq
    have hqnotF : q ∉ F := (Finset.mem_sdiff.mp hqP).2
    have hqnotG : q ∉ G := (Finset.mem_sdiff.mp hq).2
    have hqp := hT_prime q hq
    have hq2 := hT_ne2 q hq
    have hq3 := hT_ne3 q hq
    have h5 : q ≠ 5 := fun e => hqnotF (e ▸ by decide)
    have h7' : q ≠ 7 := fun e => hqnotG (e ▸ by decide)
    have h11' : q ≠ 11 := fun e => hqnotG (e ▸ by decide)
    by_contra hlt
    push_neg at hlt
    interval_cases q <;> first | omega | norm_num at hqp
  -- Lower bound on ∏_{q ∈ T} (1 + 1/q) from hbalT
  have hprod_lb : (19321 / 16384 : ℚ) ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ)) := by
    have hq_pos : ∀ q ∈ T, (0 : ℚ) < (q : ℚ) := fun q hq => by
      exact_mod_cast (hT_prime q hq).pos
    have hprod_eq : (∏ q ∈ T, (1 + 1 / (q : ℚ))) =
        (∏ q ∈ T, ((q : ℚ) + 1)) / (∏ q ∈ T, (q : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hqne : (q : ℚ) ≠ 0 := (hq_pos q hq).ne'
      field_simp
    rw [hprod_eq]
    have hbalQ : (((2 : ℚ) ^ a + 1) * (2 : ℚ) ^ 31) * (∏ q ∈ T, ((q : ℚ) + 1)) =
        ((2 : ℚ) ^ (a + 1) * 1266240377) * (∏ q ∈ T, (q : ℚ)) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) hbalT
      push_cast at h
      exact h
    have hden_pos : (0 : ℚ) < ∏ q ∈ T, (q : ℚ) := Finset.prod_pos hq_pos
    have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hratio : (∏ q ∈ T, ((q : ℚ) + 1)) / (∏ q ∈ T, (q : ℚ)) =
        ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) * (1266240377 / (2 : ℚ) ^ 30) := by
      rw [div_eq_iff hden_pos.ne']
      have hne : ((2 : ℚ) ^ a + 1) * (2 : ℚ) ^ 31 ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      calc (((2 : ℚ) ^ a + 1) * (2 : ℚ) ^ 31) * (∏ q ∈ T, ((q : ℚ) + 1))
          = ((2 : ℚ) ^ (a + 1) * 1266240377) * (∏ q ∈ T, (q : ℚ)) := hbalQ
        _ = (((2 : ℚ) ^ a + 1) * (2 : ℚ) ^ 31) *
            (((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) * (1266240377 / (2 : ℚ) ^ 30) *
              (∏ q ∈ T, (q : ℚ))) := by
            rw [pow_succ']
            field_simp
    rw [hratio]
    have h2a_ge : (65536 : ℚ) ≤ (2 : ℚ) ^ a := by
      have hnat2 : 2 ^ 16 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha16
      exact_mod_cast hnat2
    have hfrac : (65536 / 65537 : ℚ) ≤ (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    calc (19321 / 16384 : ℚ)
        = (65536 / 65537 : ℚ) * (1266240377 / (2 : ℚ) ^ 30) := by norm_num
      _ ≤ ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) * (1266240377 / (2 : ℚ) ^ 30) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
  -- Odd-part capacity: ∏_{q ∈ T} ordCompl[2](q+1) ∣ 139^2 * ∏_{q ∈ T} q
  let fee : ℕ → ℕ := fun q => ordCompl[2] (q + 1)
  have hfee_dvd : (∏ q ∈ T, fee q) ∣ 139 ^ 2 * (∏ q ∈ T, q) := by
    have h1 : (∏ q ∈ T, fee q) ∣ ∏ q ∈ T, (q + 1) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordCompl_dvd (q + 1) 2)
    have h2 : (∏ q ∈ T, (q + 1)) ∣ 2 ^ a * (139 ^ 2 * (∏ q ∈ T, q)) := by
      refine ⟨m * 2 ^ 30, ?_⟩
      linarith only [hbalT_m]
    have hcop : Nat.Coprime (∏ q ∈ T, fee q) (2 ^ a) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.prod_left
      intro q _
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q))
    exact hcop.dvd_of_dvd_mul_left (h1.trans h2)
  -- Split T into T_M (fee q = 1, Mersenne primes) and T_N (fee q ≠ 1)
  let TM : Finset ℕ := T.filter (fun q => fee q = 1)
  let TN : Finset ℕ := T.filter (fun q => fee q ≠ 1)
  -- Bound ∑_{q ∈ TM} 1/q ≤ 4/93
  have hTM_sum : ∑ q ∈ TM, (1 / (q : ℚ)) ≤ 4 / 93 := by
    let jfn : ℕ → ℕ := fun q => ((q + 1).factorization 2 - 5) / 2
    have hTM_spec : ∀ q ∈ TM, q + 1 = 2 ^ (2 * jfn q + 5) := by
      intro q hq
      have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
      have hqf : fee q = 1 := (Finset.mem_filter.mp hq).2
      obtain ⟨j, hj⟩ := OMA.Helpers.mersenne_ge_31_form (hT_prime q hqT) (hT_ge13 q hqT) hqf
      have he : (q + 1).factorization 2 = 2 * j + 5 := by
        rw [hj, Nat.Prime.factorization_pow Nat.prime_two]
        simp
      have hj_eq : jfn q = j := by
        dsimp [jfn]
        omega
      rw [hj_eq, hj]
    have hj_inj : Set.InjOn jfn (TM : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := hTM_spec q₁ hq₁
      have h2 := hTM_spec q₂ hq₂
      rw [heq] at h1
      omega
    have hterm : ∀ q ∈ TM, (1 / (q : ℚ)) ≤ (1 / 31 : ℚ) * (1 / 4 : ℚ) ^ jfn q := by
      intro q hq
      have h1 := hTM_spec q hq
      have hq_ge : 31 * 4 ^ jfn q ≤ q := by
        have hpow : 2 ^ (2 * jfn q + 5) = 32 * 4 ^ jfn q := by
          rw [pow_add, pow_mul]
          norm_num
          ring
        have h4pos : 1 ≤ 4 ^ jfn q := Nat.one_le_pow _ _ (by decide)
        omega
      have hq_ge_q : (31 : ℚ) * (4 : ℚ) ^ jfn q ≤ (q : ℚ) := by exact_mod_cast hq_ge
      have hpos : (0 : ℚ) < (31 : ℚ) * (4 : ℚ) ^ jfn q := by positivity
      calc (1 / (q : ℚ))
          ≤ 1 / ((31 : ℚ) * (4 : ℚ) ^ jfn q) := one_div_le_one_div_of_le hpos hq_ge_q
        _ = (1 / 31 : ℚ) * (1 / 4 : ℚ) ^ jfn q := by
            rw [one_div_pow]
            ring
    let J : Finset ℕ := TM.image jfn
    set M := J.sup id + 1
    have hJ_sub : J ⊆ range M := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc ∑ q ∈ TM, (1 / (q : ℚ))
        ≤ ∑ q ∈ TM, (1 / 31 : ℚ) * (1 / 4 : ℚ) ^ jfn q := Finset.sum_le_sum hterm
      _ = ∑ k ∈ J, (1 / 31 : ℚ) * (1 / 4 : ℚ) ^ k :=
          (Finset.sum_image (f := fun k : ℕ => (1 / 31 : ℚ) * (1 / 4 : ℚ) ^ k)
            (fun a ha b hb h => hj_inj ha hb h)).symm
      _ ≤ ∑ k ∈ range M, (1 / 31 : ℚ) * (1 / 4 : ℚ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ_sub (fun _ _ _ => by positivity)
      _ = (1 / 31 : ℚ) * ∑ k ∈ range M, ((1 / 4 : ℚ) ^ k) := (Finset.mul_sum ..).symm
      _ ≤ (1 / 31 : ℚ) * (4 / 3 : ℚ) :=
          mul_le_mul_of_nonneg_left (OMA.Helpers.geom_quarter_le M) (by positivity)
      _ = 4 / 93 := by norm_num
  -- Bound ∑_{q ∈ TN} 1/q ≤ (13/25) * (2/139 + ∑_{p ∈ T} 1/p)
  have hTN_sum : ∑ q ∈ TN, (1 / (q : ℚ)) ≤
      (13 / 25 : ℚ) * (2 / 139 + ∑ p ∈ T, (1 / (p : ℚ))) := by
    let rfn : ℕ → ℕ := fun q => (fee q).minFac
    have hr_prime : ∀ q ∈ TN, (rfn q).Prime := fun q hq =>
      Nat.minFac_prime (Finset.mem_filter.mp hq).2
    have hr_dvd_fee : ∀ q ∈ TN, rfn q ∣ fee q := fun q _ => Nat.minFac_dvd (fee q)
    have hr_ne2 : ∀ q ∈ TN, rfn q ≠ 2 := by
      intro q hq h2
      have hd2 : 2 ∣ fee q := h2 ▸ hr_dvd_fee q hq
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) hd2
    have hr_mem : ∀ q ∈ TN, rfn q ∈ insert 139 T := by
      intro q hq
      have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
      have hd : rfn q ∣ 139 ^ 2 * ∏ p ∈ T, p :=
        (hr_dvd_fee q hq).trans ((Finset.dvd_prod_of_mem fee hqT).trans hfee_dvd)
      rcases (hr_prime q hq).dvd_mul.mp hd with h139 | hprod
      · have h139p : Nat.Prime 139 := by decide
        have heq : rfn q = 139 :=
          (Nat.prime_dvd_prime_iff_eq (hr_prime q hq) h139p).mp
            ((hr_prime q hq).dvd_of_dvd_pow h139)
        exact heq ▸ Finset.mem_insert_self 139 T
      · exact Finset.mem_insert_of_mem
          (OMA.Helpers.prime_dvd_finset_prod_eq hT_prime (hr_prime q hq) hprod)
    have hr_ge13 : ∀ q ∈ TN, 13 ≤ rfn q := by
      intro q hq
      rcases Finset.mem_insert.mp (hr_mem q hq) with h139 | hT'
      · omega
      · exact hT_ge13 (rfn q) hT'
    have hterm_TN : ∀ q ∈ TN, (1 / (q : ℚ)) ≤ (13 / 25 : ℚ) * (1 / (rfn q : ℚ)) := by
      intro q hq
      have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
      have hd2 : 2 ∣ q + 1 := by
        have hodd := (hT_prime q hqT).odd_of_ne_two (hT_ne2 q hqT)
        rcases hodd with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      have hdr : rfn q ∣ q + 1 := (hr_dvd_fee q hq).trans (Nat.ordCompl_dvd (q + 1) 2)
      have hcop : Nat.Coprime 2 (rfn q) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h =>
          hr_ne2 q hq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hr_prime q hq)).mp h).symm)
      have h2r_dvd : 2 * rfn q ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd hd2 hdr
      have h2r_le : 2 * rfn q ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) h2r_dvd
      have hr13 := hr_ge13 q hq
      have hnat_ineq : 25 * rfn q ≤ 13 * q := by omega
      have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (hT_prime q hqT).pos
      have hr_pos : (0 : ℚ) < (rfn q : ℚ) := by exact_mod_cast (hr_prime q hq).pos
      have hq_ineq : (25 : ℚ) * (rfn q : ℚ) ≤ 13 * (q : ℚ) := by exact_mod_cast hnat_ineq
      rw [show (13 / 25 : ℚ) * (1 / (rfn q : ℚ)) = 13 / (25 * (rfn q : ℚ)) by ring]
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      linarith
    -- Fiber cardinality bound via factorization of 139^2 * ∏_{s ∈ T} s
    have hfiber_card : ∀ p ∈ insert 139 T,
        (TN.filter (fun q => rfn q = p)).card ≤ (139 ^ 2 * ∏ s ∈ T, s).factorization p := by
      intro p hp
      have hp_prime : p.Prime := by
        rcases Finset.mem_insert.mp hp with rfl | hT'
        · decide
        · exact hT_prime p hT'
      let Fp := TN.filter (fun q => rfn q = p)
      have hpow_dvd : p ^ Fp.card ∣ 139 ^ 2 * ∏ s ∈ T, s := by
        have h1 : p ^ Fp.card = ∏ _q ∈ Fp, p := by simp
        have h2 : (∏ _q ∈ Fp, p) ∣ ∏ q ∈ Fp, fee q :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by
            have hqTN : q ∈ TN := (Finset.mem_filter.mp hq).1
            have hqr : rfn q = p := (Finset.mem_filter.mp hq).2
            exact hqr ▸ hr_dvd_fee q hqTN)
        have hFp_sub_T : Fp ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have h3 : (∏ q ∈ Fp, fee q) ∣ ∏ q ∈ T, fee q := Finset.prod_dvd_prod_of_subset _ _ fee hFp_sub_T
        rw [h1]
        exact h2.trans (h3.trans hfee_dvd)
      have hne_rhs : 139 ^ 2 * ∏ s ∈ T, s ≠ 0 := by
        have hprod_ne : (∏ s ∈ T, s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun s hs => (hT_prime s hs).ne_zero)
        positivity
      exact (hp_prime.pow_dvd_iff_le_factorization hne_rhs).mp hpow_dvd
    have h139_not_T : 139 ∉ T := fun h => hT_ne139 139 h rfl
    have hfac_139 : (139 ^ 2 * ∏ s ∈ T, s).factorization 139 = 2 := by
      have hprod_ne : (∏ s ∈ T, s) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun s hs => (hT_prime s hs).ne_zero)
      rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 139), Finsupp.single_eq_same,
        OMA.Helpers.factorization_prod_prime_of_not_mem hT_prime (by decide) h139_not_T]
    have hfac_T : ∀ p ∈ T, (139 ^ 2 * ∏ s ∈ T, s).factorization p = 1 := by
      intro p hpT
      have hprod_ne : (∏ s ∈ T, s) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun s hs => (hT_prime s hs).ne_zero)
      have h139_fac : (139 ^ 2 : ℕ).factorization p = 0 := by
        rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 139)]
        exact Finsupp.single_eq_of_ne (hT_ne139 p hpT)
      rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, h139_fac,
        OMA.Helpers.factorization_prod_prime_of_mem hT_prime hpT, zero_add]
    have hsum_r : ∑ q ∈ TN, (1 / (rfn q : ℚ)) ≤ 2 / 139 + ∑ p ∈ T, (1 / (p : ℚ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to hr_mem (fun q => (1 / (rfn q : ℚ)))
      rw [← hfib]
      have hrewrite : ∀ p ∈ insert 139 T,
          (∑ q ∈ TN.filter (fun q => rfn q = p), (1 / (rfn q : ℚ))) =
            ((TN.filter (fun q => rfn q = p)).card : ℚ) * (1 / (p : ℚ)) := by
        intro p _
        calc ∑ q ∈ TN.filter (fun q => rfn q = p), (1 / (rfn q : ℚ))
            = ∑ _q ∈ TN.filter (fun q => rfn q = p), (1 / (p : ℚ)) :=
              Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2])
          _ = ((TN.filter (fun q => rfn q = p)).card : ℚ) * (1 / (p : ℚ)) := by
              simp [nsmul_eq_mul]
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_insert h139_not_T]
      have hc139 : ((TN.filter (fun q => rfn q = 139)).card : ℚ) ≤ 2 := by
        have h := hfiber_card 139 (Finset.mem_insert_self 139 T)
        rw [hfac_139] at h
        exact_mod_cast h
      have hcT : ∑ p ∈ T, ((TN.filter (fun q => rfn q = p)).card : ℚ) * (1 / (p : ℚ)) ≤
          ∑ p ∈ T, (1 / (p : ℚ)) := by
        refine Finset.sum_le_sum (fun p hpT => ?_)
        have hc : ((TN.filter (fun q => rfn q = p)).card : ℚ) ≤ 1 := by
          have h := hfiber_card p (Finset.mem_insert_of_mem hpT)
          rw [hfac_T p hpT] at h
          exact_mod_cast h
        calc ((TN.filter (fun q => rfn q = p)).card : ℚ) * (1 / (p : ℚ))
            ≤ 1 * (1 / (p : ℚ)) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 1 / (p : ℚ) := one_mul _
      have h139_term : ((TN.filter (fun q => rfn q = 139)).card : ℚ) * (1 / (139 : ℚ)) ≤ 2 / 139 := by
        linarith
      linarith
    calc ∑ q ∈ TN, (1 / (q : ℚ))
        ≤ ∑ q ∈ TN, (13 / 25 : ℚ) * (1 / (rfn q : ℚ)) := Finset.sum_le_sum hterm_TN
      _ = (13 / 25 : ℚ) * ∑ q ∈ TN, (1 / (rfn q : ℚ)) := (Finset.mul_sum ..).symm
      _ ≤ (13 / 25 : ℚ) * (2 / 139 + ∑ p ∈ T, (1 / (p : ℚ))) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
  -- Combine T = TM ∪ TN to bound ∑_{q ∈ T} 1/q ≤ 1/9
  have hT_sum_eq : (∑ q ∈ TM, (1 / (q : ℚ))) + (∑ q ∈ TN, (1 / (q : ℚ))) =
      ∑ q ∈ T, (1 / (q : ℚ)) :=
    Finset.sum_filter_add_sum_filter_not T (fun q => fee q = 1) (fun q => (1 / (q : ℚ)))
  have hT_sum_le : ∑ q ∈ T, (1 / (q : ℚ)) ≤ 1 / 9 := by
    linarith
  -- Apply pure-ℚ product upper bound: (1 - sum) * ∏ (1 + 1/q) ≤ 1 → ∏ (1 + 1/q) ≤ 9/8
  have hprod_mul := OMA.Helpers.prod_one_add_mul_one_sub_sum_le T (fun q => (1 / (q : ℚ)))
    (fun q _ => by positivity) (by linarith)
  have hprod_nn : (0 : ℚ) ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ)) :=
    Finset.prod_nonneg (fun q _ => by positivity)
  have hprod_ub : (8 / 9 : ℚ) * ∏ q ∈ T, (1 + 1 / (q : ℚ)) ≤ 1 := by
    calc (8 / 9 : ℚ) * ∏ q ∈ T, (1 + 1 / (q : ℚ))
        ≤ (1 - ∑ q ∈ T, (1 / (q : ℚ))) * ∏ q ∈ T, (1 + 1 / (q : ℚ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
      _ ≤ 1 := hprod_mul
  linarith
