import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R5.H3.R2

Step `H3` of `Erdos1052.erdos_1052.R1.H2.R5` bounds `a = padicValNat 2 n` over unitary perfect
numbers `n` whose smallest odd prime factor `p` is repeated (`2 ≤ n.factorization p`).

We prove four unconditional structural laws before splitting along the smallest odd prime
`p = 3` (`H1`), `p = 5` (`H2`), and `7 ≤ p` (`H3`):
1. **Subbarao–Warren positivity & odd seed divisibility (`1 ≤ a`, `2 ^ a + 1 ∣ n`, `p ≤ 2 ^ a + 1`)**:
   using `card_odd_primeFactors_le`, `a = 0` would force `n = p ^ v_p(n)` against
   `1 + p ^ v_p(n) = 2 * p ^ v_p(n)`. Thus `1 ≤ a`, `2 ^ a + 1` is an odd divisor of `n`, and its
   prime factors lie in `n.primeFactors \ {2}`, giving `p ≤ 2 ^ a + 1`.
2. **Repeated `3`-bottom (`p = 3`, `H1`)**:
   - Whenever `Even a`, neither `1 + 2 ^ a` nor `1 + 3 ^ v_3(n)` is divisible by `3`, so `3 ∣ 2 * n`
     forces a supplier `q ∈ n.primeFactors` with `5 ≤ q`, `3 ∣ 1 + q ^ n.factorization q`,
     `q % 3 = 2`, and `Odd (n.factorization q)`.
   - Whenever `n.factorization 3 = 2` (as in `90 = 2 * 3 ^ 2 * 5`), `1 + 3 ^ 2 = 10` forces
     `5 ∈ n.primeFactors`, `¬ 27 ∣ 2 ^ a + 1`, and when both `Odd a` and `Odd (n.factorization 5)`
     hold, `(1 + 2 ^ a) * (1 + 5 ^ v_5(n))` exhausts `3 ^ 2`, forcing `¬ 3 ∣ 1 + r ^ v_r(n)` for
     every `r ∈ n.primeFactors` with `r ≠ 2` and `r ≠ 5`.
3. **Repeated `5`-bottom (`p = 5`, `H2`)**:
   minimality of `5` excludes `3` from `n`, forcing `Even a` (`2 ≤ a`), `¬ 3 ∣ 1 + q ^ v_q(n)` for
   all `q ∈ n.primeFactors`, and hence `Even (n.factorization 5)` (since `Odd v_5` gives
   `6 ∣ 1 + 5 ^ v_5`). Moreover, either `n.factorization 5 = 2` and `13 ∈ n.primeFactors`
   (via `1 + 5 ^ 2 = 26`), or `4 ≤ n.factorization 5`.
4. **Higher repeated bottom (`7 ≤ p`, `H3`)**:
   minimality of `p ≥ 7` excludes both `3` and `5` from `n`, forcing `4 ∣ a`, `4 ≤ a`,
   `{3, 5}`-free unitary factors `¬ 3 ∣ 1 + q ^ v_q(n) ∧ ¬ 5 ∣ 1 + q ^ v_q(n)` across all
   `q ∈ n.primeFactors`, and `Even (n.factorization p)` whenever `p % 3 = 2` or `p % 5 = 4`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @Hankyone and
@adammcarter's reductions `Erdos1052.erdos_1052.R1` and `Erdos1052.erdos_1052.R1.H2.R5`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2

open scoped BigOperators

private theorem two_val_pos_and_seed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) :
    1 ≤ padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n ∧ p ≤ 2 ^ padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
  have ha1 : 1 ≤ padicValNat 2 n := by
    by_contra! ha0
    have ha_eq0 : padicValNat 2 n = 0 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hno2 : 2 ∉ n.primeFactors := by
      intro h2mem
      have h2d : 2 ^ 1 ∣ n := by simpa using Nat.dvd_of_mem_primeFactors h2mem
      have hle := (padicValNat_dvd_iff_le hn0).mp h2d
      omega
    have hfilt : n.primeFactors.filter (fun q => q ≠ 2) = n.primeFactors :=
      Finset.filter_true_of_mem (fun q hq => fun hq2 => hno2 (hq2 ▸ hq))
    have hcard : n.primeFactors.card ≤ 1 := by
      have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
      rwa [hfilt, ha_eq0] at hc
    have hpf_eq : n.primeFactors = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hp, fun q hq => Finset.card_le_one.mp hcard q hq p hp⟩
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    rw [hpf_eq, Finset.prod_singleton] at hself hprod
    have hv1 : 1 ≤ n.factorization p :=
      hp_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hpow3 : 3 ≤ p ^ n.factorization p := calc
      3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) hv1
    omega
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have hdvd_2n : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  have hseed_odd : Odd (2 ^ padicValNat 2 n + 1) := by
    refine ⟨2 ^ (padicValNat 2 n - 1), ?_⟩
    have hexp : padicValNat 2 n = (padicValNat 2 n - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have hseed_n : 2 ^ padicValNat 2 n + 1 ∣ n :=
    hseed_odd.coprime_two_right.dvd_of_dvd_mul_left (by simpa [add_comm] using hdvd_2n)
  have hseed_ge3 : 3 ≤ 2 ^ padicValNat 2 n + 1 := by
    have h2 : 2 ^ 1 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by decide) ha1
    omega
  obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ padicValNat 2 n + 1 ≠ 1)
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hseed_odd
    obtain ⟨m, hm⟩ := hr_dvd
    omega
  have hr_mem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd.trans hseed_n, hn0⟩
  have hple : p ≤ 2 ^ padicValNat 2 n + 1 :=
    (hmin r hr_mem hr_ne2).trans (Nat.le_of_dvd (by positivity) hr_dvd)
  exact ⟨ha1, hseed_n, hple⟩

private theorem repeated_three_laws {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3mem : 3 ∈ n.primeFactors) (hv3 : 2 ≤ n.factorization 3)
    (ha1 : 1 ≤ padicValNat 2 n) (hseed : 2 ^ padicValNat 2 n + 1 ∣ n) :
    (Even (padicValNat 2 n) →
      ∃ q ∈ n.primeFactors, 5 ≤ q ∧ 3 ∣ 1 + q ^ n.factorization q ∧
        q % 3 = 2 ∧ Odd (n.factorization q)) ∧
    (n.factorization 3 = 2 →
      5 ∈ n.primeFactors ∧ ¬ 27 ∣ 2 ^ padicValNat 2 n + 1 ∧
      (Odd (padicValNat 2 n) → Odd (n.factorization 5) →
        ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → ¬ 3 ∣ 1 + r ^ n.factorization r)) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  refine ⟨fun ha_ev => ?_, fun hv3_eq2 => ?_⟩
  · have h3_2n : 3 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [hprod]
      exact (Nat.dvd_of_mem_primeFactors h3mem).trans (dvd_mul_left n 2)
    obtain ⟨q, hq_mem, h3_q⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3_2n
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      rw [hfac2] at h3_q
      obtain ⟨k, hk⟩ := ha_ev
      have hm : (1 + 2 ^ (k + k)) % 3 = 2 := by
        rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      rw [hk] at h3_q
      omega
    have hq_ne3 : q ≠ 3 := by
      rintro rfl
      have h3pow : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
      exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_left h3pow).mpr h3_q)
    have hq_ne4 : q ≠ 4 := by rintro rfl; exact absurd hq_pr (by decide)
    have hq5 : 5 ≤ q := by have := hq_pr.two_le; omega
    have hq_mod3 : q % 3 = 2 := by
      have hnot3q : ¬ 3 ∣ q := fun hd =>
        hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp hd).symm
      by_contra hne2
      have hm1 : q % 3 = 1 := by omega
      have hpow1 : (1 + q ^ n.factorization q) % 3 = 2 := by
        rw [Nat.add_mod, Nat.pow_mod, hm1, one_pow]
        decide
      omega
    have hq_odd_exp : Odd (n.factorization q) := by
      rcases Nat.even_or_odd (n.factorization q) with hev | hod
      · exfalso
        obtain ⟨m, hm⟩ := hev
        have hsq1 : (q ^ 2) % 3 = 1 := by
          rw [Nat.pow_mod, hq_mod3]
        have hpow1 : (1 + q ^ (m + m)) % 3 = 2 := by
          rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod, hsq1, one_pow]
          decide
        rw [hm] at h3_q
        omega
      · exact hod
    exact ⟨q, hq_mem, hq5, h3_q, hq_mod3, hq_odd_exp⟩
  · have hnot27n : ¬ 27 ∣ n := by
      intro h27
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp (show 3 ^ 3 ∣ n from h27)
      omega
    have hnot27seed : ¬ 27 ∣ 2 ^ a + 1 := fun h27 => hnot27n (h27.trans hseed)
    have h10_2n : 10 ∣ 2 * n := by
      have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h3mem
      rw [hprod, hv3_eq2] at hd
      simpa using hd
    have h5n : 5 ∣ n :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa using h10_2n)
    have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
    refine ⟨h5mem, hnot27seed, fun ha_odd h5_odd r hr hr2 hr5 hd3r => ?_⟩
    have h3_2 : 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hfac2, add_comm]
      have hd := Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) ha_odd
      simpa using hd
    have h3_5 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
      rw [add_comm]
      have hd := Odd.nat_add_dvd_pow_add_pow 5 1 (n := n.factorization 5) h5_odd
      exact (by decide : 3 ∣ 5 + 1).trans (by rwa [one_pow] at hd)
    have hsub : ({2, 5, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h2mem
      · exact h5mem
      · exact hr
    have htriple :
        (1 + 2 ^ n.factorization 2) *
          ((1 + 5 ^ n.factorization 5) * (1 + r ^ n.factorization r)) ∣ 2 * n := by
      rw [← hprod]
      have hnot2_5r : (2 : ℕ) ∉ ({5, r} : Finset ℕ) := by
        simp [hr2.symm]
      have hprod3 :
          ∏ q ∈ ({2, 5, r} : Finset ℕ), (1 + q ^ n.factorization q) =
            (1 + 2 ^ n.factorization 2) *
              ((1 + 5 ^ n.factorization 5) * (1 + r ^ n.factorization r)) := by
        rw [Finset.prod_insert hnot2_5r, Finset.prod_pair hr5.symm]
      rw [← hprod3]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h27_2n : 27 ∣ 2 * n :=
      (show 27 = 3 * (3 * 3) by decide) ▸
        (mul_dvd_mul h3_2 (mul_dvd_mul h3_5 hd3r)).trans htriple
    exact hnot27n ((by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h27_2n)

private theorem repeated_five_laws {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5mem : 5 ∈ n.primeFactors) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → 5 ≤ q)
    (_hv5 : 2 ≤ n.factorization 5) (ha1 : 1 ≤ padicValNat 2 n)
    (hseed : 2 ^ padicValNat 2 n + 1 ∣ n) :
    ¬ 3 ∣ n ∧ Even (padicValNat 2 n) ∧ 2 ≤ padicValNat 2 n ∧
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q) ∧
    Even (n.factorization 5) ∧
    ((n.factorization 5 = 2 ∧ 13 ∈ n.primeFactors) ∨ 4 ≤ n.factorization 5) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hno3n : ¬ 3 ∣ n := by
    intro h3n
    have := hmin 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩) (by decide)
    omega
  have hno3_fac : ∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q := by
    intro q hq hd3
    have hd_2n : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
    exact hno3n ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (hd3.trans hd_2n))
  have ha_ev : Even a := by
    rcases Nat.even_or_odd a with hev | hod
    · exact hev
    · exfalso
      have hd3 : 3 ∣ 2 ^ a + 1 := by
        have hd := Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) hod
        simpa using hd
      exact hno3n (hd3.trans hseed)
  have ha2 : 2 ≤ a := by obtain ⟨k, hk⟩ := ha_ev; omega
  have hv5_ev : Even (n.factorization 5) := by
    rcases Nat.even_or_odd (n.factorization 5) with hev | hod
    · exact hev
    · exfalso
      have hd6 : 5 + 1 ∣ 5 ^ n.factorization 5 + 1 := by
        have hd := Odd.nat_add_dvd_pow_add_pow 5 1 (n := n.factorization 5) hod
        rwa [one_pow] at hd
      exact hno3_fac 5 h5mem ((by decide : 3 ∣ 5 + 1).trans (by simpa [add_comm] using hd6))
  refine ⟨hno3n, ha_ev, ha2, hno3_fac, hv5_ev, ?_⟩
  by_cases hv5_eq2 : n.factorization 5 = 2
  · left
    have h26_2n : 26 ∣ 2 * n := by
      have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h5mem
      rw [hprod, hv5_eq2] at hd
      simpa using hd
    have h13n : 13 ∣ n :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (show 2 * 13 ∣ 2 * n by simpa using h26_2n)
    exact ⟨hv5_eq2, Nat.mem_primeFactors.mpr ⟨by norm_num, h13n, hn0⟩⟩
  · right
    obtain ⟨m, hm⟩ := hv5_ev
    omega

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
  decide

private theorem repeated_ge_seven_laws {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (_hp7 : 7 ≤ p) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q)
    (ha1 : 1 ≤ padicValNat 2 n) (hseed : 2 ^ padicValNat 2 n + 1 ∣ n) :
    ¬ 3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ∣ padicValNat 2 n ∧ 4 ≤ padicValNat 2 n ∧
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) ∧
    ((p % 3 = 2 ∨ p % 5 = 4) → Even (n.factorization p)) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hno3n : ¬ 3 ∣ n := by
    intro h3n
    have := hmin 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩) (by decide)
    omega
  have hno5n : ¬ 5 ∣ n := by
    intro h5n
    have := hmin 5 (Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩) (by decide)
    omega
  have ha_ev : Even a := by
    rcases Nat.even_or_odd a with hev | hod
    · exact hev
    · exfalso
      have hd3 : 3 ∣ 2 ^ a + 1 := by
        have hd := Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) hod
        simpa using hd
      exact hno3n (hd3.trans hseed)
  have h4a : 4 ∣ a := by
    obtain ⟨k, hk⟩ := ha_ev
    by_contra hnot4
    exact hno5n ((seed_five (by omega)).trans hseed)
  have ha4 : 4 ≤ a := by omega
  have hno35_fac : ∀ q ∈ n.primeFactors,
      ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q := by
    intro q hq
    have hd_2n : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
    refine ⟨fun h3 => hno3n ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (h3.trans hd_2n)),
            fun h5 => hno5n ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5.trans hd_2n))⟩
  refine ⟨hno3n, hno5n, h4a, ha4, hno35_fac, fun hmod => ?_⟩
  rcases Nat.even_or_odd (n.factorization p) with hev | hod
  · exact hev
  · exfalso
    have hdiv_p1 : p + 1 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm 1 (p ^ _)]
      have hd := Odd.nat_add_dvd_pow_add_pow p 1 (n := n.factorization p) hod
      rwa [one_pow] at hd
    rcases hmod with hm3 | hm5
    · exact (hno35_fac p hp).1 ((show 3 ∣ p + 1 by omega).trans hdiv_p1)
    · exact (hno35_fac p hp).2 ((show 5 ∣ p + 1 by omega).trans hdiv_p1)

/-- Repeated `3`-bottom (`p = 3`, `2 ≤ v_3(n)`), with odd supplier localization when `Even a` and `5`-cascade / `3`-budget saturation when `v_3(n) = 2`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    3 ∈ n.primeFactors → 2 ≤ n.factorization 3 →
    1 ≤ a → 2 ^ a + 1 ∣ n →
    (Even a → ∃ q ∈ n.primeFactors, 5 ≤ q ∧ 3 ∣ 1 + q ^ n.factorization q ∧
      q % 3 = 2 ∧ Odd (n.factorization q)) →
    (n.factorization 3 = 2 →
      5 ∈ n.primeFactors ∧ ¬ 27 ∣ 2 ^ a + 1 ∧
      (Odd a → Odd (n.factorization 5) →
        ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → ¬ 3 ∣ 1 + r ^ n.factorization r)) →
    a ≤ A₁

/-- Repeated `5`-bottom (`p = 5`, `¬ 3 ∣ n`), forcing `Even a`, `2 ≤ a`, `Even (v_5(n))`, and either `(v_5(n) = 2 ∧ 13 ∈ n.primeFactors)` or `4 ≤ v_5(n)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    5 ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≠ 2 → 5 ≤ q) →
    2 ≤ n.factorization 5 → Even (n.factorization 5) →
    ((n.factorization 5 = 2 ∧ 13 ∈ n.primeFactors) ∨ 4 ≤ n.factorization 5) →
    ¬ 3 ∣ n → (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q) →
    Even a → 2 ≤ a → 2 ^ a + 1 ∣ n →
    a ≤ A₂

/-- Higher repeated bottom (`7 ≤ p`, `2 ≤ v_p(n)`), forcing `¬ 3 ∣ n`, `¬ 5 ∣ n`, `4 ∣ a`, `4 ≤ a`, `p ≤ 2 ^ a + 1`, `{3, 5}`-free unitary factors, and `Even (v_p(n))` when `p % 3 = 2 ∨ p % 5 = 4`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    p ∈ n.primeFactors → 7 ≤ p → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    2 ≤ n.factorization p → ((p % 3 = 2 ∨ p % 5 = 4) → Even (n.factorization p)) →
    ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    4 ∣ a → 4 ≤ a → 2 ^ a + 1 ∣ n → p ≤ 2 ^ a + 1 →
    a ≤ A₃

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H3 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  refine ⟨max (max A₁ A₂) A₃, fun n p hn hp hp2 hmin hvp => ?_⟩
  obtain ⟨ha1, hseed, hple⟩ := two_val_pos_and_seed hn hp hp2 hmin
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨hev_sup, hv3_eq2⟩ := repeated_three_laws hn hp hvp ha1 hseed
    exact (hA₁ n hn hp hvp ha1 hseed hev_sup hv3_eq2).trans
      ((le_max_left A₁ A₂).trans (le_max_left _ _))
  · by_cases hp5 : p = 5
    · subst p
      obtain ⟨hno3, ha_ev, ha2, hno3_fac, hv5_ev, hv5_cases⟩ :=
        repeated_five_laws hn hp hmin hvp ha1 hseed
      exact (hA₂ n hn hp hmin hvp hv5_ev hv5_cases hno3 hno3_fac ha_ev ha2 hseed).trans
        ((le_max_right A₁ A₂).trans (le_max_left _ _))
    · have hp_ne4 : p ≠ 4 := by rintro rfl; exact absurd hp_pr (by decide)
      have hp_ne6 : p ≠ 6 := by rintro rfl; exact absurd hp_pr (by decide)
      have hp7 : 7 ≤ p := by have := hp_pr.two_le; omega
      obtain ⟨hno3, hno5, h4a, ha4, hno35, hpev⟩ :=
        repeated_ge_seven_laws hn hp hp7 hmin ha1 hseed
      exact (hA₃ n p hn hp hp7 hmin hvp hpev hno3 hno5 hno35 h4a ha4 hseed hple).trans
        (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2
