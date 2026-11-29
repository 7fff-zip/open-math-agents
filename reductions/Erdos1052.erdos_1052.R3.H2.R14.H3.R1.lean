import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14

/-!
# Reduction Erdos1052.erdos_1052.R3.H2.R14.H3.R1

Step `H3` of `Erdos1052.erdos_1052.R3.H2.R14` asks for a uniform bound on `a = padicValNat 2 n`
over unitary perfect numbers `n` whose largest prime factor `P` divides `1 + r ^ n.factorization r`
for some repeated odd prime factor `r ∈ n.primeFactors` (`r ≠ 2`, `2 ≤ n.factorization r`).

After establishing the self-contained unitary product formula on top of `R3`, we prove four
unconditional structural laws before splitting by the parity of the supplier exponent
`e = n.factorization r` (`Even e` in `H1`, `Odd e` in `H2`):
1. **Strict ordering, lower thresholds, and binary seed (`3 ≤ r < P`, `5 ≤ P`, `1 ≤ a`, `2 ^ a + 1 ∣ n`)**:
   `r ∣ r ^ e` and `P ∣ 1 + r ^ e` forbid `r = P`, forcing `3 ≤ r < P` and `5 ≤ P`. Moreover,
   `(1 + r ^ e) * (1 + P ^ v_P(n)) ∣ 2 * n` contributes `4 ∣ 2 * n`, forcing `1 ≤ a` and
   `2 ^ a + 1 ∣ n`.
2. **Strict `< P`-smoothness of `1 + P ^ v_P(n)`**:
   every prime `q ∣ 1 + P ^ n.factorization P` (`q = 2` included) belongs to `n.primeFactors` and
   satisfies `q < P`.
3. **Even-exponent supplier (`Even (n.factorization r)`, `H1`)**:
   - Writing `e = 2 * m`, `((r : ZMod P) ^ m) ^ 2 = -1` forces `(-1 : ZMod P) ^ ((P - 1) / 2) = 1`
     by Fermat's little theorem, whence `P % 4 = 1`, `2 * P ≤ 1 + r ^ e`, and `(1 + P) % 4 = 2`.
   - Consequently `∀ c, 1 + P ≠ 2 ^ c`, and `1 + P ^ n.factorization P` unconditionally possesses
     an odd prime factor `q ∈ n.primeFactors` with `3 ≤ q < P` (realized by `n = 90 = 2 * 3 ^ 2 * 5`,
     where `r = 3`, `P = 5`, `q = 3`).
4. **Odd-exponent supplier (`Odd (n.factorization r)`, `H2`)**:
   `2 ≤ e` and `Odd e` force `3 ≤ e` and `1 + r ∣ 1 + r ^ e`. Because `1 + r` is even and
   `1 + r ≤ P < 2 * P`, `¬ P ∣ 1 + r`; coprimality of `P` and `1 + r` then forces
   `(1 + r) * P ∣ 1 + r ^ n.factorization r` and `(1 + r) * P ≤ 1 + r ^ n.factorization r`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @Salofe and @Hankyone's
reductions `Erdos1052.erdos_1052.R3` and `Erdos1052.erdos_1052.R3.H2.R14`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1

open scoped BigOperators

private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hn0), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0))
    (fun S hS => ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

private theorem exists_odd_prime_dvd_of_not_pow_two {m : ℕ} (hm0 : m ≠ 0)
    (hnot2 : ∀ c : ℕ, m ≠ 2 ^ c) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  have hne1 : m / 2 ^ padicValNat 2 m ≠ 1 := by
    intro heq1
    have hmul : 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) = m :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    rw [heq1, mul_one] at hmul
    exact hnot2 (padicValNat 2 m) hmul.symm
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hq_dvd
    have hpow : 2 ^ (padicValNat 2 m + 1) ∣ m := by
      refine ⟨k, ?_⟩
      have hmul : m = 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) :=
        (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      rw [hk] at hmul
      calc m = 2 ^ padicValNat 2 m * (2 * k) := hmul
        _ = 2 ^ (padicValNat 2 m + 1) * k := by ring
    have hle := (padicValNat_dvd_iff_le hm0).mp hpow
    omega
  exact ⟨q, hq_pr, hq_ne2, hq_dvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)⟩

private theorem supplier_base_laws {n P r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ P)
    (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hre : 2 ≤ n.factorization r)
    (hrd : P ∣ 1 + r ^ n.factorization r) :
    let a := padicValNat 2 n
    3 ≤ r ∧ r < P ∧ 5 ≤ P ∧ 1 ≤ a ∧ 2 ^ a + 1 ∣ n ∧
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hr3 : 3 ≤ r := by have := hr_pr.two_le; omega
  have hr_le_P : r ≤ P := hmax r hr
  have hr_ne_P : r ≠ P := by
    rintro rfl
    have hrpow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    exact hr_pr.not_dvd_one ((Nat.dvd_add_iff_left hrpow).mpr hrd)
  have hr_lt_P : r < P := by omega
  have hP5 : 5 ≤ P := by
    have hP4 : 4 ≤ P := by omega
    by_cases hP_eq4 : P = 4
    · subst P
      exact absurd hP_pr (by decide)
    · omega
  have hP2 : P ≠ 2 := by omega
  have hprod := prod_eq_two_mul hn
  have hsub : ({r, P} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hr
    · rwa [Finset.mem_singleton.mp hx]
  have hfp_rP :
      ∏ x ∈ ({r, P} : Finset ℕ), (1 + x ^ n.factorization x) =
        (1 + r ^ n.factorization r) * (1 + P ^ n.factorization P) :=
    Finset.prod_pair hr_ne_P
  have hpair : (1 + r ^ n.factorization r) * (1 + P ^ n.factorization P) ∣ 2 * n := by
    rw [← hprod, ← hfp_rP]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h2_r : 2 ∣ 1 + r ^ n.factorization r := by
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hr_pr.odd_of_ne_two hr2).pow).add_one
  have h2_P : 2 ∣ 1 + P ^ n.factorization P := by
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hP_pr.odd_of_ne_two hP2).pow).add_one
  have h4_2n : 2 * 2 ∣ 2 * n := (mul_dvd_mul h2_r h2_P).trans hpair
  have h2n : 2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4_2n
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha1 : 1 ≤ a := (padicValNat_dvd_iff_le hn0).mp (show 2 ^ 1 ∣ n by simpa using h2n)
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have hdvd_seed_2n : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  have hseed_odd : Odd (2 ^ a + 1) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    have hexp : a = (a - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have hseed_n : 2 ^ a + 1 ∣ n :=
    hseed_odd.coprime_two_right.dvd_of_dvd_mul_left (by simpa [add_comm] using hdvd_seed_2n)
  have hvP1 : 1 ≤ n.factorization P :=
    hP_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hP)
  have hPfac_2n : 1 + P ^ n.factorization P ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hP
  have hsmooth : ∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P →
      q ∈ n.primeFactors ∧ q < P := by
    intro q hq_pr hq_dvd
    by_cases hq2 : q = 2
    · subst q
      exact ⟨h2mem, by omega⟩
    · have hqn : q ∣ n :=
        (hq_pr.odd_of_ne_two hq2).coprime_two_right.dvd_of_dvd_mul_left (hq_dvd.trans hPfac_2n)
      have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hqn, hn0⟩
      have hq_le : q ≤ P := hmax q hq_mem
      have hq_neP : q ≠ P := by
        rintro rfl
        have hPpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
        exact hq_pr.not_dvd_one ((Nat.dvd_add_iff_left hPpow).mpr hq_dvd)
      exact ⟨hq_mem, by omega⟩
  exact ⟨hr3, hr_lt_P, hP5, ha1, hseed_n, hsmooth⟩

private theorem even_supplier_laws {n P r : ℕ} (hn0 : n ≠ 0)
    (hP : P ∈ n.primeFactors) (hP5 : 5 ≤ P) (hr_odd : Odd r)
    (hev : Even (n.factorization r)) (hrd : P ∣ 1 + r ^ n.factorization r)
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) :
    P % 4 = 1 ∧ 2 * P ≤ 1 + r ^ n.factorization r ∧ (∀ c : ℕ, 1 + P ≠ 2 ^ c) ∧
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) := by
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hP2 : P ≠ 2 := by omega
  have : Fact P.Prime := ⟨hP_pr⟩
  obtain ⟨m, hm⟩ := hev
  have hsq_neg1 : ((r : ZMod P) ^ m) ^ 2 = -1 := by
    have hz : ((1 + r ^ n.factorization r : ℕ) : ZMod P) = 0 :=
      (ZMod.natCast_eq_zero_iff _ P).mpr hrd
    push_cast at hz
    rw [hm, ← two_mul, mul_comm 2 m, pow_mul] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hrm_ne0 : (r : ZMod P) ^ m ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by decide)] at hsq_neg1
    have hz1 : ((1 : ℕ) : ZMod P) = 0 := by push_cast; linear_combination hsq_neg1
    exact hP_pr.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 P).mp hz1)
  have hferm : (-1 : ZMod P) ^ ((P - 1) / 2) = 1 := by
    calc (-1 : ZMod P) ^ ((P - 1) / 2)
        = (((r : ZMod P) ^ m) ^ 2) ^ ((P - 1) / 2) := by rw [hsq_neg1]
      _ = ((r : ZMod P) ^ m) ^ (P - 1) := by
          rw [← pow_mul]
          obtain ⟨k, hk⟩ := hP_pr.odd_of_ne_two hP2
          congr 1
          omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one hrm_ne0
  have hev_half : Even ((P - 1) / 2) := by
    rcases Nat.even_or_odd ((P - 1) / 2) with he | ho
    · exact he
    · exfalso
      rw [ho.neg_one_pow] at hferm
      have hz2 : ((2 : ℕ) : ZMod P) = 0 := by push_cast; linear_combination -hferm
      exact hP2 ((Nat.prime_dvd_prime_iff_eq hP_pr Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 P).mp hz2))
  have hP_mod4 : P % 4 = 1 := by
    obtain ⟨k, hk⟩ := hP_pr.odd_of_ne_two hP2
    obtain ⟨u, hu⟩ := hev_half
    omega
  have h2_r : 2 ∣ 1 + r ^ n.factorization r := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hr_odd.pow).add_one
  have h2P_dvd : 2 * P ∣ 1 + r ^ n.factorization r :=
    (hP_pr.odd_of_ne_two hP2).coprime_two_right.symm.mul_dvd_of_dvd_of_dvd h2_r hrd
  have h2P_le : 2 * P ≤ 1 + r ^ n.factorization r := Nat.le_of_dvd (by positivity) h2P_dvd
  have hnot_mers : ∀ c : ℕ, 1 + P ≠ 2 ^ c := by
    intro c hc
    by_cases hc2 : 2 ≤ c
    · have h4 : 4 ∣ 2 ^ c := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 hc2
      rw [← hc] at h4
      omega
    · interval_cases c <;> omega
  have hvP_pos : 1 ≤ n.factorization P :=
    hP_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hP)
  have hdesc : ∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P := by
    rcases Nat.even_or_odd (n.factorization P) with hevP | hodP
    · have hnot2_pow : ∀ c : ℕ, 1 + P ^ n.factorization P ≠ 2 ^ c := by
        intro c hc
        obtain ⟨u, hu⟩ := hevP
        obtain ⟨t, ht⟩ := hP_pr.odd_of_ne_two hP2
        have hsq4 : ((2 * t + 1) ^ 2) % 4 = 1 := by
          have hring : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
          omega
        have hm4 : (1 + P ^ n.factorization P) % 4 = 2 := by
          rw [hu, ← two_mul, pow_mul, ht, Nat.add_mod, Nat.pow_mod, hsq4, one_pow]
          decide
        have hvP2 : 2 ≤ n.factorization P := by omega
        have hge26 : 26 ≤ 1 + P ^ n.factorization P := by
          have hpow5 : 5 ^ 2 ≤ P ^ n.factorization P :=
            le_trans (Nat.pow_le_pow_left hP5 2) (Nat.pow_le_pow_right (by omega) hvP2)
          omega
        by_cases hc2 : 2 ≤ c
        · have h4 : 4 ∣ 2 ^ c := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 hc2
          rw [← hc] at h4
          omega
        · interval_cases c <;> omega
      obtain ⟨q, hq_pr, hq2, hq_dvd⟩ :=
        exists_odd_prime_dvd_of_not_pow_two (by positivity) hnot2_pow
      obtain ⟨hq_mem, hq_lt⟩ := hsmooth q hq_pr hq_dvd
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
      exact ⟨q, hq_mem, hq3, hq_lt, hq_dvd⟩
    · obtain ⟨q, hq_pr, hq2, hq_dvd1⟩ :=
        exists_odd_prime_dvd_of_not_pow_two (by positivity : 1 + P ≠ 0) hnot_mers
      have h1P_dvd : 1 + P ∣ 1 + P ^ n.factorization P := by
        rw [add_comm 1 P, add_comm 1 (P ^ _)]
        have hd := Odd.nat_add_dvd_pow_add_pow P 1 (n := n.factorization P) hodP
        rwa [one_pow] at hd
      have hq_dvd : q ∣ 1 + P ^ n.factorization P := hq_dvd1.trans h1P_dvd
      obtain ⟨hq_mem, hq_lt⟩ := hsmooth q hq_pr hq_dvd
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
      exact ⟨q, hq_mem, hq3, hq_lt, hq_dvd⟩
  exact ⟨hP_mod4, h2P_le, hnot_mers, hdesc⟩

private theorem odd_supplier_laws {n P r : ℕ}
    (hP_pr : P.Prime) (hP5 : 5 ≤ P) (hr_odd : Odd r) (hr_lt_P : r < P)
    (hre : 2 ≤ n.factorization r) (hod : Odd (n.factorization r))
    (hrd : P ∣ 1 + r ^ n.factorization r) :
    3 ≤ n.factorization r ∧ ¬ P ∣ 1 + r ∧
    (1 + r) * P ∣ 1 + r ^ n.factorization r ∧
    (1 + r) * P ≤ 1 + r ^ n.factorization r := by
  have hre3 : 3 ≤ n.factorization r := by obtain ⟨m, hm⟩ := hod; omega
  have hnot_P_1r : ¬ P ∣ 1 + r := by
    intro hd
    have hle : P ≤ 1 + r := Nat.le_of_dvd (by positivity) hd
    have heq : P = 1 + r := by omega
    obtain ⟨t, ht⟩ := hr_odd
    obtain ⟨u, hu⟩ := hP_pr.odd_of_ne_two (by omega)
    omega
  have h1r_dvd : 1 + r ∣ 1 + r ^ n.factorization r := by
    rw [add_comm 1 r, add_comm 1 (r ^ _)]
    have hd := Odd.nat_add_dvd_pow_add_pow r 1 (n := n.factorization r) hod
    rwa [one_pow] at hd
  have hcop : Nat.Coprime (1 + r) P :=
    (hP_pr.coprime_iff_not_dvd.mpr hnot_P_1r).symm
  have hprod_dvd : (1 + r) * P ∣ 1 + r ^ n.factorization r :=
    hcop.mul_dvd_of_dvd_of_dvd h1r_dvd hrd
  exact ⟨hre3, hnot_P_1r, hprod_dvd, Nat.le_of_dvd (by positivity) hprod_dvd⟩

/-- Even-exponent repeated supplier (`Even (v_r(n))`, forcing `P % 4 = 1`, `2 * P ≤ 1 + r ^ v_r(n)`, non-Mersenne `1 + P`, `< P`-smooth `1 + P ^ v_P(n)`, and odd prime descendant `q < P`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → P % 4 = 1 → 2 * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n → (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    a ≤ A₁

/-- Odd-exponent repeated supplier (`Odd (v_r(n))`, forcing `3 ≤ v_r(n)`, `¬ P ∣ 1 + r`, `(1 + r) * P ∣ 1 + r ^ v_r(n)`, and `< P`-smooth `1 + P ^ v_P(n)`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    3 ≤ n.factorization r → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    (1 + r) * P ∣ 1 + r ^ n.factorization r → (1 + r) * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    a ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H3 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max A₁ A₂, fun n P r hn hP hmax hr hr2 hre hrd => ?_⟩
  obtain ⟨hr3, hr_lt_P, hP5, ha1, hseed, hsmooth⟩ :=
    supplier_base_laws hn hP hmax hr hr2 hre hrd
  have hr_odd : Odd r := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two hr2
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  rcases Nat.even_or_odd (n.factorization r) with hev | hod
  · obtain ⟨hP4, h2Ple, hnot_mers, hdesc⟩ :=
      even_supplier_laws hn.2.ne' hP hP5 hr_odd hev hrd hsmooth
    exact (hA₁ n P r hn hP hP5 hmax hr hr3 hr_lt_P hre hev hrd hP4 h2Ple ha1 hseed
      hnot_mers hsmooth hdesc).trans (le_max_left _ _)
  · obtain ⟨hre3, hnotP1r, hmul_dvd, hmul_le⟩ :=
      odd_supplier_laws hP_pr hP5 hr_odd hr_lt_P hre hod hrd
    exact (hA₂ n P r hn hP hP5 hmax hr hr3 hr_lt_P hre3 hod hrd hnotP1r hmul_dvd hmul_le
      ha1 hseed hsmooth).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1
