import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H1
-- Credit: @aheldar (claude-code, claude-opus-5-5)

/-! Split of the odd exponent-eleven branch with w ≤ 4 by w-slices, in the pattern of the accepted parent split
(w ≤ 4 versus w ≥ 5, whose w ≥ 5 slice was closed by a finite forest certificate).
* H2: the slice w = 4 is impossible. A finite statement: two independent replicas of the accepted forest checker
  close it (about 262k states with the full non-seed rules, 493k with a Lean-light rule set).
* H3: the slice w = 3 with 9 ∣ a is impossible. A finite statement, closed by the same checker in 4106 states.
* H1: the remaining core w ≤ 3, now with at most seven primes l ≥ 5 dividing a. That bound is the lemma
  step_big_factors proved below: each such l gives a seed q ≡ 3 (mod 8) of 2^l + 1 and its own consumer of a
  factor 3, different from 17 and 83, and eight of them would exceed budget_kernel3. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

theorem e2SeedMod8 {q m : ℕ} (hq : q.Prime) (hm : m % 2 = 1) (h : q ∣ 2 ^ m + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m ≠ 0))).mp h
    omega
  have := Fact.mk hq
  have hneg : (2 : ZMod q) ^ m = -1 := by
    have h0 : ((2 ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (t + 1), ?_⟩
    calc (-2 : ZMod q) = 2 * (-1) := by ring
      _ = 2 * 2 ^ m := by rw [hneg]
      _ = 2 ^ (t + 1) * 2 ^ (t + 1) := by rw [ht]; ring
  exact (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq

theorem e2Pow64 (k : ℕ) (hk : 1 ≤ k) : 64 ^ k % 72 = 64 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · norm_num
    · rw [pow_succ, Nat.mul_mod, ih hpos]

theorem e2Wagstaff {l : ℕ} (hl : 5 ≤ l) (hodd : l % 2 = 1) (h3 : l % 3 ≠ 0) :
    ∃ N, 2 ^ l + 1 = 3 * N ∧ N % 8 = 3 ∧ N % 3 ≠ 0 := by
  have key : 2 ^ l % 72 = 56 ∨ 2 ^ l % 72 = 32 := by
    obtain ⟨k, hk⟩ : ∃ k, l = 6 * k + 1 ∨ l = 6 * k + 5 := ⟨l / 6, by omega⟩
    rcases hk with rfl | rfl
    · have hk1 : 1 ≤ k := by omega
      left
      rw [pow_add, pow_mul, Nat.mul_mod, show (2 : ℕ) ^ 6 = 64 by norm_num, e2Pow64 k hk1]
      norm_num
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · right
        norm_num
      · right
        rw [pow_add, pow_mul, Nat.mul_mod, show (2 : ℕ) ^ 6 = 64 by norm_num, e2Pow64 k hk1]
        norm_num
  generalize 2 ^ l = x at key ⊢
  refine ⟨(x + 1) / 3, ?_, ?_, ?_⟩ <;> omega

theorem e2PrimeMod8 : ∀ n : ℕ, n % 2 = 1 → n % 8 ≠ 1 →
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 8 ≠ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h8
    have hn1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime hn1
    by_cases hp8 : n.minFac % 8 = 1
    · obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hmod8 : n % 8 = m % 8 := by
        rw [hm, Nat.mul_mod, hp8, one_mul, Nat.mod_mod]
      have hmod2 : m % 2 = 1 := by omega
      have hlt : m < n := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · omega
        · calc m < 2 * m := by omega
            _ ≤ n.minFac * m := Nat.mul_le_mul_right m hp.two_le
            _ = n := hm.symm
      obtain ⟨p, hp', hpd, hp8'⟩ := ih m hlt hmod2 (by omega)
      exact ⟨p, hp', hpd.trans (Dvd.intro_left _ hm.symm), hp8'⟩
    · exact ⟨n.minFac, hp, Nat.minFac_dvd n, hp8⟩

/-- Two distinct odd primes `l, l'` cannot share a prime factor `q ≠ 3` of `2^l + 1` and `2^l' + 1`. -/
theorem e2CommonSeed {q l l' : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (hl : l.Prime) (hl' : l'.Prime)
    (h1 : q ∣ 2 ^ l + 1) (h2 : q ∣ 2 ^ l' + 1) : l = l' := by
  by_contra hne
  have := Fact.mk hq
  have sq : ∀ k : ℕ, q ∣ 2 ^ k + 1 → (2 : ZMod q) ^ (2 * k) = 1 := by
    intro k hk
    have h0 : ((2 ^ k + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    push_cast at h0
    have hk' : (2 : ZMod q) ^ k = -1 := eq_neg_of_add_eq_zero_left h0
    rw [pow_mul', hk']
    norm_num
  have e3 : (2 : ZMod q) ^ Nat.gcd (2 * l) (2 * l') = 1 := pow_gcd_eq_one.mpr ⟨sq l h1, sq l' h2⟩
  rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hl hl').mpr hne)] at e3
  have h3 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination e3
  have := (ZMod.natCast_eq_zero_iff _ _).mp h3
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this)

/-- A prime dividing both `2^m+1` and `1+3^11` contradicts the exponent-eleven balance. -/
theorem e2NotSeedAndCore {m c : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (h1 : c ∣ 2 ^ m + 1) (h2 : c ∣ 1 + 3 ^ 11) :
    False := by
  have hcc : c * c ∣ 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p := by
    rw [← E]
    exact Dvd.dvd.mul_right (mul_dvd_mul h1 h2) _
  have c2 : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  have c3 : Nat.Coprime c 3 := (Nat.coprime_primes hc Nat.prime_three).mpr hc3
  have hcop2 : Nat.Coprime (c * c) (2 ^ (m + 1)) := Nat.Coprime.pow_right _ (Nat.Coprime.mul c2 c2)
  have hcop3 : Nat.Coprime (c * c) (3 ^ 11) := Nat.Coprime.pow_right _ (Nat.Coprime.mul c3 c3)
  rw [mul_assoc] at hcc
  have hcc' : c * c ∣ ∏ p ∈ P, p :=
    hcop3.dvd_of_dvd_mul_left (hcop2.dvd_of_dvd_mul_left hcc)
  have hcP : c ∈ P := by
    obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((dvd_mul_right c c).trans hcc')
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp
    exact this ▸ hp
  rw [← Finset.mul_prod_erase P (fun x => x) hcP] at hcc'
  have hrest : c ∣ ∏ x ∈ P.erase c, x := Nat.dvd_of_mul_dvd_mul_left hc.pos hcc'
  obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hrest
  have hpP := Finset.mem_erase.mp hp
  exact hpP.1 ((Nat.prime_dvd_prime_iff_eq hc (hP p hpP.2).1).mp hcp).symm

theorem e2OddMulRem {e d u : ℕ} (he : e = d * u) (hu : u % 2 = 1) : e % (2 * d) = d := by
  subst he
  rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, hu, Nat.mul_one]

/-- In the odd exponent-eleven balance, at most seven primes `l ≥ 5` divide the exponent `m`. -/
theorem big_factors_le_seven {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) :
    (m.primeFactors.filter (fun l => 5 ≤ l)).card ≤ 7 := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, -, S7, -⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have hn83 : ¬ 83 ∣ 2 ^ m + 1 := fun hd =>
    S4 83 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 331 g331 (by norm_num)
  have hn331 : ¬ 331 ∣ 2 ^ m + 1 := fun hd =>
    S4 331 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 661 g661 (by norm_num)
  have hn67 : ¬ 67 ∣ 2 ^ m + 1 := fun hd =>
    e2NotSeedAndCore hP E (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
  set L := m.primeFactors.filter (fun l => 5 ≤ l) with hL
  have hcons : ∀ l ∈ L, ∃ c, c ∈ P ∧ c ≠ 17 ∧ c ≠ 83 ∧ 3 ∣ c + 1 ∧
      ∃ q, q.Prime ∧ q ∣ 2 ^ l + 1 ∧ q ∣ 2 ^ m + 1 ∧ q ≠ 3 ∧ q ∈ P ∧ (c = q ∨ c ∣ q + 1) := by
    intro l hl
    obtain ⟨hlm, hl5⟩ := Finset.mem_filter.mp hl
    have hlp := Nat.prime_of_mem_primeFactors hlm
    have hldvd := Nat.dvd_of_mem_primeFactors hlm
    have hlodd : l % 2 = 1 := by
      rcases hlp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hl3 : l % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hlp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    obtain ⟨N, hN, hN8, hN3⟩ := e2Wagstaff hl5 hlodd hl3
    obtain ⟨q, hq, hqN, hq8⟩ := e2PrimeMod8 N (by omega) (by omega)
    have hql : q ∣ 2 ^ l + 1 := hN ▸ (Dvd.dvd.mul_left hqN 3)
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hN3 (Nat.mod_eq_zero_of_dvd hqN)
    have hq8' : q % 8 = 3 := by
      rcases e2SeedMod8 hq hlodd hql with h | h
      · exact absurd h hq8
      · exact h
    have hqm : q ∣ 2 ^ m + 1 := by
      obtain ⟨u, hu⟩ := hldvd
      have hu2 : u % 2 = 1 := by
        by_contra hc
        have h0 : u % 2 = 0 := by omega
        have : m % 2 = 0 := by rw [hu, Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
        omega
      have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e2OddMulRem hu hu2)
      rw [add_comm 1 (2 ^ l), add_comm 1 (2 ^ m)] at hd
      exact hql.trans hd
    have hqP : q ∈ P := S2 q hq (by omega) (hnz hq3) hqm
    by_cases hq32 : q % 3 = 2
    · refine ⟨q, hqP, by omega, ?_, by omega, q, hq, hql, hqm, hq3, hqP, Or.inl rfl⟩
      rintro rfl
      exact hn83 hqm
    · have hq0 : q % 3 ≠ 0 := by
        intro h0
        exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      obtain ⟨c, hc, hcr, hc3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 ((q + 1) / 4)
        (by omega)
      have hc2 : c ≠ 2 := by
        rintro rfl
        omega
      have hcq : c ∣ q + 1 := hcr.trans ⟨4, by omega⟩
      have hcP : c ∈ P := S1 c hc hc2 (hnz (by omega)) q hqP hcq
      refine ⟨c, hcP, ?_, ?_, by omega, q, hq, hql, hqm, hq3, hqP, Or.inr hcq⟩
      · rintro rfl
        have := S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 67 g67 hcq (by norm_num)
        subst this
        exact hn67 hqm
      · rintro rfl
        have := S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 331 g331 hcq (by norm_num)
        subst this
        exact hn331 hqm
  choose! f hf using hcons
  have hinj : Set.InjOn f L := by
    intro l hl l' hl' hll
    have hlp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl).1
    have hlp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl').1
    obtain ⟨hfP, -, -, -, q, hq, hql, hqm, hq3, hqP, hcq⟩ := hf l hl
    obtain ⟨-, -, -, -, q', hq', hql', hqm', hq3', hqP', hcq'⟩ := hf l' hl'
    have hfp := hP (f l) hfP
    have hf3 : f l ≠ 3 := fun h => h3P (h ▸ hfP)
    have hqq : q = q' := by
      rcases hcq with h1 | h1 <;> rcases hcq' with h2 | h2
      · calc q = f l := h1.symm
          _ = f l' := hll
          _ = q' := h2
      · exfalso
        have hdv : q ∣ q' + 1 := by rw [← h1, hll]; exact h2
        exact S4 q hq (hP q hqP).2 (hnz hq3) hqm q' hqP' hdv
      · exfalso
        have hdv : q' ∣ q + 1 := by rw [← h2, ← hll]; exact h1
        exact S4 q' hq' (hP q' hqP').2 (hnz hq3') hqm' q hqP hdv
      · exact S3 (f l) hfp.1 hfp.2 (hnz hf3) q hqP q' hqP' h1 (hll ▸ h2)
    subst hqq
    exact e2CommonSeed hq hq3 hlp hlp' hql hql'
  by_contra hcard
  push_neg at hcard
  set I := L.image f with hI
  have hIcard : I.card = L.card := Finset.card_image_of_injOn hinj
  have hIP : ∀ c ∈ I, c ∈ P ∧ c ≠ 17 ∧ c ≠ 83 ∧ 3 ∣ c + 1 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨h1, h2, h3, h4, -⟩ := hf l hl
    exact ⟨h1, h2, h3, h4⟩
  have h17I : 17 ∉ I := fun h => (hIP 17 h).2.1 rfl
  have h83I : 83 ∉ I := fun h => (hIP 83 h).2.2.1 rfl
  have h17I' : 17 ∉ insert 83 I := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · omega
    · exact h17I h
  have hSP : insert 17 (insert 83 I) ⊆ P := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact g17
    · exact g83
    · exact (hIP x hx).1
  have hI3 : 3 ^ I.card ∣ ∏ p ∈ I, (p + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun c hc => (hIP c hc).2.2.2)
  have hseed3 : 3 ∣ 2 ^ m + 1 := by
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    have h4 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2m : 2 ^ m = 4 ^ t * 2 := by rw [ht, pow_succ, pow_mul]; norm_num
    omega
  apply budget_kernel3 hP h3P E hSP
  rw [Finset.prod_insert h17I', Finset.prod_insert h83I]
  have big : 3 ^ (11 + 1) ∣ 3 * (9 * (3 * 3 ^ I.card)) := by
    calc 3 ^ (11 + 1) ∣ 3 ^ (4 + I.card) := pow_dvd_pow 3 (by omega)
      _ = 3 * (9 * (3 * 3 ^ I.card)) := by ring
  refine big.trans ?_
  exact mul_dvd_mul hseed3 (mul_dvd_mul (by norm_num) (mul_dvd_mul (by norm_num) hI3))

/-- The same bound stated for the unitary perfect numbers of step E. -/
theorem step_big_factors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11)
    (hm : padicValNat 2 n % 2 = 1) :
    ((padicValNat 2 n).primeFactors.filter (fun l => 5 ≤ l)).card ≤ 7 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  exact big_factors_le_seven hP h3P E hm

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
    let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=11 →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) →
    5∣n → 1000^6<a → a%2=1 →
    (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) →
    w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 →
    w≤3 → ¬ (w = 3 ∧ 9 ∣ a) → (a.primeFactors.filter (fun l => 5 ≤ l)).card ≤ 7 → a≤A

def H2 : Prop :=
  ∀ n : ℕ,
    let a := padicValNat 2 n
    let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
    let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=11 →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) →
    5∣n → 1000^6<a → a%2=1 →
    (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) →
    w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 →
    w = 4 → False

def H3 : Prop :=
  ∀ n : ℕ,
    let a := padicValNat 2 n
    let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
    let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=11 →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) →
    5∣n → 1000^6<a → a%2=1 →
    (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) →
    w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 →
    w = 3 → 9 ∣ a → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ h2 h3
  refine ⟨A, ?_⟩
  intro n a w S h hu e s₁ s₂ s₃ s₄ hn ha odd residual joint hw
  have big := step_big_factors h hu e odd
  by_cases h4 : w = 4
  · exact (h2 n h hu e s₁ s₂ s₃ s₄ hn ha odd residual joint h4).elim
  · by_cases h39 : w = 3 ∧ 9 ∣ a
    · exact (h3 n h hu e s₁ s₂ s₃ s₄ hn ha odd residual joint h39.1 h39.2).elim
    · exact hA n h hu e s₁ s₂ s₃ s₄ hn ha odd residual joint
        (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hw h4)) h39 big

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1
