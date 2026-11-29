import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1
-- Credit: @drdedge

/-!
Strengthens `qF` to `2^35 + 1 <= qF` and `qF != 2748779069441`, rules out 3-adic budget
collisions involving `{5, 11, 17, 23, 29, 47}`, and splits on `73`, `367`, and `5503`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3
  (v3_eq one_le_v3_of_dvd exists_fermat_prime_mod3 forced_e5)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 13, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 35 + 1 ≤ q ∧ q ≠ 2748779069441 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    (17 ∣ n → ¬ 23 ∣ n ∧ ¬ 29 ∣ n ∧ ¬ 47 ∣ n) →
    (23 ∣ n → 29 ∣ n → ¬ 47 ∣ n) →
    73 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 13, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 35 + 1 ≤ q ∧ q ≠ 2748779069441 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    (17 ∣ n → ¬ 23 ∣ n ∧ ¬ 29 ∣ n ∧ ¬ 47 ∣ n) →
    (23 ∣ n → 29 ∣ n → ¬ 47 ∣ n) →
    ¬ 73 ∣ n →
    ¬ 367 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 13, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 35 + 1 ≤ q ∧ q ≠ 2748779069441 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    (17 ∣ n → ¬ 23 ∣ n ∧ ¬ 29 ∣ n ∧ ¬ 47 ∣ n) →
    (23 ∣ n → 29 ∣ n → ¬ 47 ∣ n) →
    ¬ 73 ∣ n →
    367 ∣ n →
    5503 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 13, 31, 61} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 35 + 1 ≤ q ∧ q ≠ 2748779069441 ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    (17 ∣ n → ¬ 23 ∣ n ∧ ¬ 29 ∣ n ∧ ¬ 47 ∣ n) →
    (23 ∣ n → 29 ∣ n → ¬ 47 ∣ n) →
    ¬ 73 ∣ n →
    367 ∣ n →
    ¬ 5503 ∣ n →
    padicValNat 2 n ≤ A

theorem fermat_prime_ge_two {k q : ℕ} (hk : 2 ≤ k) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ (2 ^ k) + 1) : 2 ^ (k + 2) + 1 ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne0
  have hu_pow : u ^ (2 ^ k) = -1 := by
    apply Units.ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    have h0 : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  have hneg1_ne1 : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h20 : (2 : ZMod q) = 0 := by linear_combination -hv
    exact h2ne0 h20
  have hu_pow2 : u ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hu_pow]; norm_num
  have hdvd_ord : orderOf u ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hu_pow2
  obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  have hj_eq : j = k + 1 := by
    by_contra hne
    have hjk : j ≤ k := by omega
    have hdvd_k : orderOf u ∣ 2 ^ k := by rw [hj]; exact pow_dvd_pow 2 hjk
    have h1 : u ^ (2 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_k
    rw [hu_pow] at h1
    exact hneg1_ne1 h1
  have hord : orderOf u = 2 ^ (k + 1) := by rw [hj, hj_eq]
  have hcard : 2 ^ (k + 1) ∣ Fintype.card (ZMod q)ˣ := hord ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hcard
  have h8dvd : 8 ∣ q - 1 := (by norm_num : 8 = 2 ^ 3) ▸ (pow_dvd_pow 2 (by omega : 3 ≤ k + 1)).trans hcard
  have hq8 : q % 8 = 1 := by
    obtain ⟨t, ht⟩ := h8dvd
    have := hq.two_le
    omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hxne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, mul_zero] at hx
    exact h2ne0 hx
  let w : (ZMod q)ˣ := Units.mk0 x hxne0
  have hw2 : w ^ 2 = u := by
    apply Units.ext
    simp only [w, u, Units.val_mk0, sq]
    exact hx.symm
  have hw_pow : w ^ (2 ^ (k + 1)) = -1 := by
    rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm], pow_mul, hw2, hu_pow]
  have hw_pow2 : w ^ (2 ^ (k + 2)) = 1 := by
    rw [pow_succ, pow_mul, hw_pow]; norm_num
  have hdvd_ord2 : orderOf w ∣ 2 ^ (k + 2) := orderOf_dvd_of_pow_eq_one hw_pow2
  obtain ⟨j2, hj2le, hj2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord2
  have hj2_eq : j2 = k + 2 := by
    by_contra hne
    have hjk2 : j2 ≤ k + 1 := by omega
    have hdvd_k1 : orderOf w ∣ 2 ^ (k + 1) := by rw [hj2]; exact pow_dvd_pow 2 hjk2
    have h1 : w ^ (2 ^ (k + 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_k1
    rw [hw_pow] at h1
    exact hneg1_ne1 h1
  have hord2 : orderOf w = 2 ^ (k + 2) := by rw [hj2, hj2_eq]
  have hcard2 : 2 ^ (k + 2) ∣ Fintype.card (ZMod q)ˣ := hord2 ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hcard2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hle : 2 ^ (k + 2) ≤ q - 1 := Nat.le_of_dvd (by omega) hcard2
  omega

theorem budget_excludes_17_r {S : Finset ℕ} (hrem : ∑ p ∈ S, padicValNat 3 (p + 1) ≤ 4)
    (h5 : 5 ∈ S) (h11 : 11 ∈ S) (h17 : 17 ∈ S)
    {r : ℕ} (hr : r ∈ S) (hr_ne : r ≠ 5 ∧ r ≠ 11 ∧ r ≠ 17) (hr3 : 3 ∣ r + 1) : False := by
  have hsub : ({5, 11, 17, r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle : ∑ p ∈ ({5, 11, 17, r} : Finset ℕ), padicValNat 3 (p + 1) ≤ 4 :=
    (Finset.sum_le_sum_of_subset hsub).trans hrem
  have h5n : (5 : ℕ) ∉ ({11, 17, r} : Finset ℕ) := by simp [hr_ne.1.symm]
  have h11n : (11 : ℕ) ∉ ({17, r} : Finset ℕ) := by simp [hr_ne.2.1.symm]
  have h17n : (17 : ℕ) ∉ ({r} : Finset ℕ) := by simp [hr_ne.2.2.symm]
  rw [Finset.sum_insert h5n, Finset.sum_insert h11n, Finset.sum_insert h17n, Finset.sum_singleton] at hle
  have hv5 : 1 ≤ padicValNat 3 (5 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  have hv11 : 1 ≤ padicValNat 3 (11 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  have hv17 : padicValNat 3 (17 + 1) = 2 := v3_eq (r := 2) (by decide) (by norm_num)
  have hvr : 1 ≤ padicValNat 3 (r + 1) := one_le_v3_of_dvd (Nat.succ_pos r) hr3
  omega

theorem budget_excludes_23_29_47 {S : Finset ℕ} (hrem : ∑ p ∈ S, padicValNat 3 (p + 1) ≤ 4)
    (h5 : 5 ∈ S) (h11 : 11 ∈ S) (h23 : 23 ∈ S) (h29 : 29 ∈ S) (h47 : 47 ∈ S) : False := by
  have hsub : ({5, 11, 23, 29, 47} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hle : ∑ p ∈ ({5, 11, 23, 29, 47} : Finset ℕ), padicValNat 3 (p + 1) ≤ 4 :=
    (Finset.sum_le_sum_of_subset hsub).trans hrem
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
  have hv5 : 1 ≤ padicValNat 3 (5 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  have hv11 : 1 ≤ padicValNat 3 (11 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  have hv23 : 1 ≤ padicValNat 3 (23 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  have hv29 : 1 ≤ padicValNat 3 (29 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  have hv47 : 1 ≤ padicValNat 3 (47 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n h hiff he hd33 hdiv _ => ?_⟩
  by_cases hm0 : padicValNat 2 n = 0
  · rw [hm0]; exact Nat.zero_le _
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  rw [he, hfa] at E
  obtain ⟨k, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hk33 : 33 ≤ k := by
    have hcop : Nat.Coprime (2 ^ 33) u :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by rcases hu with ⟨v, rfl⟩; omega)).pow_left 33
    have hd2k : 2 ^ 33 ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right (hmu ▸ hd33)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd2k
  have hmod : padicValNat 2 n % 2 ^ (k + 1) = 2 ^ k := by
    obtain ⟨v, rfl⟩ := hu
    rw [hmu, pow_succ, Nat.mul_mod_mul_left]
    simp
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  have hFk_dvd : 2 ^ (2 ^ k) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ, mul_comm]]
    exact hmod
  obtain ⟨q, hqp, hq2, _, hq3, hqd0⟩ := exists_fermat_prime_mod3 (by omega : 1 ≤ k)
  have hqge : 2 ^ 35 + 1 ≤ q := by
    have hge2 := fermat_prime_ge_two (by omega : 2 ≤ k) hqp hq2 hqd0
    have hpow : 2 ^ 35 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := hqd0.trans hFk_dvd
  have hqne3 : q ≠ 3 := by omega
  have hqP : q ∈ P := F2 q hqp hq2 (by simp [hqne3]) hqd
  have hmem_dvd : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hmem_P : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ n → p ∈ P := by
    intro p hp hp2 hp3 hpn
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
    exact ⟨⟨hp2, ⟨hp, hpn, hn0⟩⟩, hp3⟩
  have hqne : q ≠ 2748779069441 := by
    intro hbad
    have h13P : 13 ∈ P := hmem_P 13 (by norm_num) (by norm_num) (by norm_num) (hdiv 13 (by simp))
    have h7d : 7 ∣ q + 1 := by rw [hbad]; norm_num
    have hq13 := F3 7 (by norm_num) (by norm_num) (by decide) q hqP 13 h13P h7d (by norm_num)
    omega
  have hq_ex : ∃ q : ℕ, q.Prime ∧ 2 ^ 35 + 1 ≤ q ∧ q ≠ 2748779069441 ∧
      3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n :=
    ⟨q, hqp, hqge, hqne, hq3, hqd, hmem_dvd q hqP⟩
  obtain ⟨qF, _, hqFge0, _, _, _, _, hrem, _⟩ := forced_e5 hP h3P E (k := k) (by omega) hmod
  have hqFge : 2 ^ 34 + 1 ≤ qF := by
    have hpow : 2 ^ 34 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnotF : ∀ p : ℕ, p < 62 → p ≠ 31 → p ≠ 61 → p ∉ ({31, 61, qF} : Finset ℕ) := by
    intro p hp62 h31 h61
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> [exact h31 rfl; exact h61 rfl; omega]
  have h5S : 5 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
    ⟨hmem_P 5 (by norm_num) (by norm_num) (by norm_num) (hdiv 5 (by simp)),
      hnotF 5 (by norm_num) (by norm_num) (by norm_num)⟩
  have h11S : 11 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
    ⟨hmem_P 11 (by norm_num) (by norm_num) (by norm_num) (hdiv 11 (by simp)),
      hnotF 11 (by norm_num) (by norm_num) (by norm_num)⟩
  have h17 : 17 ∣ n → ¬ 23 ∣ n ∧ ¬ 29 ∣ n ∧ ¬ 47 ∣ n := by
    intro h17n
    have h17S : 17 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
      ⟨hmem_P 17 (by norm_num) (by norm_num) (by norm_num) h17n,
        hnotF 17 (by norm_num) (by norm_num) (by norm_num)⟩
    refine ⟨fun h23n => ?_, fun h29n => ?_, fun h47n => ?_⟩
    · have h23S : 23 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
        ⟨hmem_P 23 (by norm_num) (by norm_num) (by norm_num) h23n,
          hnotF 23 (by norm_num) (by norm_num) (by norm_num)⟩
      exact budget_excludes_17_r hrem h5S h11S h17S h23S (by decide) (by decide)
    · have h29S : 29 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
        ⟨hmem_P 29 (by norm_num) (by norm_num) (by norm_num) h29n,
          hnotF 29 (by norm_num) (by norm_num) (by norm_num)⟩
      exact budget_excludes_17_r hrem h5S h11S h17S h29S (by decide) (by decide)
    · have h47S : 47 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
        ⟨hmem_P 47 (by norm_num) (by norm_num) (by norm_num) h47n,
          hnotF 47 (by norm_num) (by norm_num) (by norm_num)⟩
      exact budget_excludes_17_r hrem h5S h11S h17S h47S (by decide) (by decide)
  have h2329 : 23 ∣ n → 29 ∣ n → ¬ 47 ∣ n := by
    intro h23n h29n h47n
    have h23S : 23 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
      ⟨hmem_P 23 (by norm_num) (by norm_num) (by norm_num) h23n,
        hnotF 23 (by norm_num) (by norm_num) (by norm_num)⟩
    have h29S : 29 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
      ⟨hmem_P 29 (by norm_num) (by norm_num) (by norm_num) h29n,
        hnotF 29 (by norm_num) (by norm_num) (by norm_num)⟩
    have h47S : 47 ∈ P \ ({31, 61, qF} : Finset ℕ) := Finset.mem_sdiff.mpr
      ⟨hmem_P 47 (by norm_num) (by norm_num) (by norm_num) h47n,
        hnotF 47 (by norm_num) (by norm_num) (by norm_num)⟩
    exact budget_excludes_23_29_47 hrem h5S h11S h23S h29S h47S
  by_cases h73 : 73 ∣ n
  · exact (h1 n h hiff he hd33 hdiv hq_ex h17 h2329 h73).trans (le_max_left _ _)
  · by_cases h367 : 367 ∣ n
    · by_cases h5503 : 5503 ∣ n
      · exact (h3 n h hiff he hd33 hdiv hq_ex h17 h2329 h73 h367 h5503).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (h4 n h hiff he hd33 hdiv hq_ex h17 h2329 h73 h367 h5503).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (h2 n h hiff he hd33 hdiv hq_ex h17 h2329 h73 h367).trans
        ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R2
