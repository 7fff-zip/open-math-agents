import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Credit: @proxical

/-! For the exponent-seven kernel, the unitary-perfect identity fixes the
product of `1 + 1/x` over the simple odd primes and the power of two. A
cardinality bound lets us bound every denominator by removing one bounded
factor at a time. The two hypotheses split that cardinality bound by parity. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3

open Finset

private theorem product_upper (S : Finset ℕ) {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hS : ∀ x ∈ S, (x : ℚ)⁻¹ ≤ t) :
    (∏ x ∈ S, (1 + (x : ℚ)⁻¹)) ≤ 1 + ((2 : ℚ)^S.card - 1) * t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hfactor : 1 + (x : ℚ)⁻¹ ≤ 1 + t := by
      have := hS x (by simp)
      linarith
    have hrest := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
    have hpow : 0 ≤ (2 : ℚ)^S.card - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (1 + t) * (1 + ((2 : ℚ)^S.card - 1) * t) :=
        mul_le_mul hfactor hrest (Finset.prod_nonneg fun _ _ => by positivity) (by linarith)
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [mul_nonneg hpow (mul_nonneg ht (sub_nonneg.mpr ht1))]

private theorem small_factor {c : ℚ} (hc : 1 < c) (k : ℕ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ k →
      (∏ x ∈ S, (1 + (x : ℚ)⁻¹)) = c → ∃ x ∈ S, x ≤ B := by
  have hc0 : 0 < c - 1 := by linarith
  obtain ⟨b, hb⟩ := exists_nat_gt ((2 : ℚ)^k / (c - 1))
  have hB : ((2 : ℚ)^k / (c - 1)) < (b + 1 : ℕ) := by
    push_cast
    linarith
  have hB0 : (0 : ℚ) < (b + 1 : ℕ) := by positivity
  have hB1 : (1 : ℚ) ≤ (b + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le b))
  have hcut : (2 : ℚ)^k * ((b + 1 : ℕ) : ℚ)⁻¹ < c - 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hB0).2 (by
      simpa [mul_comm] using (div_lt_iff₀ hc0).1 hB)
  refine ⟨b + 1, ?_⟩
  intro S hcard heq
  by_contra! hnone
  let t : ℚ := ((b + 1 : ℕ) : ℚ)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr hB0.le
  have ht1 : t ≤ 1 := by simpa [t] using (inv_anti₀ (by norm_num : (0 : ℚ) < 1) hB1)
  have hS (x : ℕ) (hx : x ∈ S) : (x : ℚ)⁻¹ ≤ t :=
    inv_anti₀ hB0 (by exact_mod_cast (hnone x hx).le)
  have hpow : (2 : ℚ)^S.card ≤ (2 : ℚ)^k := pow_le_pow_right₀ (by norm_num) hcard
  have hprod := product_upper S ht ht1 hS
  rw [heq] at hprod
  change (2 : ℚ)^k * t < c - 1 at hcut
  linarith [mul_le_mul_of_nonneg_right hpow ht]

/-- At a fixed rational product, any uniformly bounded number of positive factors
of the shape `1 + 1/x` also bounds every denominator. -/
private theorem finite_abundancy_product (k : ℕ) (c : ℚ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ k → (∀ x ∈ S, 0 < x) →
      (∏ x ∈ S, (1 + (x : ℚ)⁻¹)) = c → ∀ p ∈ S, p ≤ B := by
  classical
  induction k generalizing c with
  | zero =>
    refine ⟨0, ?_⟩
    intro S hcard _ _ p hp
    have hne := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  | succ k ih =>
    by_cases hc : 1 < c
    · obtain ⟨B, hB⟩ := small_factor hc (k + 1)
      choose bound hbound using (fun x : ℕ => ih (c / (1 + (x : ℚ)⁻¹)))
      refine ⟨max B ((Finset.range (B + 1)).sup bound), ?_⟩
      intro S hcard hpositive hproduct p hp
      obtain ⟨x, hx, hxB⟩ := hB S hcard hproduct
      by_cases hpx : p = x
      · subst p
        exact hxB.trans (le_max_left _ _)
      · have hc' : (S.erase x).card ≤ k := by
          rw [Finset.card_erase_of_mem hx]
          omega
        have hproduct' : (∏ y ∈ S.erase x, (1 + (y : ℚ)⁻¹)) = c / (1 + (x : ℚ)⁻¹) := by
          apply (eq_div_iff (by positivity)).2
          rw [mul_comm, Finset.mul_prod_erase S (fun y : ℕ => 1 + (y : ℚ)⁻¹) hx, hproduct]
        have hp' := hbound x (S.erase x) hc'
          (fun y hy => hpositive y (Finset.mem_of_mem_erase hy)) hproduct'
          p (Finset.mem_erase.mpr ⟨hpx, hp⟩)
        have hxrange : x ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
        exact hp'.trans ((Finset.le_sup (f := bound) hxrange).trans (le_max_right _ _))
    · refine ⟨0, ?_⟩
      intro S _ hpositive hproduct p hp
      have hrest : (1 : ℚ) ≤ ∏ x ∈ S.erase p, (1 + (x : ℚ)⁻¹) :=
        Finset.one_le_prod (fun x _ => le_add_of_nonneg_right (by positivity))
      have hinv : 0 < (p : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hpositive p hp)
      have hfactor : 1 < 1 + (p : ℚ)⁻¹ := by linarith
      have hstrict := hfactor.trans_le (le_mul_of_one_le_right (by positivity) hrest)
      rw [Finset.mul_prod_erase S (fun y : ℕ => 1 + (y : ℚ)⁻¹) hp, hproduct] at hstrict
      exact (hc hstrict).elim

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem exponent_bound_of_support_bound (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
      ((n.primeFactors.erase 2).erase 3).card ≤ K → padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := finite_abundancy_product (K + 1) (2187 / 1094)
  refine ⟨A, ?_⟩
  intro n perfect kernel seven hK
  have hn : n ≠ 0 := perfect.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬2 ≤ n.factorization p := fun h =>
      h3 ((kernel p).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  obtain ⟨hpr, balance⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at balance
  let P := (n.primeFactors.erase 2).erase 3
  let a := n.factorization 2
  have heqP : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) = P := by
    ext p
    simp [P, and_comm]
  rw [heqP] at hpr balance
  have balNat : (2^a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2^(a + 1) * 2187 * (∏ p ∈ P, p) := by
    exact balance
  have bal : ((2 : ℚ)^a + 1) * 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) =
      (2 : ℚ)^(a + 1) * 2187 * (∏ p ∈ P, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_prod] using congrArg (fun x : ℕ => (x : ℚ)) balNat
  have hnew : 2^a ∉ P := by
    intro hmem
    obtain ⟨hprime, hne⟩ := hpr _ hmem
    exact hne ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp
      (hprime.dvd_of_dvd_pow (dvd_refl (2^a))))
  have hpos (p : ℕ) (hp : p ∈ insert (2^a) P) : 0 < p := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · positivity
    · exact (hpr p h).1.pos
  have hcard : (insert (2^a) P).card ≤ K + 1 := by
    rw [Finset.card_insert_of_notMem hnew]
    exact Nat.succ_le_succ hK
  have ratio (q : ℚ) (hq : q ≠ 0) : 1 + q⁻¹ = (q + 1) / q := by
    field_simp
  have hr : (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun p hp =>
      ratio p (by exact_mod_cast (hpr p hp).1.ne_zero))
  have hden : (∏ p ∈ P, (p : ℚ)) ≠ 0 := ne_of_gt
    (Finset.prod_pos (fun p hp => by exact_mod_cast (hpr p hp).1.pos))
  have hpow : (2 : ℚ)^a ≠ 0 := by positivity
  have hprod : (∏ p ∈ insert (2^a) P, (1 + (p : ℚ)⁻¹)) = 2187 / 1094 := by
    rw [Finset.prod_insert hnew, hr, Nat.cast_pow, Nat.cast_ofNat, ratio _ hpow,
      div_mul_div_comm, div_eq_div_iff (mul_ne_zero hpow hden) (by norm_num)]
    rw [pow_succ] at bal
    nlinarith only [bal]
  have ha := hA (insert (2^a) P) hcard hpos hprod (2^a) (Finset.mem_insert_self _ _)
  rw [← Nat.factorization_def n Nat.prime_two]
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans ha

/-- Bound the number of simple odd primes in the even exponent case. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) → padicValNat 2 n % 2 = 0 →
    ((n.primeFactors.erase 2).erase 3).card ≤ K

/-- Bound the number of simple odd primes in the odd exponent case. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → padicValNat 2 n % 2 = 1 →
    ((n.primeFactors.erase 2).erase 3).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  rintro ⟨K0, h0⟩ ⟨K1, h1⟩
  obtain ⟨A, hA⟩ := exponent_bound_of_support_bound (max K0 K1)
  refine ⟨A, ?_⟩
  intro n perfect kernel seven large sieve fermat odd no1291 nohigh
  apply hA n perfect kernel seven
  by_cases ho : padicValNat 2 n % 2 = 1
  · exact (h1 n perfect kernel seven large sieve (odd ho) no1291 ho).trans (le_max_right _ _)
  · exact (h0 n perfect kernel seven large sieve fermat no1291 nohigh (by omega)).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3
