import OMAReductions.R_Erdos1052_erdos_1052_R5

-- Reduction Erdos1052.erdos_1052.R5.H2.R4 of step Erdos1052.erdos_1052.R5.H2

/-!
# Catalan-Mersenne Reduction and 2-Adic Deficit Decomposition for `Erdos1052.erdos_1052.R5.H2`

Target `OMA.R_Erdos1052_erdos_1052_R5.H2` asks for a threshold `A` such that for every unitary
perfect number `n` with `A < padicValNat 2 n`, every prime factor `q ∣ n` satisfies
`q ≤ 2 * padicValNat 2 n`.

We prove unconditionally:
1. **Catalan-Mersenne structure for prime-power shifts (`catalan_mersenne_shift`)**:
   if `q` is an odd prime, `1 ≤ e`, `2 ≤ b`, and `1 + q ^ e = 2 ^ b`, then `e = 1`,
   `q = 2 ^ b - 1`, `q % 4 = 3`, and the exponent `b` is itself prime (`b.Prime`).
   In particular, no repeated prime power `q ^ e` (`e ≥ 2`) can have `1 + q ^ e` equal to a power
   of `2`.
2. **Exact 2-adic budget (`two_adic_budget`)**:
   for every odd prime factor `q ∈ n.primeFactors.erase 2`,
   `(1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n + 1`.
3. **Exhaustive Mersenne vs. odd-cofactor dichotomy (`large_prime_dichotomy`)**:
   for every odd prime factor `q` of `n` with `2 * padicValNat 2 n < q`, writing
   `b = (1 + q ^ n.factorization q).factorization 2`, either:
   - `n.factorization q = 1` and `q = 2 ^ b - 1` is a simple Mersenne prime with `b.Prime`,
     `q % 4 = 3`, and `2 * padicValNat 2 n + 2 ≤ 2 ^ b`; or
   - `(1 + q ^ n.factorization q) / 2 ^ b` has an odd prime factor
     `r ∈ (n.primeFactors.erase 2).erase q` satisfying `2 ^ b * r ≤ 1 + q ^ n.factorization q`.

This splits `R5.H2` into:
- `H1`: bounded 2-adic deficit finiteness — for every constant deficit `C`, once `padicValNat 2 n`
  exceeds `A(C)`, no odd prime factor `q` of `n` can have
  `padicValNat 2 n ≤ (1 + q ^ n.factorization q).factorization 2 + C` (provable via the exact
  2-adic budget and Subbarao-Warren fixed-`ω(n)` finiteness).
- `H2`: large-deficit Catalan-Mersenne / odd-cofactor exclusion at any chosen deficit `C`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4

open OMA.R_Erdos1052_erdos_1052_R5

/-- Bounded 2-adic deficit finiteness: for any constant deficit `C`, once `padicValNat 2 n` is
sufficiently large, no single odd prime factor `q` of `n` can absorb at least
`padicValNat 2 n - C` of the 2-adic valuation of `2 * n`. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q ∈ n.primeFactors.erase 2,
      padicValNat 2 n ≤ (1 + q ^ n.factorization q).factorization 2 + C → False

/-- Large-deficit Catalan-Mersenne and odd-cofactor core: for some chosen deficit `C` and
threshold `A`, no unitary perfect `n` with `A < padicValNat 2 n` has an odd prime factor
`q > 2 * padicValNat 2 n` of 2-adic deficit `> C`, equipped with the exact 2-adic budget and the
exhaustive dichotomy between a simple Mersenne prime `q = 2 ^ b - 1` (`b` prime) and a distinct
odd prime factor `r ∣ n` dividing `(1 + q ^ v_q(n)) / 2 ^ b`. -/
def H2 : Prop :=
  ∃ C A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      False

lemma mod4_pow_eq1 (x : ℕ) (hx : x % 4 = 1) : ∀ k : ℕ, x ^ k % 4 = 1
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, Nat.mul_mod, mod4_pow_eq1 x hx k, hx]

lemma odd_pow_add_one_factor (q : ℕ) (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) :
    ∀ m : ℕ, ∃ u : ℕ, (1 + q) * u = 1 + q ^ (2 * m + 1) ∧ u % 2 = 1 ∧ (1 ≤ m → 2 ≤ u)
  | 0 => ⟨1, by ring, rfl, fun h => by omega⟩
  | m + 1 => by
    obtain ⟨u, hu_eq, hu_odd, _⟩ := odd_pow_add_one_factor q hq_odd hq3 m
    let u' := u + q ^ (2 * m + 1) * (q - 1)
    refine ⟨u', ?_, ?_, ?_⟩
    · have hq1 : 1 ≤ q := by omega
      have hstep : (1 + q) * (q - 1) + 1 = q ^ 2 := by zify [hq1]; ring
      calc
        (1 + q) * (u + q ^ (2 * m + 1) * (q - 1))
            = (1 + q) * u + q ^ (2 * m + 1) * ((1 + q) * (q - 1)) := by ring
        _ = 1 + q ^ (2 * m + 1) * ((1 + q) * (q - 1) + 1) := by rw [hu_eq]; ring
        _ = 1 + q ^ (2 * (m + 1) + 1) := by rw [hstep]; ring
    · have hqm1_even : (q - 1) % 2 = 0 := by omega
      have hmul_even : (q ^ (2 * m + 1) * (q - 1)) % 2 = 0 := by
        rw [Nat.mul_mod, hqm1_even, mul_zero]
        rfl
      dsimp [u']
      omega
    · intro _
      have hqpow : 1 ≤ q ^ (2 * m + 1) := Nat.one_le_pow _ _ (by omega)
      have hqm1 : 2 ≤ q - 1 := by omega
      have hprod : 2 ≤ q ^ (2 * m + 1) * (q - 1) := by nlinarith
      dsimp [u']
      omega

lemma two_pow_mul_sub_one_dvd (d : ℕ) : ∀ k : ℕ, 2 ^ d - 1 ∣ 2 ^ (d * k) - 1
  | 0 => by simp
  | k + 1 => by
    obtain ⟨c, hc⟩ := two_pow_mul_sub_one_dvd d k
    refine ⟨2 ^ d * c + 1, ?_⟩
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h1dk : 1 ≤ 2 ^ (d * k) := Nat.one_le_pow (d * k) 2 (by decide)
    have hpow : 2 ^ (d * (k + 1)) = 2 ^ d * 2 ^ (d * k) := by
      rw [Nat.mul_add, mul_one, pow_add, mul_comm]
    rw [hpow]
    have h1mul : 1 ≤ 2 ^ d * 2 ^ (d * k) := Nat.mul_le_mul h1d h1dk
    zify [h1d, h1dk, h1mul] at hc ⊢
    linear_combination (2 : ℤ) ^ d * hc

lemma mersenne_exp_prime {q b : ℕ} (hq : q.Prime) (hb2 : 2 ≤ b) (h1q : 1 + q = 2 ^ b) :
    b.Prime := by
  by_contra hnotP
  let d := b.minFac
  have hdP : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ b := Nat.minFac_dvd b
  have hd2 : 2 ≤ d := hdP.two_le
  have hb_pos : 0 < b := by omega
  have hdlb : d < b := lt_of_le_of_ne (Nat.le_of_dvd hb_pos hd_dvd) (fun h => hnotP (h ▸ hdP))
  obtain ⟨k, hbk⟩ := hd_dvd
  have hdvd : 2 ^ d - 1 ∣ q := by
    have hq_eq : q = 2 ^ (d * k) - 1 := by rw [← hbk]; omega
    rw [hq_eq]
    exact two_pow_mul_sub_one_dvd d k
  have hgt1 : 1 < 2 ^ d - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
    omega
  have hltq : 2 ^ d - 1 < q := by
    have hlt : 2 ^ d < 2 ^ b := Nat.pow_lt_pow_right (by decide) hdlb
    omega
  rcases hq.eq_one_or_self_of_dvd (2 ^ d - 1) hdvd with h1 | hself <;> omega

/-- Catalan-Mersenne structure: if `1 + q ^ e = 2 ^ b` for an odd prime `q`, `1 ≤ e`, and `2 ≤ b`,
then `e = 1`, `b` is prime, `q = 2 ^ b - 1`, and `q % 4 = 3`. -/
lemma catalan_mersenne_shift {q e b : ℕ} (hq : q.Prime) (hq_ne2 : q ≠ 2)
    (he1 : 1 ≤ e) (hb2 : 2 ≤ b) (h1q : 1 + q ^ e = 2 ^ b) :
    e = 1 ∧ b.Prime ∧ q = 2 ^ b - 1 ∧ q % 4 = 3 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq3 : 3 ≤ q := by omega
  have hq_odd_p : Odd q := hq.odd_of_ne_two hq_ne2
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq_odd_p
  have h4dvd : 4 ∣ 2 ^ b := by
    obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
    rw [pow_add]
    exact dvd_mul_left 4 (2 ^ t)
  have hmod4 : (1 + q ^ e) % 4 = 0 := Nat.mod_eq_zero_of_dvd (h1q ▸ h4dvd)
  have hqe_mod4 : q ^ e % 4 = 3 := by omega
  have hnot_even : ¬ Even e := by
    rintro ⟨m, rfl⟩
    have hq_sq_mod4 : (q ^ 2) % 4 = 1 := by
      have hqm : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hqm with h | h <;> simp [sq, Nat.mul_mod, h]
    have hpow_eq : q ^ (m + m) = (q ^ 2) ^ m := by ring
    rw [hpow_eq, mod4_pow_eq1 (q ^ 2) hq_sq_mod4 m] at hqe_mod4
    omega
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnot_even
  obtain ⟨u, hu_eq, hu_odd, hu_ge⟩ := odd_pow_add_one_factor q hq_odd hq3 m
  have hm0 : m = 0 := by
    by_contra hm_ne0
    have hu2 : 2 ≤ u := hu_ge (by omega)
    have hu_dvd : u ∣ 2 ^ b := ⟨1 + q, by rw [mul_comm, hu_eq, h1q]⟩
    obtain ⟨c, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu_dvd
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hc_z : c = 0 := by omega
      subst hc_z
      omega
    have hev : (2 ^ c) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    omega
  subst hm0
  simp only [mul_zero, zero_add, pow_one] at h1q hqe_mod4
  exact ⟨rfl, mersenne_exp_prime hq hb2 h1q, by omega, hqe_mod4⟩

/-- Exact 2-adic valuation budget for any odd prime factor `q` of a unitary perfect `n`. -/
lemma two_adic_budget {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) :
    (1 + q ^ n.factorization q).factorization 2 +
      ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := hn.2
  have hbal := prod_eq_two_mul hn
  have hq_pf : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hev_rest : ∀ p ∈ (n.primeFactors.erase 2).erase q, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_er2 : p ∈ n.primeFactors.erase 2 := (Finset.mem_erase.mp hp).2
    obtain ⟨hp_ne2, hp_pf⟩ := Finset.mem_erase.mp hp_er2
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpP.odd_of_ne_two hp_ne2).pow.add_one
  have hdvd_rest :
      2 ^ ((n.primeFactors.erase 2).erase q).card ∣
        ∏ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev_rest
  let b := (1 + q ^ n.factorization q).factorization 2
  have hb_dvd : 2 ^ b ∣ 1 + q ^ n.factorization q := Nat.ordProj_dvd _ 2
  have hprod_sub :
      (1 + q ^ n.factorization q) *
        (∏ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p)) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => 1 + p ^ n.factorization p) hq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)
  have h2pow_dvd :
      2 ^ (b + ((n.primeFactors.erase 2).erase q).card) ∣ 2 * n := by
    rw [pow_add, ← hbal]
    exact (mul_dvd_mul hb_dvd hdvd_rest).trans hprod_sub
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 2 * n ≠ 0)).mp h2pow_dvd
  rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at hle
  omega

/-- Exhaustive dichotomy for any large odd prime factor `q > 2 * padicValNat 2 n` of `n`. -/
lemma large_prime_dichotomy {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq_er : q ∈ n.primeFactors.erase 2) (hlarge : 2 * padicValNat 2 n < q) :
    (n.factorization q = 1 ∧
      ((1 + q).factorization 2).Prime ∧
      q = 2 ^ (1 + q).factorization 2 - 1 ∧
      q % 4 = 3 ∧
      2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
    (∃ r ∈ (n.primeFactors.erase 2).erase q,
      r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
      2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q) := by
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  obtain ⟨hq_ne2, hq_pf⟩ := Finset.mem_erase.mp hq_er
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_pf
  let e := n.factorization q
  have he1 : 1 ≤ e := hqP.factorization_pos_of_dvd hpos.ne' hq_dvd
  let M := 1 + q ^ e
  let b := M.factorization 2
  have h2b_dvd : 2 ^ b ∣ M := Nat.ordProj_dvd M 2
  let m := M / 2 ^ b
  have hM_eq : M = 2 ^ b * m := (Nat.mul_div_cancel' h2b_dvd).symm
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmz : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rw [hmz, mul_zero] at hM_eq
    exact hM_pos.ne' hM_eq
  have hm_not2 : ¬ 2 ∣ m := by
    intro h2m
    obtain ⟨t, hmt⟩ := h2m
    have h2b1 : 2 ^ (b + 1) ∣ M := ⟨t, by rw [hM_eq, hmt, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by dsimp [M]; omega)).mp h2b1
    change b + 1 ≤ b at hle
    omega
  by_cases hm1 : m = 1
  · left
    have hM_pow : 1 + q ^ e = 2 ^ b := by dsimp [M] at hM_eq; rw [hm1, mul_one] at hM_eq; exact hM_eq
    have hqe_ge3 : 3 ≤ q ^ e := by
      have hq3 : 3 ≤ q := by omega
      calc
        3 ≤ q ^ 1 := by simp [hq3]
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1
    have hb2 : 2 ≤ b := by
      by_contra hblt
      interval_cases b <;> omega
    obtain ⟨he_eq1, hbP, hq_eq, hq_mod4⟩ := catalan_mersenne_shift hqP hq_ne2 he1 hb2 hM_pow
    have hb_eq : (1 + q).factorization 2 = b := by
      dsimp [b, M]
      rw [he_eq1, pow_one]
    rw [hb_eq]
    exact ⟨he_eq1, hbP, hq_eq, hq_mod4, by omega⟩
  · right
    have hm2 : 2 ≤ m := by omega
    let r := m.minFac
    have hrP : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_m : r ∣ m := Nat.minFac_dvd m
    have hr_ne2 : r ≠ 2 := by
      intro hr2
      rw [hr2] at hr_dvd_m
      exact hm_not2 hr_dvd_m
    have hbal := prod_eq_two_mul hn
    have hM_dvd_2n : M ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq_pf
    have hr_dvd_2n : r ∣ 2 * n :=
      (hr_dvd_m.trans ⟨2 ^ b, by rw [hM_eq, mul_comm]⟩).trans hM_dvd_2n
    have hr_odd : Odd r := hrP.odd_of_ne_two hr_ne2
    have hr_dvd_n : r ∣ n :=
      (Nat.Coprime.symm (Nat.coprime_two_left.mpr hr_odd)).dvd_of_dvd_mul_left hr_dvd_2n
    have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hr_dvd_n, hpos.ne'⟩
    have hr_ne_q : r ≠ q := by
      intro hrq
      have hM_dvd : m ∣ 1 + q ^ e := ⟨2 ^ b, by dsimp [M] at hM_eq; rw [hM_eq, mul_comm]⟩
      have hr_dvd_M : q ∣ 1 + q ^ e := (hrq ▸ hr_dvd_m).trans hM_dvd
      have hq_dvd_pow : q ∣ q ^ e := dvd_pow_self q (by omega)
      have hq_dvd_1 : q ∣ (1 + q ^ e) - q ^ e := Nat.dvd_sub hr_dvd_M hq_dvd_pow
      simp only [Nat.add_sub_cancel_right] at hq_dvd_1
      exact hqP.not_dvd_one hq_dvd_1
    have hr_mem : r ∈ (n.primeFactors.erase 2).erase q :=
      Finset.mem_erase.mpr ⟨hr_ne_q, Finset.mem_erase.mpr ⟨hr_ne2, hr_pf⟩⟩
    have hr_le_m : r ≤ m := Nat.le_of_dvd hm_pos hr_dvd_m
    have hprod_le : 2 ^ b * r ≤ M := by
      rw [hM_eq]
      exact Nat.mul_le_mul_left (2 ^ b) hr_le_m
    exact ⟨r, hr_mem, hr_dvd_m, hprod_le⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5.H2 := by
  intro h1 h2
  obtain ⟨C, A2, hA2⟩ := h2
  obtain ⟨A1, hA1⟩ := h1 C
  refine ⟨max A1 A2, fun n hn hgt q hqP hq_dvd => ?_⟩
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  by_cases hq2 : q = 2
  · subst hq2; omega
  · by_contra! hlarge
    have hq_er : q ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd, hn.2.ne'⟩⟩
    by_cases hdef : padicValNat 2 n ≤ (1 + q ^ n.factorization q).factorization 2 + C
    · exact hA1 n hn (lt_of_le_of_lt (le_max_left A1 A2) hgt) q hq_er hdef
    · push Not at hdef
      exact hA2 n hn (lt_of_le_of_lt (le_max_right A1 A2) hgt) q hq_er hlarge hdef
        (two_adic_budget hn hq_er) (large_prime_dichotomy hn hq_er hlarge)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4
