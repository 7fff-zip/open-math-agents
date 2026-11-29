import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H2.R4 of step Erdos1052.erdos_1052.R4.H2

/-!
# Catalan-Zsigmondy Odd-Part Divisibility and Euler-Product Non-Powerful Reduction (`R4.H2.R4`)

Target `OMA.R_Erdos1052_erdos_1052_R4.H2` asks for a uniform bound `K₂` on the number of repeated
odd prime factors `R₂(n) = {q ∈ n.primeFactors | q ≠ 2 ∧ 2 ≤ n.factorization q}` of any unitary
perfect number `n`.

We prove unconditionally:
1. **Evenness and exact odd-part decomposition (`unitary_perfect_even_decomp`)**: every unitary
   perfect number `n` satisfies `1 ≤ n.factorization 2`, and `m = n / 2 ^ n.factorization 2` is odd
   with `2 ^ n.factorization 2 * m = n`.
2. **Catalan-Mersenne odd-cofactor bound and feeder prime (`repeated_odd_cofactor_ge_five`)**: for
   every repeated odd prime factor `q ∈ R₂(n)` (`2 ≤ e = n.factorization q`), `1 + q ^ e` is never a
   pure power of `2`: writing `b = (1 + q ^ e).factorization 2`, the odd part
   `u = (1 + q ^ e) / 2 ^ b` satisfies `u % 2 = 1`, `5 ≤ u`, and carries an odd prime divisor
   `r ∈ n.primeFactors.erase 2` with `r ≠ q`, `r ∣ u`, and `2 ^ b * r ≤ 1 + q ^ e`.
3. **Multiplicative odd-part divisibility and exponential bound (`repeated_odd_parts_dvd_odd_part`)**:
   `(∏ q ∈ R₂(n), ((1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2)) ∣ m`,
   whence `5 ^ R₂(n).card ≤ n / 2 ^ n.factorization 2`.
4. **Forced `3`-membership for singleton simple sets (`singleton_simple_eq_three`)**: once the
   repeated-factor Euler product is bounded below `4 / 3` (`H1`), any unitary perfect number with
   `2 ≤ n.factorization 2` and a single simple odd prime factor `S₁(n) = {p}` must have `p = 3`.

This splits `R4.H2` into:
- `H1`: strict Euler-product ceiling `∏_{q ∈ R} (1 + 1 / q^{e_q}) < 4 / 3` for arbitrary finite
  sets of repeated odd prime powers (proved by telescoping over odd primes `≥ 11`), implying
  `3 / 2 < (1 + 1 / 2^{v_2(n)}) * ∏_{p ∈ S₁(n)} (1 + 1 / p)` and `S₁(n).Nonempty` (no unitary
  perfect number has an odd-powerful odd part).
- `H2`: uniform bound on `R₂(n).card` equipped with `S₁(n).Nonempty`, the `< 4 / 3` Euler-product
  ceiling, forced `p = 3` in the singleton-`S₁` regime (`2 ≤ v_2(n)`), odd-cofactor feeder primes,
  and exponential odd-part divisibility `5 ^ R₂(n).card ≤ n / 2 ^ n.factorization 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R4

open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq prod_ppow_eq)

/-- Strict `< 4 / 3` Euler-product ceiling on repeated odd prime powers and non-emptiness of simple
odd prime factors `S₁(n)` for every unitary perfect number `n`. -/
def H1 : Prop :=
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) < 4 / 3) ∧
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 / 2 : ℚ) < (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + 1 / (p : ℚ)) ∧
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).Nonempty

/-- Core: uniform bound on `R₂(n).card` equipped with non-empty `S₁(n)`, forced `{3}` singleton
simple prime when `2 ≤ v_2(n)`, odd-cofactor feeder primes `≥ 5`, and exponential odd-part
divisibility `5 ^ R₂(n).card ≤ n / 2 ^ n.factorization 2`. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    let m := n / 2 ^ n.factorization 2
    1 ≤ n.factorization 2 →
    2 ^ n.factorization 2 * m = n →
    m % 2 = 1 →
    S₁.Nonempty →
    (3 / 2 : ℚ) < (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) →
    (2 ≤ n.factorization 2 → S₁.card = 1 → S₁ = {3}) →
    (∏ q ∈ R₂,
      ((1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2)) ∣ m →
    5 ^ R₂.card ≤ m →
    (∀ q ∈ R₂,
      5 ≤ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
      ∃ r ∈ n.primeFactors.erase 2, r ≠ q ∧
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q) →
    R₂.card ≤ K₂

lemma mod4_pow_eq1 (x : ℕ) (hx : x % 4 = 1) : ∀ k : ℕ, x ^ k % 4 = 1
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, Nat.mul_mod, mod4_pow_eq1 x hx k, hx]

lemma odd_pow_add_one_factor (q : ℕ) (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) :
    ∀ m : ℕ, ∃ w : ℕ, (1 + q) * w = 1 + q ^ (2 * m + 1) ∧ w % 2 = 1 ∧ (1 ≤ m → 7 ≤ w)
  | 0 => ⟨1, by ring, rfl, fun h => by omega⟩
  | m + 1 => by
    obtain ⟨w, hw_eq, hw_odd, _⟩ := odd_pow_add_one_factor q hq_odd hq3 m
    let w' := w + q ^ (2 * m + 1) * (q - 1)
    refine ⟨w', ?_, ?_, ?_⟩
    · have hq1 : 1 ≤ q := by omega
      have hstep : (1 + q) * (q - 1) + 1 = q ^ 2 := by zify [hq1]; ring
      calc
        (1 + q) * (w + q ^ (2 * m + 1) * (q - 1))
            = (1 + q) * w + q ^ (2 * m + 1) * ((1 + q) * (q - 1)) := by ring
        _ = 1 + q ^ (2 * m + 1) * ((1 + q) * (q - 1) + 1) := by rw [hw_eq]; ring
        _ = 1 + q ^ (2 * (m + 1) + 1) := by rw [hstep]; ring
    · have hqm1_even : (q - 1) % 2 = 0 := by omega
      have hmul_even : (q ^ (2 * m + 1) * (q - 1)) % 2 = 0 := by
        rw [Nat.mul_mod, hqm1_even, mul_zero]
        rfl
      dsimp [w']
      omega
    · intro _
      have hqpow : 3 ^ 1 ≤ q ^ (2 * m + 1) :=
        (Nat.pow_le_pow_left hq3 (2 * m + 1)).trans' (Nat.pow_le_pow_right (by decide) (by omega))
      have hqm1 : 2 ≤ q - 1 := by omega
      have hprod : 6 ≤ q ^ (2 * m + 1) * (q - 1) := by nlinarith
      have hw1 : 1 ≤ w := by omega
      dsimp [w']
      omega

/-- Every unitary perfect number is even (`1 ≤ n.factorization 2`), with odd cofactor `m`. -/
lemma unitary_perfect_even_decomp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ n.factorization 2 ∧
    2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n ∧
    (n / 2 ^ n.factorization 2) % 2 = 1 := by
  have hnpos : 0 < n := hn.2
  have hbal := balance_eq hn
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra! ha0
    have hz : n.factorization 2 = 0 := by omega
    have hn_not2 : ¬ 2 ∣ n := fun h2 => by
      have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hnpos.ne').mp h2
      omega
    have hn_odd : n % 2 = 1 := by omega
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · simp at hbal
    · obtain ⟨p, hpP, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpn, hnpos.ne'⟩
      have hp_ne2 : p ≠ 2 := fun h => hn_not2 (h ▸ hpn)
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp_ne2)
      have hpow_odd : p ^ n.factorization p % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp_odd))
      have h2_dvd_fac : 2 ∣ 1 + p ^ n.factorization p := by omega
      have hall_other : ∃ q ∈ n.primeFactors.erase p, q ≠ 2 := by
        by_contra! hno
        have hsub : n.primeFactors ⊆ {p} := by
          intro q hq
          by_cases hqp : q = p
          · exact Finset.mem_singleton.mpr hqp
          · exfalso
            have hq2 := hno q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
            exact hn_not2 (hq2 ▸ Nat.dvd_of_mem_primeFactors hq)
        have heq_pf : n.primeFactors = {p} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_mem)
        have hpp := prod_ppow_eq hnpos.ne'
        rw [heq_pf, Finset.prod_singleton] at hbal hpp
        have hpos_pow : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpP.pos
        omega
      obtain ⟨q, hq_er, hq_ne2⟩ := hall_other
      have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_er
      have hqp : q ≠ p := (Finset.mem_erase.mp hq_er).1
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq_ne2)
      have hqpow_odd : q ^ n.factorization q % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hq_odd))
      have h2_dvd_q : 2 ∣ 1 + q ^ n.factorization q := by omega
      have h4_dvd : 4 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
        rw [← Finset.mul_prod_erase _ _ hp_mem,
          ← Finset.mul_prod_erase (n.primeFactors.erase p) _ hq_er]
        have h4 : 4 ∣ (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) := by
          simpa using mul_dvd_mul h2_dvd_fac h2_dvd_q
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left h4 _
      rw [hbal] at h4_dvd
      omega
  have hdvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.mul_div_cancel' hdvd
  have hnot2 : ¬ 2 ∣ n / 2 ^ n.factorization 2 :=
    Nat.not_dvd_ordCompl Nat.prime_two hnpos.ne'
  exact ⟨ha1, hmul, by omega⟩

/-- Odd-part properties of any positive natural number `x`: `2 ^ x.factorization 2 * (x / 2 ^ ...) = x`
and `(x / 2 ^ ...) % 2 = 1`. -/
lemma two_split_pos {x : ℕ} (hx : x ≠ 0) :
    2 ^ x.factorization 2 * (x / 2 ^ x.factorization 2) = x ∧
    (x / 2 ^ x.factorization 2) % 2 = 1 := by
  have hdvd : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
  have hnot2 : ¬ 2 ∣ x / 2 ^ x.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hx
  exact ⟨Nat.mul_div_cancel' hdvd, by omega⟩

/-- For any odd prime `q` and `2 ≤ e`, the odd part of `1 + q ^ e` is at least `5` (`≥ 5` when
`Even e`, `≥ 7` when `Odd e`). -/
lemma odd_part_one_add_ppow_ge_five {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he2 : 2 ≤ e) :
    5 ≤ (1 + q ^ e) / 2 ^ (1 + q ^ e).factorization 2 := by
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq3 : 3 ≤ q := by omega
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hpos : 1 + q ^ e ≠ 0 := by positivity
  obtain ⟨hmul, hu_odd⟩ := two_split_pos hpos
  let b := (1 + q ^ e).factorization 2
  let u := (1 + q ^ e) / 2 ^ b
  change 5 ≤ u
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨m, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hq_sq_mod4 : (q ^ 2) % 4 = 1 := by
      have hqm : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hqm with h | h <;> simp [sq, Nat.mul_mod, h]
    have hpow_eq : q ^ (k + k) = (q ^ 2) ^ k := by ring
    have hmod4 : (1 + q ^ (k + k)) % 4 = 2 := by
      have h1 := mod4_pow_eq1 (q ^ 2) hq_sq_mod4 k
      rw [hpow_eq]; omega
    have hb_le1 : b ≤ 1 := by
      by_contra! hb2
      have h4 : 4 ∣ 2 ^ b := by
        obtain ⟨t, hbt⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
        rw [hbt, pow_add]
        exact dvd_mul_left 4 (2 ^ t)
      have h4' : 4 ∣ 1 + q ^ (k + k) := hmul ▸ dvd_mul_of_dvd_left h4 u
      omega
    have h9 : 9 ≤ q ^ (k + k) := by
      have := (Nat.pow_le_pow_left hq3 (k + k)).trans'
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k + k))
      simpa using this
    have h2b_le : 2 ^ b ≤ 2 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb_le1
    have h10 : 10 ≤ 2 ^ b * u := by
      change 10 ≤ 2 ^ (1 + q ^ (k + k)).factorization 2 *
        ((1 + q ^ (k + k)) / 2 ^ (1 + q ^ (k + k)).factorization 2)
      rw [hmul]; omega
    nlinarith
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨w, hw_eq, hw_odd, hw_ge⟩ := odd_pow_add_one_factor q hq_odd hq3 m
    have hw7 : 7 ≤ w := hw_ge hm1
    have hw_dvd_prod : w ∣ 2 ^ b * u := by
      refine ⟨1 + q, ?_⟩
      change 2 ^ (1 + q ^ (2 * m + 1)).factorization 2 *
        ((1 + q ^ (2 * m + 1)) / 2 ^ (1 + q ^ (2 * m + 1)).factorization 2) = w * (1 + q)
      rw [hmul, ← hw_eq, mul_comm]
    have hcop : Nat.Coprime w (2 ^ b) :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hw_odd)).pow_right b
    have hw_dvd_u : w ∣ u := hcop.dvd_of_dvd_mul_left hw_dvd_prod
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by
      have hodd : u % 2 = 1 := hu_odd
      rw [h] at hodd
      norm_num at hodd
    have hle := Nat.le_of_dvd hu_pos hw_dvd_u
    omega

/-- Repeated odd prime factors have odd-part cofactor `≥ 5` and feed an odd prime factor `r ≠ q` of `n`. -/
lemma repeated_odd_cofactor_ge_five {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq_mem : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)) :
    5 ≤ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
    ∃ r ∈ n.primeFactors.erase 2, r ≠ q ∧
      r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
      2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q := by
  obtain ⟨hq_pf, hq2, he2⟩ := Finset.mem_filter.mp hq_mem
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  let e := n.factorization q
  let b := (1 + q ^ e).factorization 2
  let u := (1 + q ^ e) / 2 ^ b
  have hu5 : 5 ≤ u := odd_part_one_add_ppow_ge_five hqP hq2 he2
  obtain ⟨hmul, hu_odd⟩ := two_split_pos (by positivity : 1 + q ^ e ≠ 0)
  refine ⟨hu5, ?_⟩
  let r := u.minFac
  have hrP : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
  have hr_ne2 : r ≠ 2 := by
    intro h2
    have h2u : 2 ∣ u := h2 ▸ hr_dvd_u
    have hodd : u % 2 = 1 := hu_odd
    omega
  have hr_dvd_shift : r ∣ 1 + q ^ e := by
    rw [← hmul]
    exact dvd_mul_of_dvd_right hr_dvd_u (2 ^ b)
  have hr_ne_q : r ≠ q := by
    intro hrq
    have hq_dvd_pow : q ∣ q ^ e := dvd_pow_self q (by dsimp [e]; omega)
    have hq_dvd_1 : q ∣ 1 := by
      have h1 : q ∣ 1 + q ^ e := hrq ▸ hr_dvd_shift
      exact (Nat.dvd_add_left hq_dvd_pow).mp h1
    have hq2_le := hqP.two_le
    have hle1 := Nat.le_of_dvd (by decide) hq_dvd_1
    omega
  have hshift_dvd_2n : 1 + q ^ e ∣ 2 * n := by
    rw [← balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hq_pf
  have hr_dvd_2n : r ∣ 2 * n := hr_dvd_shift.trans hshift_dvd_2n
  have hr_cop2 : Nat.Coprime r 2 := hrP.coprime_iff_not_dvd.mpr fun h2 =>
    hr_ne2 ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp h2)
  have hr_dvd_n : r ∣ n := hr_cop2.dvd_of_dvd_mul_left hr_dvd_2n
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hr_dvd_n, hn.2.ne'⟩
  have hle_u : r ≤ u := Nat.le_of_dvd (by omega) hr_dvd_u
  have hmul_le : 2 ^ b * r ≤ 1 + q ^ e := by
    rw [← hmul]
    exact Nat.mul_le_mul_left (2 ^ b) hle_u
  exact ⟨r, Finset.mem_erase.mpr ⟨hr_ne2, hr_pf⟩, hr_ne_q, hr_dvd_u, hmul_le⟩

/-- The product of odd parts `(1 + q ^ v_q(n)) / 2 ^ b_q` over `R₂(n)` divides `n / 2 ^ v_2(n)`. -/
lemma repeated_odd_parts_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    let m := n / 2 ^ n.factorization 2
    (∏ q ∈ R₂,
      ((1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2)) ∣ m ∧
    5 ^ R₂.card ≤ m := by
  intro R₂ m
  obtain ⟨_, hnm, hm_odd⟩ := unitary_perfect_even_decomp hn
  let uOf : ℕ → ℕ := fun q =>
    (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2
  let bOf : ℕ → ℕ := fun q => (1 + q ^ n.factorization q).factorization 2
  have hR_sub : R₂ ⊆ n.primeFactors := Finset.filter_subset _ _
  have hsub_dvd : (∏ q ∈ R₂, (1 + q ^ n.factorization q)) ∣ 2 * n := by
    rw [← balance_eq hn]
    exact Finset.prod_dvd_prod_of_subset R₂ n.primeFactors _ hR_sub
  have hsplit_eq : ∀ q ∈ R₂, 2 ^ bOf q * uOf q = 1 + q ^ n.factorization q :=
    fun q _ => (two_split_pos (by positivity)).1
  have hu_odd_all : ∀ q ∈ R₂, uOf q % 2 = 1 :=
    fun q _ => (two_split_pos (by positivity)).2
  have hu_prod_dvd_sub : (∏ q ∈ R₂, uOf q) ∣ ∏ q ∈ R₂, (1 + q ^ n.factorization q) := by
    refine ⟨∏ q ∈ R₂, 2 ^ bOf q, ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [mul_comm, hsplit_eq q hq]
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * m := by
    calc
      2 * n = 2 * (2 ^ n.factorization 2 * m) := by rw [hnm]
      _ = 2 ^ (n.factorization 2 + 1) * m := by rw [pow_succ']; ring
  have hdvd_mul : (∏ q ∈ R₂, uOf q) ∣ 2 ^ (n.factorization 2 + 1) * m := by
    rw [← h2n_eq]
    exact hu_prod_dvd_sub.trans hsub_dvd
  have hcop2 : Nat.Coprime (∏ q ∈ R₂, uOf q) (2 ^ (n.factorization 2 + 1)) := by
    refine (Nat.Coprime.prod_left fun q hq => ?_).pow_right _
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (hu_odd_all q hq))
  have hdvd_m : (∏ q ∈ R₂, uOf q) ∣ m := hcop2.dvd_of_dvd_mul_left hdvd_mul
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by
    have hodd : m % 2 = 1 := hm_odd
    rw [h] at hodd
    norm_num at hodd
  have h5_le : 5 ^ R₂.card ≤ ∏ q ∈ R₂, uOf q := by
    calc
      5 ^ R₂.card = ∏ _q ∈ R₂, 5 := by simp
      _ ≤ ∏ q ∈ R₂, uOf q :=
        Finset.prod_le_prod' fun q hq => (repeated_odd_cofactor_ge_five hn hq).1
  exact ⟨hdvd_m, h5_le.trans (Nat.le_of_dvd hm_pos hdvd_m)⟩

/-- If `2 ≤ n.factorization 2`, `3 / 2 < (1 + 1 / 2^a) * ∏_{p ∈ S₁} (1 + 1 / p)`, and `S₁.card = 1`,
then `S₁ = {3}`. -/
lemma singleton_simple_eq_three {n : ℕ}
    (ha2 : 2 ≤ n.factorization 2)
    (hprod : (3 / 2 : ℚ) < (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + 1 / (p : ℚ)))
    (hcard1 : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card = 1) :
    n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) = {3} := by
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hp_mem : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    rw [hp_eq]; exact Finset.mem_singleton_self p
  obtain ⟨hp_pf, hp_ne2, _⟩ := Finset.mem_filter.mp hp_mem
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_ge2 : 2 ≤ p := hpP.two_le
  have hp_ge3 : 3 ≤ p := by omega
  have h4_le : (4 : ℚ) ≤ ((2 ^ n.factorization 2 : ℕ) : ℚ) := by
    have hnat : 2 ^ 2 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) ha2
    exact_mod_cast hnat
  have h2_fac_le : 1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ) ≤ 5 / 4 := by
    have hdiv : 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4_le
    linarith
  rw [hp_eq, Finset.prod_singleton] at hprod
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have h1p_pos : (0 : ℚ) < 1 + 1 / (p : ℚ) := by positivity
  have hgt_65 : (6 / 5 : ℚ) < 1 + 1 / (p : ℚ) := by
    have hmul_le : (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) * (1 + 1 / (p : ℚ)) ≤
        (5 / 4 : ℚ) * (1 + 1 / (p : ℚ)) :=
      mul_le_mul_of_nonneg_right h2_fac_le h1p_pos.le
    linarith
  have h1p_gt : (1 / 5 : ℚ) < 1 / (p : ℚ) := by linarith
  have hp_lt5_q : (p : ℚ) < 5 := by
    have h := (one_div_lt_one_div (by norm_num : (0 : ℚ) < 5) hp_pos_q).mp h1p_gt
    exact h
  have hp_lt5 : p < 5 := by exact_mod_cast hp_lt5_q
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp_ne2)
  have hp3 : p = 3 := by omega
  rw [hp_eq, hp3]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4.H2 := by
  rintro ⟨_, h1_perf⟩ ⟨K₂, h2⟩
  refine ⟨K₂, fun n hn => ?_⟩
  obtain ⟨ha1, hnm, hm_odd⟩ := unitary_perfect_even_decomp hn
  obtain ⟨hprod, hS1_ne⟩ := h1_perf n hn
  obtain ⟨hdvd_m, h5_pow⟩ := repeated_odd_parts_dvd_odd_part hn
  exact h2 n hn ha1 hnm hm_odd hS1_ne hprod
    (fun ha2 hc1 => singleton_simple_eq_three ha2 hprod hc1)
    hdvd_m h5_pow (fun q hq => repeated_odd_cofactor_ge_five hn hq)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R4
