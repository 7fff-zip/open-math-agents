import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3

-- Reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R2 of step Erdos1052.erdos_1052.R6.H2.R3.H2
-- Credit: @TheBarLab

/-!
# Exact 2-Adic Excess Law and Simple-3 Rigidity Split for `Erdos1052.R6.H2.R3.H2`

We reduce `OMA.R_Erdos1052_erdos_1052_R6_H2_R3.H2` (finiteness of unitary perfect numbers `n`
divisible by `3` with `5 ≤ n.primeFactors.card`) by proving unconditionally:

1. **Exact 2-adic conservation and `3 mod 4` odd-exponent excess bound**
   (`upc_two_adic_conservation`, `upc_mod4_three_excess_bound`):
   `∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = padicValNat 2 n + 1`,
   and since every prime `p ≡ 3 (mod 4)` with odd exponent satisfies `4 ∣ 1 + p ^ e`,
   `(n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ padicValNat 2 n + 1`.
   In particular, `5 ≤ n.primeFactors.card` implies `3 ≤ padicValNat 2 n`, and whenever
   `n.factorization 3 = 1` it forces `4 ≤ padicValNat 2 n`.
2. **Simple-3 exact 3-adic rigidity** (`upc_simple_three_rigidity`):
   When `n.factorization 3 = 1`, Graham's 3-adic conservation law forces a sharp parity dichotomy on
   `a = padicValNat 2 n`:
   - If `Odd a`, then `¬ 3 ∣ a` (since `3 ∣ a` with `Odd a` forces `9 ∣ 2 ^ a + 1`) and every odd
     prime `p ∣ n` other than `3` satisfies `p ^ n.factorization p % 3 = 1`.
   - If `Even a`, there is an odd prime `q ∣ n` (`q ≠ 2, 3`) with `q % 3 = 2`,
     `Odd (n.factorization q)`, `(1 + q ^ n.factorization q).factorization 3 = 1`, and every other
     odd prime `p ∣ n` (`p ≠ 2, 3, q`) satisfies `p ^ n.factorization p % 3 = 1`.

This splits `OMA.R_Erdos1052_erdos_1052_R6_H2_R3.H2` into three genuine pieces:
- `H1`: Subbarao–Warren finiteness at bounded 2-adic valuation for `3 ∣ n` and `5 ≤ ω(n)`.
- `H2`: Uniform bound on `padicValNat 2 n` in the simple-3 regime `n.factorization 3 = 1`, equipped
  with `4 ≤ padicValNat 2 n`, the `3 mod 4` 2-adic excess inequality, and the exact parity rigidity.
- `H3`: Uniform bound on `padicValNat 2 n` in the higher-3 regime `2 ≤ n.factorization 3`, equipped
  with `3 ≤ padicValNat 2 n`, simultaneous 2-adic and 3-adic conservation, and the `3 mod 4` excess bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2

open scoped BigOperators Classical
open Finset
open OMA.R_Erdos1052_erdos_1052_R6_H2_R3 (upc_formula)

/-- Subbarao–Warren finiteness at bounded 2-adic valuation for `3 ∣ n` and `5 ≤ ω(n)`. -/
def H1 : Prop :=
  ∀ A : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ 5 ≤ n.primeFactors.card ∧
    padicValNat 2 n ≤ A}.Finite

/-- Simple-3 regime (`v_3(n) = 1`): uniform bound on `v_2(n)` equipped with `4 ≤ v_2(n)`,
the 2-adic `3 mod 4` excess inequality, and the exact parity-split 3-adic rigidity law. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 = 1 → 5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n →
    (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((Odd (padicValNat 2 n) ∧ ¬ 3 ∣ padicValNat 2 n ∧
        ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ^ n.factorization p % 3 = 1) ∨
     (Even (padicValNat 2 n) ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ Odd (n.factorization q) ∧
          (1 + q ^ n.factorization q).factorization 3 = 1 ∧
          ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ q → p ^ n.factorization p % 3 = 1)) →
    padicValNat 2 n ≤ A

/-- Higher-3 regime (`2 ≤ v_3(n)`): uniform bound on `v_2(n)` equipped with `3 ≤ v_2(n)`,
exact 2-adic and 3-adic conservation laws, and the 2-adic `3 mod 4` excess inequality. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 3 ≤ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      padicValNat 2 n + 1 →
    (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    padicValNat 2 n ≤ A

private lemma pow_mod_three_eq_one_of_mod_one {p k : ℕ} (hp : p % 3 = 1) :
    p ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma pow_mod_three_of_mod_two_even {p k : ℕ} (hp : p % 3 = 2) (hk : Even k) :
    p ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  rw [← two_mul, pow_mul]
  exact pow_mod_three_eq_one_of_mod_one hsq

private lemma pow_mod_three_of_mod_two_odd {p k : ℕ} (hp : p % 3 = 2) (hk : Odd k) :
    p ^ k % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hk
  have hev : p ^ (2 * m) % 3 = 1 := pow_mod_three_of_mod_two_even hp ⟨m, by ring⟩
  rw [pow_succ, Nat.mul_mod, hev, hp]

private lemma three_dvd_one_add_pow_of_mod3_eq2_odd {p k : ℕ} (hp : p % 3 = 2) (hk : Odd k) :
    3 ∣ 1 + p ^ k := by
  have hm := pow_mod_three_of_mod_two_odd hp hk
  omega

private lemma four_dvd_one_add_pow_of_mod4_eq3_odd {p k : ℕ} (hp : p % 4 = 3) (hk : Odd k) :
    4 ∣ 1 + p ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : p ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  have hev : ∀ j : ℕ, (p ^ 2) ^ j % 4 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hpow : p ^ (2 * m + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, hev m, hp]
  omega

/-- Exact 2-adic conservation law for unitary perfect numbers with `1 ≤ padicValNat 2 n`. -/
lemma upc_two_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      padicValNat 2 n + 1 := by
  have hpos := hn.2
  have hbal := upc_formula hn
  have hfact_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2in : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact_eq]
    omega
  have h2ndvd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  rw [← Finset.mul_prod_erase n.primeFactors _ h2in] at hbal
  have hv := congrArg (fun m : ℕ => m.factorization 2) hbal
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2ndvd, zero_add,
    Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, hfact_eq, add_comm] at hv
  exact hv

/-- Subbarao–Warren 2-adic excess bound for odd prime powers `p ≡ 3 (mod 4)` with odd exponent. -/
lemma upc_mod4_three_excess_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 := by
  set S := n.primeFactors.erase 2
  set T := n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hTS : T ⊆ S := by
    intro p hp
    obtain ⟨hppf, hp4, _⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_erase.mpr ⟨?_, hppf⟩
    rintro rfl
    norm_num at hp4
  have hterm : ∀ p ∈ S, (1 + if p ∈ T then 1 else 0) ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp
    by_cases hpT : p ∈ T
    · rw [if_pos hpT]
      obtain ⟨_, hp4, hodd⟩ := Finset.mem_filter.mp hpT
      have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
        simpa using four_dvd_one_add_pow_of_mod4_eq3_odd hp4 hodd
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
    · rw [if_neg hpT, add_zero]
      have hodd : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hppf).odd_of_ne_two hp2).pow
      have h2 : 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨t, ht⟩ := hodd
        exact ⟨t + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2
  have hsum_ind : ∑ p ∈ S, (if p ∈ T then (1 : ℕ) else 0) = T.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTS]
    simp
  have hcons := upc_two_adic_conservation hn ha1
  calc S.card + T.card
      = (∑ _p ∈ S, (1 : ℕ)) + ∑ p ∈ S, (if p ∈ T then (1 : ℕ) else 0) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_ind]
    _ = ∑ p ∈ S, (1 + if p ∈ T then 1 else 0) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := Finset.sum_le_sum hterm
    _ = padicValNat 2 n + 1 := hcons

/-- In `v_3(n) = 1`, exact 3-adic conservation forces a sharp parity dichotomy on `padicValNat 2 n`. -/
lemma upc_simple_three_rigidity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n)
    (hf3 : n.factorization 3 = 1)
    (hcons3 : (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3) :
    (Odd (padicValNat 2 n) ∧ ¬ 3 ∣ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ^ n.factorization p % 3 = 1) ∨
    (Even (padicValNat 2 n) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ Odd (n.factorization q) ∧
        (1 + q ^ n.factorization q).factorization 3 = 1 ∧
        ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ q → p ^ n.factorization p % 3 = 1) := by
  have hfact2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2in : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact2]
    omega
  have h2in3 : 2 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h2in⟩
  rw [hf3] at hcons3
  have pow_eq_one_of_f3_zero : ∀ p ∈ n.primeFactors, p ≠ 3 →
      (1 + p ^ n.factorization p).factorization 3 = 0 → p ^ n.factorization p % 3 = 1 := by
    intro p hppf hp3 hzero
    have hpp := Nat.prime_of_mem_primeFactors hppf
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnd : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h).symm
      omega
    rcases hmod with hp1 | hp2
    · exact pow_mod_three_eq_one_of_mod_one hp1
    · rcases Nat.even_or_odd (n.factorization p) with hev | hodd
      · exact pow_mod_three_of_mod_two_even hp2 hev
      · exfalso
        have hd3 := three_dvd_one_add_pow_of_mod3_eq2_odd hp2 hodd
        have hpos := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp hd3
        omega
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · right
    refine ⟨hev, ?_⟩
    have h2mod : (1 + 2 ^ n.factorization 2).factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpow : 2 ^ n.factorization 2 % 3 = 1 := by
        rw [hfact2]
        exact pow_mod_three_of_mod_two_even (by decide) hev
      omega
    have hex : ∃ q ∈ n.primeFactors.erase 3, (1 + q ^ n.factorization q).factorization 3 ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero h] at hcons3
      omega
    obtain ⟨q, hq3, hqnz⟩ := hex
    obtain ⟨hq_ne3, hqpf⟩ := Finset.mem_erase.mp hq3
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      exact hqnz h2mod
    have hq_le : (1 + q ^ n.factorization q).factorization 3 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun p => (1 + p ^ n.factorization p).factorization 3)
        (fun _ _ => Nat.zero_le _) hq3
      omega
    have hq_eq1 : (1 + q ^ n.factorization q).factorization 3 = 1 := by omega
    have hrest_zero : ∀ p ∈ (n.primeFactors.erase 3).erase q,
        (1 + p ^ n.factorization p).factorization 3 = 0 := by
      have hsum_split : (1 + q ^ n.factorization q).factorization 3 +
          ∑ p ∈ (n.primeFactors.erase 3).erase q, (1 + p ^ n.factorization p).factorization 3 = 1 := by
        rw [Finset.add_sum_erase (s := n.primeFactors.erase 3)
          (f := fun p => (1 + p ^ n.factorization p).factorization 3) hq3, hcons3]
      have hsum0 : ∑ p ∈ (n.primeFactors.erase 3).erase q,
          (1 + p ^ n.factorization p).factorization 3 = 0 := by omega
      exact fun p hp => (Finset.sum_eq_zero_iff.mp hsum0) p hp
    have hq_dvd3 : 3 ∣ 1 + q ^ n.factorization q :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have hqmod3 : q % 3 = 2 := by
      have hnd : ¬ 3 ∣ q := fun h => hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h).symm
      by_contra hne
      have hq1 : q % 3 = 1 := by omega
      have := pow_mod_three_eq_one_of_mod_one (k := n.factorization q) hq1
      omega
    have hqodd : Odd (n.factorization q) := by
      rcases Nat.even_or_odd (n.factorization q) with hevq | hoddq
      · exfalso
        have := pow_mod_three_of_mod_two_even hqmod3 hevq
        omega
      · exact hoddq
    refine ⟨q, hqpf, hq_ne2, hq_ne3, hqmod3, hqodd, hq_eq1, ?_⟩
    intro p hppf hp2 hp3 hpq
    have hpmem : p ∈ (n.primeFactors.erase 3).erase q :=
      Finset.mem_erase.mpr ⟨hpq, Finset.mem_erase.mpr ⟨hp3, hppf⟩⟩
    exact pow_eq_one_of_f3_zero p hppf hp3 (hrest_zero p hpmem)
  · left
    have h2dvd3 : 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hfact2]
      exact three_dvd_one_add_pow_of_mod3_eq2_odd (by decide) hodd
    have h2ge1 : 1 ≤ (1 + 2 ^ n.factorization 2).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h2dvd3
    have h2le1 : (1 + 2 ^ n.factorization 2).factorization 3 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun p => (1 + p ^ n.factorization p).factorization 3)
        (fun _ _ => Nat.zero_le _) h2in3
      omega
    have h2eq1 : (1 + 2 ^ n.factorization 2).factorization 3 = 1 := by omega
    have hnot3a : ¬ 3 ∣ padicValNat 2 n := by
      intro h3a
      obtain ⟨m, hm⟩ := h3a
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | hmo
        · exfalso
          obtain ⟨j, hj⟩ := hodd
          omega
        · exact hmo
      have h9 : 3 ^ 2 ∣ 1 + 2 ^ n.factorization 2 := by
        have hdiv := hm_odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1
        rw [one_pow, ← pow_mul, ← hm, ← hfact2] at hdiv
        rw [add_comm 1 (2 ^ n.factorization 2)]
        simpa using hdiv
      have hge2 : 2 ≤ (1 + 2 ^ n.factorization 2).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h9
      omega
    have hrest_zero : ∀ p ∈ (n.primeFactors.erase 3).erase 2,
        (1 + p ^ n.factorization p).factorization 3 = 0 := by
      have hsum_split : (1 + 2 ^ n.factorization 2).factorization 3 +
          ∑ p ∈ (n.primeFactors.erase 3).erase 2, (1 + p ^ n.factorization p).factorization 3 = 1 := by
        rw [Finset.add_sum_erase (s := n.primeFactors.erase 3)
          (f := fun p => (1 + p ^ n.factorization p).factorization 3) h2in3, hcons3]
      have hsum0 : ∑ p ∈ (n.primeFactors.erase 3).erase 2,
          (1 + p ^ n.factorization p).factorization 3 = 0 := by omega
      exact fun p hp => (Finset.sum_eq_zero_iff.mp hsum0) p hp
    refine ⟨hodd, hnot3a, ?_⟩
    intro p hppf hp2 hp3
    have hpmem : p ∈ (n.primeFactors.erase 3).erase 2 :=
      Finset.mem_erase.mpr ⟨hp2, Finset.mem_erase.mpr ⟨hp3, hppf⟩⟩
    exact pow_eq_one_of_f3_zero p hppf hp3 (hrest_zero p hpmem)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3
  refine (h1 (max A2 A3)).subset ?_
  rintro n ⟨hn, h3dvd, hcard5, ha1, hseed, hoddcap, hcons3, _⟩
  refine ⟨hn, h3dvd, hcard5, ?_⟩
  have hpos := hn.2
  have h2in : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
    omega
  have h3in : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
  have hf3_pos : 1 ≤ n.factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hpos.ne' h3dvd
  have herase_card : 4 ≤ (n.primeFactors.erase 2).card := by
    rw [Finset.card_erase_of_mem h2in]
    omega
  have hcons2 := upc_two_adic_conservation hn ha1
  have hexcess := upc_mod4_three_excess_bound hn ha1
  have ha3 : 3 ≤ padicValNat 2 n := by omega
  rcases eq_or_lt_of_le hf3_pos with hf3_eq1 | hf3_gt1
  · have hf3_1 : n.factorization 3 = 1 := hf3_eq1.symm
    have h3memT : 3 ∈ n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) :=
      Finset.mem_filter.mpr ⟨h3in, by decide, by rw [hf3_1]; exact odd_one⟩
    have hTpos : 1 ≤ (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card :=
      Finset.card_pos.mpr ⟨3, h3memT⟩
    have ha4 : 4 ≤ padicValNat 2 n := by omega
    have hrig := upc_simple_three_rigidity hn ha1 hf3_1 hcons3
    exact (hA2 n hn hf3_1 hcard5 ha4 hseed hexcess hrig).trans (le_max_left A2 A3)
  · have hf3_2 : 2 ≤ n.factorization 3 := by omega
    exact (hA3 n hn hf3_2 hcard5 ha3 hseed hcons2 hexcess hcons3).trans (le_max_right A2 A3)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2
