import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5

/-!
# Exact 2-adic parity jump, odd cofactor injection, 8/7 core bounds, and ternary R₃ split

Reduction `Erdos1052.erdos_1052.R2.H1.R5.H2.R1` of
`Erdos1052.erdos_1052.R2.H1.R5.H2` (uniform upper bounds `(B₁, B₃)` on the `1 mod 4` and
`3 mod 4` repeated odd cores `c₁(n)` and `c₃(n)` of unitary perfect numbers `n` with
`4 ≤ |S₁(n)|`).

Unconditionally proved inside this reduction:
1. **Exact `1 mod 4` 2-adic valuation and odd cofactor divisibility (`val_two_of_mod_four_eq_two`,
   `c1_odd_half_dvd`):**
   Every `p ∈ R₁(n)` satisfies `(1 + p ^ v_p(n)) % 4 = 2`, hence `(1 + p ^ v_p(n)).factorization 2 = 1`,
   `(∏ p ∈ R₁(n), (1 + p ^ v_p(n))).factorization 2 = R₁(n).card`, and `(1 + p ^ v_p(n)) / 2` is an
   odd divisor of `n` at least `13` and coprime to `p`.
2. **Sharp `8 / 7` convergent abundance ceiling on `c₁(n)` (`core_abundance_no_three`):**
   Since every prime `p ≡ 1 (mod 4)` satisfies `5 ≤ p` and `2 ≤ v_p(n)` on `R₁(n)`, the odd-square
   telescoping tail at threshold `5` yields `7 * (∏ p ∈ R₁(n), (1 + p ^ v_p(n))) ≤ 8 * c₁(n)`.
3. **`3 mod 4` odd-exponent 2-adic jump and strengthened 2-adic conservation
   (`four_dvd_one_add_pow_of_three_mod_four_odd`, `strengthened_two_adic_conservation`):**
   Every `p ∈ R₃(n)` with `Odd (v_p(n))` satisfies `4 ∣ 1 + p ^ v_p(n)` (absorbing at least two
   factors of `2`), upgrading the 2-adic budget to
   `|S₁(n)| + |R₁(n)| + |R₃(n)| + |{p ∈ R₃(n) | Odd (v_p(n))}| ≤ v_2(n) + 1`.
4. **Ternary `R₃(n)` dichotomy (`3 ∉ R₃(n)` vs `3 ∈ R₃(n)`):**
   - In `H1` (`3 ∉ R₃(n)`), `n.factorization 3 ≤ 1` (`9 ∤ n`) and BOTH cores satisfy the sharp
     `8 / 7` ceiling (`7 * σ*(c₁) ≤ 8 * c₁` and `7 * σ*(c₃) ≤ 8 * c₃`).
   - In `H2` (`3 ∈ R₃(n)`), `2 ≤ n.factorization 3` while `7 * σ*(c₁) ≤ 8 * c₁` and
     `63 * σ*(c₃) ≤ 80 * c₃`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (odd_square_tail)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5 (balance_eq)

lemma val_two_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    m.factorization 2 = 1 := by
  have hm_ne : m ≠ 0 := by omega
  have hdvd2 : 2 ∣ m := by omega
  have hndvd4 : ¬ 4 ∣ m := by omega
  obtain ⟨k, rfl⟩ := hdvd2
  have hk_ne : k ≠ 0 := by omega
  have hk_odd : ¬ 2 ∣ k := fun ⟨j, hj⟩ => hndvd4 ⟨j, by omega⟩
  rw [Nat.factorization_mul (by decide) hk_ne]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hk_odd]

lemma prod_val_two_of_mod_four_eq_two (E : Finset ℕ) (f : ℕ → ℕ)
    (hmod : ∀ p ∈ E, (1 + p ^ f p) % 4 = 2) :
    (∏ p ∈ E, (1 + p ^ f p)).factorization 2 = E.card := by
  rw [Nat.factorization_prod (fun p _ => by positivity)]
  simp only [Finsupp.finsetSum_apply]
  calc
    ∑ p ∈ E, (1 + p ^ f p).factorization 2 = ∑ _p ∈ E, 1 :=
      Finset.sum_congr rfl fun p hp => val_two_of_mod_four_eq_two (hmod p hp)
    _ = E.card := by simp

lemma four_dvd_one_add_pow_of_three_mod_four_odd {p e : ℕ}
    (hp : p % 4 = 3) (he : Odd e) :
    4 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hpow : p ^ (2 * k + 1) % 4 = 3 := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, Nat.mul_mod p p 4, hp]
  omega

lemma five_le_of_prime_ne_two_three {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    5 ≤ q := by
  have hge2 := hq.two_le
  have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
  omega

lemma two_le_val_of_mem_primeFactors_ne_one {n p : ℕ}
    (hp : p ∈ n.primeFactors) (hne1 : n.factorization p ≠ 1) :
    2 ≤ n.factorization p := by
  obtain ⟨hp_prime, hp_dvd, hn_ne⟩ := Nat.mem_primeFactors.mp hp
  have hpos : 0 < n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime hn_ne hp_dvd
  omega

lemma nat_mul_prod_one_add_le_of_rat_bound (E : Finset ℕ) (f : ℕ → ℕ) (A B : ℕ)
    (hpos : ∀ q ∈ E, 0 < q) (hA : 0 < A)
    (hrat : (∏ q ∈ E, (1 + ((q : ℚ) ^ f q)⁻¹)) ≤ (B : ℚ) / (A : ℚ)) :
    A * (∏ q ∈ E, (1 + q ^ f q)) ≤ B * (∏ q ∈ E, q ^ f q) := by
  have hden_pos : (0 : ℚ) < ∏ q ∈ E, (q : ℚ) ^ f q :=
    Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast hpos q hq) _
  have hA_pos : (0 : ℚ) < A := by exact_mod_cast hA
  have hquot : ∀ q ∈ E, 1 + ((q : ℚ) ^ f q)⁻¹ =
      (1 + (q : ℚ) ^ f q) / ((q : ℚ) ^ f q) := by
    intro q hq
    have hq0 : (0 : ℚ) < (q : ℚ) ^ f q := pow_pos (by exact_mod_cast hpos q hq) _
    field_simp [hq0.ne']
    ring
  rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib,
    div_le_div_iff₀ hden_pos hA_pos] at hrat
  have hcast : ((A * ∏ q ∈ E, (1 + q ^ f q) : ℕ) : ℚ) ≤
      ((B * ∏ q ∈ E, q ^ f q : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hcast

lemma core_abundance_no_three (E : Finset ℕ) (f : ℕ → ℕ)
    (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ 2 ≤ f q) :
    7 * (∏ q ∈ E, (1 + q ^ f q)) ≤ 8 * (∏ q ∈ E, q ^ f q) := by
  apply nat_mul_prod_one_add_le_of_rat_bound E f 7 8
    (fun q hq => (hE q hq).1.pos) (by decide)
  have hstep : (∏ q ∈ E, (1 + ((q : ℚ) ^ f q)⁻¹)) ≤ ∏ q ∈ E, (1 + ((q : ℚ) ^ 2)⁻¹) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
    obtain ⟨hp, _, _, hf2⟩ := hE q hq
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hp.pos
    have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hp.pos
    exact add_le_add_right (inv_anti₀ (sq_pos_of_pos hq0) (pow_le_pow_right₀ hq1 hf2)) 1
  have htail := odd_square_tail E 5 (by decide) fun q hq => by
    obtain ⟨hp, h2, h3, _⟩ := hE q hq
    exact ⟨five_le_of_prime_ne_two_three hp h2 h3, hp.odd_of_ne_two h2⟩
  refine hstep.trans (htail.trans ?_)
  norm_num

lemma core_abundance_with_three (E : Finset ℕ) (f : ℕ → ℕ)
    (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2 ∧ 2 ≤ f q) (h3 : 3 ∈ E) :
    63 * (∏ q ∈ E, (1 + q ^ f q)) ≤ 80 * (∏ q ∈ E, q ^ f q) := by
  have htail : 7 * (∏ q ∈ E.erase 3, (1 + q ^ f q)) ≤
      8 * (∏ q ∈ E.erase 3, q ^ f q) := by
    apply core_abundance_no_three
    intro q hq
    obtain ⟨hne3, hqE⟩ := Finset.mem_erase.mp hq
    obtain ⟨hp, h2, hf2⟩ := hE q hqE
    exact ⟨hp, h2, hne3, hf2⟩
  have hf3 : 2 ≤ f 3 := (hE 3 h3).2.2
  have hpow9 : 9 ≤ 3 ^ f 3 := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ f 3 := Nat.pow_le_pow_right (by decide) hf3
  have h3factor : 9 * (1 + 3 ^ f 3) ≤ 10 * 3 ^ f 3 := by omega
  have hmul := Nat.mul_le_mul h3factor htail
  have hp1 := Finset.mul_prod_erase E (fun q => 1 + q ^ f q) h3
  have hp2 := Finset.mul_prod_erase E (fun q => q ^ f q) h3
  calc
    63 * (∏ q ∈ E, (1 + q ^ f q))
      = (9 * (1 + 3 ^ f 3)) * (7 * ∏ q ∈ E.erase 3, (1 + q ^ f q)) := by
          rw [← hp1]; ring
    _ ≤ (10 * 3 ^ f 3) * (8 * ∏ q ∈ E.erase 3, q ^ f q) := hmul
    _ = 80 * (∏ q ∈ E, q ^ f q) := by
          rw [← hp2]; ring

lemma c1_odd_half_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp_mem : p ∈ n.primeFactors) (hp_ne2 : p ≠ 2) (hfac_ne1 : n.factorization p ≠ 1)
    (hp_mod4 : p % 4 = 1) :
    let m := (1 + p ^ n.factorization p) / 2
    13 ≤ m ∧ m % 2 = 1 ∧ m ∣ n ∧ Nat.Coprime p m := by
  intro m
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_ne3 : p ≠ 3 := by omega
  have hp5 : 5 ≤ p := five_le_of_prime_ne_two_three hp_prime hp_ne2 hp_ne3
  have he2 : 2 ≤ n.factorization p := two_le_val_of_mem_primeFactors_ne_one hp_mem hfac_ne1
  have hpow25 : 25 ≤ p ^ n.factorization p := by
    calc 25 = 5 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he2
  have hmod4 : (1 + p ^ n.factorization p) % 4 = 2 :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R5.mod4_one_unitary_factor_mod4 hp_mod4 _
  have h2m : 2 * m = 1 + p ^ n.factorization p := by
    dsimp only [m]
    omega
  have hm13 : 13 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  have hdvd_prod : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← balance_eq hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp_mem
  have hm_dvd_n : m ∣ n := by
    rw [← h2m] at hdvd_prod
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_prod
  have hcop : Nat.Coprime p m := by
    rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
    intro hpm
    have hp_dvd_sum : p ∣ 1 + p ^ n.factorization p := by
      rw [← h2m]
      exact dvd_mul_of_dvd_right hpm 2
    have hp_dvd_pow : p ∣ p ^ n.factorization p :=
      dvd_pow_self p (by omega : n.factorization p ≠ 0)
    have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_left hp_dvd_pow).mp hp_dvd_sum
    exact hp_prime.not_dvd_one hp_dvd_one
  exact ⟨hm13, hm_odd, hm_dvd_n, hcop⟩

lemma strengthened_two_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha3 : 3 ≤ n.factorization 2) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)).card +
      (n.primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 := by
  have hn_ne : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      dvd_trans (dvd_pow_self 2 (by omega)) (Nat.ordProj_dvd n 2), hn_ne⟩
  have hbal := congrArg (fun k => k.factorization 2) (balance_eq hn)
  rw [Nat.factorization_prod (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn_ne] at hbal
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hbal
  rw [← Finset.add_sum_erase _ _ h2mem] at hbal
  have hv2_zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]
    omega
  rw [hv2_zero, zero_add] at hbal
  let OddP := n.primeFactors.erase 2
  let R3odd := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
  have hR3odd_sub : R3odd ⊆ OddP := by
    intro p hp
    obtain ⟨hmem, hne2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hne2, hmem⟩
  have hge1 : ∀ p ∈ OddP, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hne2, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hne2)
    have hpow_odd : p ^ n.factorization p % 2 = 1 := by
      induction n.factorization p with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hodd]
    have hdvd2 : 2 ∣ 1 + p ^ n.factorization p := by omega
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) hdvd2
  have hge2 : ∀ p ∈ R3odd, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨_, _, _, hp3, hodd_e⟩ := Finset.mem_filter.mp hp
    have hdvd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p :=
      four_dvd_one_add_pow_of_three_mod_four_odd hp3 hodd_e
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp hdvd4
  have hsum_ge : OddP.card + R3odd.card ≤
      ∑ p ∈ OddP, (1 + p ^ n.factorization p).factorization 2 := by
    have hcard_split : (OddP \ R3odd).card + R3odd.card = OddP.card :=
      Finset.card_sdiff_add_card_eq_card hR3odd_sub
    have hs1 : (OddP \ R3odd).card ≤
        ∑ p ∈ OddP \ R3odd, (1 + p ^ n.factorization p).factorization 2 := by
      calc (OddP \ R3odd).card = ∑ _p ∈ OddP \ R3odd, 1 := by simp
        _ ≤ ∑ p ∈ OddP \ R3odd, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
    have hs2 : 2 * R3odd.card ≤
        ∑ p ∈ R3odd, (1 + p ^ n.factorization p).factorization 2 := by
      calc 2 * R3odd.card = ∑ _p ∈ R3odd, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ p ∈ R3odd, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum fun p hp => hge2 p hp
    calc
      OddP.card + R3odd.card
        = ((OddP \ R3odd).card + R3odd.card) + R3odd.card :=
            congrArg (· + R3odd.card) hcard_split.symm
      _ = (OddP \ R3odd).card + 2 * R3odd.card := by ring
      _ ≤ (∑ p ∈ OddP \ R3odd, (1 + p ^ n.factorization p).factorization 2) +
            ∑ p ∈ R3odd, (1 + p ^ n.factorization p).factorization 2 :=
          Nat.add_le_add hs1 hs2
      _ = ∑ p ∈ OddP, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_sdiff hR3odd_sub
  let S1 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R1 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
  let R3 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
  have hpart : S1.card + R1.card + R3.card = OddP.card := by
    have hd12 : Disjoint S1 R1 :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2.1 h1.2
    have hd13 : Disjoint S1 R3 :=
      Finset.disjoint_filter.mpr fun _ _ h1 h3 => h3.2.1 h1.2
    have hd23 : Disjoint R1 R3 :=
      Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
    have hd12_3 : Disjoint (S1 ∪ R1) R3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3]
    congr 1
    ext p
    simp only [S1, R1, R3, OddP, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ((⟨hm, h2, _⟩ | ⟨hm, h2, _⟩) | ⟨hm, h2, _⟩) <;> exact ⟨h2, hm⟩
    · rintro ⟨h2, hm⟩
      by_cases he1 : n.factorization p = 1
      · exact Or.inl (Or.inl ⟨hm, h2, he1⟩)
      · have hp_odd : p % 2 = 1 :=
          Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two h2)
        by_cases hm4 : p % 4 = 1
        · exact Or.inl (Or.inr ⟨hm, h2, he1, hm4⟩)
        · exact Or.inr ⟨hm, h2, he1, by omega⟩
  calc
    S1.card + R1.card + R3.card + R3odd.card
      = OddP.card + R3odd.card := by rw [hpart]
    _ ≤ ∑ p ∈ OddP, (1 + p ^ n.factorization p).factorization 2 := hsum_ge
    _ = 1 + n.factorization 2 := hbal
    _ = n.factorization 2 + 1 := Nat.add_comm _ _

/-- Uniform bounds `(B₁, B₃)` in the ternary-free `3 mod 4` regime (`3 ∉ R₃(n)`), where
`n.factorization 3 ≤ 1`, BOTH cores satisfy the `8 / 7` convergent ceiling, every `p ∈ R₁(n)`
injects an odd divisor `(1 + p ^ v_p(n)) / 2 ≥ 13` coprime to `p` into `n`, and odd-exponent
`3 mod 4` primes contribute an extra `2`-adic surplus. -/
def H1 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∉ R₃ →
    n.factorization 3 ≤ 1 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    7 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 8 * c₃ →
    c₁ ≤ B₁ ∧ c₃ ≤ B₃

/-- Uniform bounds `(B₁, B₃)` in the ternary-divisible `3 mod 4` regime (`3 ∈ R₃(n)`), where
`2 ≤ n.factorization 3`, `c₁(n)` satisfies the `8 / 7` ceiling, `c₃(n)` satisfies the `80 / 63`
ceiling, every `p ∈ R₁(n)` injects an odd divisor `(1 + p ^ v_p(n)) / 2 ≥ 13` coprime to `p`,
and odd-exponent `3 mod 4` primes contribute an extra `2`-adic surplus. -/
def H2 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    c₁ ≤ B₁ ∧ c₃ ≤ B₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5.H2 := by
  rintro ⟨B₁a, B₃a, h1⟩ ⟨B₁b, B₃b, h2⟩
  refine ⟨max B₁a B₁b, max B₃a B₃b, fun n hn hS4 ha3 _h2ad _hprod _hsum hmod4 => ?_⟩
  let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
  let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
  have h2ad' := strengthened_two_adic_conservation hn ha3
  have hv2_R1 : (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card :=
    prod_val_two_of_mod_four_eq_two R₁ n.factorization hmod4
  have hc1_half : ∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2) := by
    intro p hp
    obtain ⟨hm, h2p, hfac, hp4⟩ := Finset.mem_filter.mp hp
    exact c1_odd_half_dvd hn hm h2p hfac hp4
  have hab1 : 7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤
      8 * (∏ p ∈ R₁, p ^ n.factorization p) :=
    core_abundance_no_three R₁ n.factorization fun p hp => by
      obtain ⟨hm, h2p, hfac, hp4⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hm, h2p, by omega,
        two_le_val_of_mem_primeFactors_ne_one hm hfac⟩
  by_cases h3 : 3 ∈ R₃
  · have hv3 : 2 ≤ n.factorization 3 :=
      two_le_val_of_mem_primeFactors_ne_one (Finset.mem_filter.mp h3).1
        (Finset.mem_filter.mp h3).2.2.1
    have hab3 : 63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
        80 * (∏ p ∈ R₃, p ^ n.factorization p) :=
      core_abundance_with_three R₃ n.factorization (fun p hp => by
        obtain ⟨hm, h2p, hfac, _⟩ := Finset.mem_filter.mp hp
        exact ⟨Nat.prime_of_mem_primeFactors hm, h2p,
          two_le_val_of_mem_primeFactors_ne_one hm hfac⟩) h3
    obtain ⟨hc1, hc3⟩ := h2 n hn hS4 h3 hv3 ha3 h2ad' hv2_R1 hc1_half hab1 hab3
    exact ⟨hc1.trans (le_max_right _ _), hc3.trans (le_max_right _ _)⟩
  · have hv3 : n.factorization 3 ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ n.factorization 3 := by omega
      have h3mem : 3 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
          dvd_trans (dvd_pow_self 3 (by omega)) (Nat.ordProj_dvd n 3),
          (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'⟩
      exact h3 (Finset.mem_filter.mpr ⟨h3mem, by decide, by omega, by decide⟩)
    have hab3 : 7 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤
        8 * (∏ p ∈ R₃, p ^ n.factorization p) :=
      core_abundance_no_three R₃ n.factorization fun p hp => by
        obtain ⟨hm, h2p, hfac, _⟩ := Finset.mem_filter.mp hp
        exact ⟨Nat.prime_of_mem_primeFactors hm, h2p, fun heq => h3 (heq ▸ hp),
          two_le_val_of_mem_primeFactors_ne_one hm hfac⟩
    obtain ⟨hc1, hc3⟩ := h1 n hn hS4 h3 hv3 ha3 h2ad' hv2_R1 hc1_half hab1 hab3
    exact ⟨hc1.trans (le_max_left _ _), hc3.trans (le_max_left _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1
