import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4

/-!
# Modulo-3 coprimality, 8/7 rational square-tail ceiling, and ternary core dichotomy

Reduction `Erdos1052.erdos_1052.R2.H1.R4.H1.R1` of `Erdos1052.erdos_1052.R2.H1.R4.H1`
(uniform upper bound on the even-exponent square repeated odd core
`c_even = ∏ q ∈ R_even, q ^ n.factorization q` over unitary perfect numbers with
`4 ≤ S.card`).

Unconditionally proved inside this reduction:
1. **Universal mod-3 obstruction for even prime powers (`coprime_three_prod_even_pow`):**
   Every integer `q` and even exponent `k` satisfies `q ^ k = (q ^ (k / 2)) ^ 2 ≡ 0, 1 (mod 3)`,
   hence `¬ 3 ∣ 1 + q ^ k`. Consequently `Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q))`:
   the entire square core `c_even` contributes zero factors of `3` to `σ*(n) = 2 * n`.
2. **Sharp 8/7 abundance bound away from 3 (`even_core_abundance_no_three`):**
   Using `odd_square_tail` at threshold `5`, whenever `3 ∉ R_even` every `q ∈ R_even`
   satisfies `5 ≤ q` and `2 ≤ n.factorization q`, yielding the exact integer inequality
   `7 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 8 * c_even`.
3. **Sharp 80/63 global square-core abundance bound (`even_core_abundance_all`):**
   Isolating the `q = 3` factor (`9 * (1 + 3 ^ e) ≤ 10 * 3 ^ e` for `2 ≤ e`) from the
   `≥ 5` tail yields `63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even`.

This splits `R2.H1.R4.H1` cleanly and without false-hypothesis risk into:
- `H1`: ternary-free square cores (`3 ∉ R_even`, where `7 * σ*(c_even) ≤ 8 * c_even`), and
- `H2`: ternary-divisible square cores (`3 ∈ R_even`, generalizing DeBoer's `3 ^ 2` core to
  even ternary powers `3 ^ (2m)` where `c_even` supplies none of its own `3`-adic valuation).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

lemma not_three_dvd_one_add_even_pow (q : ℕ) {k : ℕ} (hk : Even k) :
    ¬ 3 ∣ 1 + q ^ k := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_add]
  intro hd
  have h0 : (1 + q ^ m * q ^ m) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hmul : (q ^ m * q ^ m) % 3 = ((q ^ m % 3) * (q ^ m % 3)) % 3 := Nat.mul_mod _ _ 3
  rw [Nat.add_mod, hmul] at h0
  have hr : q ^ m % 3 = 0 ∨ q ^ m % 3 = 1 ∨ q ^ m % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] at h0 <;> omega

lemma coprime_three_prod_even_pow (E : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ q ∈ E, Even (f q)) :
    Nat.Coprime 3 (∏ q ∈ E, (1 + q ^ f q)) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  obtain ⟨q, hq, hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hd
  exact not_three_dvd_one_add_even_pow q (hf q hq) hdiv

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

lemma five_le_of_prime_ne_two_three {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    5 ≤ q := by
  have hge2 := hq.two_le
  have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
  omega

lemma even_core_abundance_no_three (E : Finset ℕ) (f : ℕ → ℕ)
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

lemma even_core_abundance_with_three (E : Finset ℕ) (f : ℕ → ℕ)
    (hE : ∀ q ∈ E, q.Prime ∧ q ≠ 2 ∧ 2 ≤ f q) (h3 : 3 ∈ E) :
    63 * (∏ q ∈ E, (1 + q ^ f q)) ≤ 80 * (∏ q ∈ E, q ^ f q) := by
  have htail : 7 * (∏ q ∈ E.erase 3, (1 + q ^ f q)) ≤
      8 * (∏ q ∈ E.erase 3, q ^ f q) := by
    apply even_core_abundance_no_three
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

/-- Uniform bound on ternary-free square repeated odd cores (`3 ∉ R_even`), carrying
mod-3 divisor-product coprimality and the sharp `8 / 7` abundance ceiling. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → R_even.Nonempty → 3 ∉ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    7 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 8 * c_even →
    c_even ≤ B₁

/-- Uniform bound on ternary-divisible square repeated odd cores (`3 ∈ R_even`), carrying
mod-3 divisor-product coprimality and the sharp `80 / 63` abundance ceiling. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    c_even ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4.H1 := by
  intro h1 h2
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  refine ⟨max B₁ B₂, fun n hn hS4 hne ha4 hsq hv2 => ?_⟩
  let R_even := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  have hcop3 : Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) :=
    coprime_three_prod_even_pow R_even n.factorization
      (fun _ hq => (Finset.mem_filter.mp hq).2.2.2)
  by_cases h3 : 3 ∈ R_even
  · have hab : 63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤
        80 * (∏ q ∈ R_even, q ^ n.factorization q) :=
      even_core_abundance_with_three R_even n.factorization
        (fun _ hq =>
          let hm := Finset.mem_filter.mp hq
          ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2.1, hm.2.2.1⟩) h3
    exact (hB₂ n hn hS4 h3 ha4 hsq hv2 hcop3 hab).trans (le_max_right B₁ B₂)
  · have hab : 7 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤
        8 * (∏ q ∈ R_even, q ^ n.factorization q) :=
      even_core_abundance_no_three R_even n.factorization
        (fun q hq =>
          let hm := Finset.mem_filter.mp hq
          ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2.1, fun heq => h3 (heq ▸ hq), hm.2.2.1⟩)
    exact (hB₁ n hn hS4 hne h3 ha4 hsq hv2 hcop3 hab).trans (le_max_left B₁ B₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1
