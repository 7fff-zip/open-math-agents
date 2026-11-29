import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1

/-!
# Reduction of Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1.H1

For any odd exponent `e`, `3 ^ e ≡ 3 [MOD 8]`, so `1 + 3 ^ e ≡ 4 [MOD 8]` and therefore
`(1 + 3 ^ e).factorization 2 = 2` exactly (upgrading `2 ≤ ...`).
We then split the odd 3-adic exponent `n.factorization 3` into:
- `H1`: `n.factorization 3 = 1`, which forces `3 ∈ S`, `¬ 9 ∣ n`, and
  `2 * ∏ p ∈ S.erase 3, (1 + p) < 3 * ∏ p ∈ S.erase 3, p`.
- `H2`: `3 ≤ n.factorization 3`, which forces `27 ∣ n`, `3 ∈ R`, and the existence of an odd
  prime `q ≠ 3` dividing both `1 + 3 ^ n.factorization 3` and `n`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1.H1
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H1_R1

open scoped Classical

private lemma three_pow_odd_mod_eight {e : ℕ} (he : Odd e) : 3 ^ e % 8 = 3 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma factorization_two_one_add_three_pow_odd {e : ℕ} (he : Odd e) :
    (1 + 3 ^ e).factorization 2 = 2 := by
  have hmod : (1 + 3 ^ e) % 8 = 4 := by
    rw [Nat.add_mod, three_pow_odd_mod_eight he]
  have hne : 1 + 3 ^ e ≠ 0 := by omega
  have h4 : 2 ^ 2 ∣ 1 + 3 ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  have hnot8 : ¬ 2 ^ 3 ∣ 1 + 3 ^ e := fun h => by
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hge : 2 ≤ (1 + 3 ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4
  have hlt : (1 + 3 ^ e).factorization 2 < 3 := by
    by_contra hc
    exact hnot8 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by omega))
  omega

private lemma exists_odd_prime_dvd_one_add_three_pow {e : ℕ} (he : Odd e) (he3 : 3 ≤ e) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 1 + 3 ^ e := by
  have hmod : (1 + 3 ^ e) % 8 = 4 := by
    rw [Nat.add_mod, three_pow_odd_mod_eight he]
  have h3pow : 27 ≤ 3 ^ e := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he3
  set m := (1 + 3 ^ e) / 4
  have hm_eq : 1 + 3 ^ e = 4 * m := by omega
  have hm_ge : 7 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hq_dvd : q ∣ 1 + 3 ^ e := hqm.trans ⟨4, by omega⟩
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have := Nat.mod_eq_zero_of_dvd hqm
    omega
  have hq3 : q ≠ 3 := by
    intro h
    subst h
    have h3d : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
    exact (by decide : Nat.Prime 3).not_dvd_one ((Nat.dvd_add_left h3d).mp hq_dvd)
  exact ⟨q, hqp, hq2, hq3, hq_dvd⟩

/-- Case `n.factorization 3 = 1`: `3 ∈ S`, `¬ 9 ∣ n`, and `2 * ∏_{p ∈ S \ {3}} (1 + p) < 3 * ∏_{p ∈ S \ {3}} p`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∣ n → n.factorization 3 = 1 → ¬ 9 ∣ n →
    (1 + 3 ^ n.factorization 3).factorization 2 = 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ S →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    2 * ∏ p ∈ S.erase 3, (1 + p) < 3 * ∏ p ∈ S.erase 3, p →
    padicValNat 2 n ≤ A

/-- Case `3 ≤ n.factorization 3`: `27 ∣ n`, `3 ∈ R`, and `1 + 3 ^ v₃(n)` supplies an odd prime `q ≠ 3` dividing `n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    27 ∣ n → Odd (n.factorization 3) → 3 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 2 →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ q ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1.H1 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hUP hnsq hOdd ha5 h3pow h3n hOdd3 _ hqr
  dsimp only
  intro hsum hcard hR1 hlow hhigh hSprod
  have hv2 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 :=
    factorization_two_one_add_three_pow_odd hOdd3
  have hne : n ≠ 0 := Nat.ne_of_gt hUP.2
  have h3p : Nat.Prime 3 := by decide
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h3p, h3n, hne⟩
  obtain ⟨k, hk⟩ := hOdd3
  by_cases hk0 : k = 0
  · have hfac1 : n.factorization 3 = 1 := by omega
    have hnot9 : ¬ 9 ∣ n := by
      intro h9
      have h32 : 3 ^ 2 ∣ n := by simpa using h9
      have hge2 := (h3p.pow_dvd_iff_le_factorization hne).mp h32
      omega
    have h3S : 3 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) :=
      Finset.mem_filter.mpr ⟨h3mem, by decide, hfac1⟩
    have hSprod' : 2 * ∏ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).erase 3, (1 + p) <
        3 * ∏ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).erase 3, p := by
      rw [← Finset.mul_prod_erase _ (fun p => 1 + p) h3S,
        ← Finset.mul_prod_erase _ (fun p => p) h3S] at hSprod
      omega
    exact (hA₁ n hUP hnsq hOdd ha5 h3pow h3n hfac1 hnot9 hv2 hqr h3S
      hsum hcard hR1 hlow hhigh hSprod').trans (le_max_left _ _)
  · have hge3 : 3 ≤ n.factorization 3 := by omega
    have h27 : 27 ∣ n := by
      have h33 : 3 ^ 3 ∣ n := (h3p.pow_dvd_iff_le_factorization hne).mpr hge3
      simpa using h33
    have h3R : 3 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
      Finset.mem_filter.mpr ⟨h3mem, by decide, by omega⟩
    have hexq : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ q ∣ n := by
      obtain ⟨q, hqp, hq2, hq3, hq_shift⟩ :=
        exists_odd_prime_dvd_one_add_three_pow ⟨k, hk⟩ hge3
      have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
        OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hUP
      have hshift_dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem _ h3mem
      have hq_2n : q ∣ 2 * n := hq_shift.trans hshift_dvd
      have hq_n : q ∣ n := ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left hq_2n
      exact ⟨q, hqp, hq2, hq3, hq_shift, hq_n⟩
    exact (hA₂ n hUP hnsq hOdd ha5 h3pow h27 ⟨k, hk⟩ hge3 hv2 hexq hqr h3R
      hsum hcard hR1 hlow hhigh hSprod).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H1_R1
