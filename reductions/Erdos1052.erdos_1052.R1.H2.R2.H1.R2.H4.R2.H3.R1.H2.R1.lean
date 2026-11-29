import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1

/-!
# Reduction of Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1.H2

Splits the even 3-adic exponent `n.factorization 3` (with `2 ≤ n.factorization 3`) modulo 4:
- `H1`: `n.factorization 3 % 4 = 2`, which forces `5 ∣ 1 + 3 ^ n.factorization 3`, hence `5 ∣ n`
  via the unitary-perfect product formula `∏ q ∈ n.primeFactors, (1 + q ^ v_q(n)) = 2 * n`,
  while `¬ 5 ∣ 2 ^ padicValNat 2 n + 1`.
- `H2`: `4 ∣ n.factorization 3`, which forces `4 ≤ n.factorization 3`, `81 ∣ n`, and
  `¬ 5 ∣ 1 + 3 ^ n.factorization 3`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H2_R1

open scoped Classical

private lemma three_pow_four_mul_mod_five (k : ℕ) : 3 ^ (4 * k) % 5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma five_dvd_one_add_three_pow_of_mod_four_eq_two {e : ℕ} (he : e % 4 = 2) :
    5 ∣ 1 + 3 ^ e := by
  have hdecomp : e = 4 * (e / 4) + 2 := by omega
  rw [hdecomp, pow_add]
  have hmod : (1 + 3 ^ (4 * (e / 4)) * 3 ^ 2) % 5 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, three_pow_four_mul_mod_five]
    decide
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma not_five_dvd_one_add_three_pow_of_four_dvd {e : ℕ} (he : 4 ∣ e) :
    ¬ 5 ∣ 1 + 3 ^ e := by
  obtain ⟨k, rfl⟩ := he
  intro h
  have h0 : (1 + 3 ^ (4 * k)) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, three_pow_four_mul_mod_five] at h0
  omega

/-- Case `n.factorization 3 % 4 = 2`: forces `5 ∣ 1 + 3 ^ n.factorization 3`, `5 ∣ n`, and `¬ 5 ∣ 2 ^ v₂(n) + 1`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → n.factorization 3 % 4 = 2 → 2 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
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

/-- Case `4 ∣ n.factorization 3`: forces `4 ≤ n.factorization 3`, `81 ∣ n`, and `¬ 5 ∣ 1 + 3 ^ n.factorization 3`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    81 ∣ n → 4 ∣ n.factorization 3 → 4 ≤ n.factorization 3 →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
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

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hUP hnsq hOdd ha5 h3pow h9n hEven3 hge2 h3v2 hqr
  dsimp only
  intro h3R hsum hcard hR1 hlow hhigh hSprod
  obtain ⟨k, hk⟩ := hEven3
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h4dvd : 4 ∣ n.factorization 3 := ⟨m, by omega⟩
    have hge4 : 4 ≤ n.factorization 3 := by omega
    have hne : n ≠ 0 := Nat.ne_of_gt hUP.2
    have h81 : 81 ∣ n := by
      have h3p : Nat.Prime 3 := by decide
      have h34 : 3 ^ 4 ∣ n := (h3p.pow_dvd_iff_le_factorization hne).mpr hge4
      simpa using h34
    have hnot5 : ¬ 5 ∣ 1 + 3 ^ n.factorization 3 :=
      not_five_dvd_one_add_three_pow_of_four_dvd h4dvd
    exact (hA₂ n hUP hnsq hOdd ha5 h3pow h81 h4dvd hge4 h3v2 hnot5 hqr h3R
      hsum hcard hR1 hlow hhigh hSprod).trans (le_max_right _ _)
  · have hmod4 : n.factorization 3 % 4 = 2 := by omega
    have h5shift : 5 ∣ 1 + 3 ^ n.factorization 3 :=
      five_dvd_one_add_three_pow_of_mod_four_eq_two hmod4
    have h3mem : 3 ∈ n.primeFactors := (Finset.mem_filter.mp h3R).1
    have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hUP
    have hshift_dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ h3mem
    have h5_2n : 5 ∣ 2 * n := h5shift.trans hshift_dvd
    have h5n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n
    have hnot5pow : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      intro h
      have h8 := hqr 5 (by decide) h
      omega
    exact (hA₁ n hUP hnsq hOdd ha5 h3pow h9n hmod4 hge2 h3v2 h5shift h5n hnot5pow hqr h3R
      hsum hcard hR1 hlow hhigh hSprod).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2_H3_R1_H2_R1
