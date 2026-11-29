import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
The 3-adic balance separates the case in which the seed supplies the full exponent at 3
from the case in which other odd prime powers also contribute.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1_H2_R1

open scoped Classical

private lemma three_factorization_shift {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    (1 + p ^ e).factorization 3 = (p + 1).factorization 3 + e.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := p) (y := 1)
    (by decide : Odd (3 : ℕ)) (by omega) (by omega) he
  simpa only [one_pow, add_comm 1, Nat.factorization_def _ Nat.prime_three] using h

private lemma three_factorization_shift_eq_zero {p e : ℕ}
    (h : ¬ (p % 3 = 2 ∧ Odd e)) : (1 + p ^ e).factorization 3 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  have hpow : (p ^ e) % 3 ≤ 1 := by
    by_cases hp : p % 3 = 2
    · obtain ⟨k, hk⟩ := (Nat.even_or_odd e).resolve_right (fun he => h ⟨hp, he⟩)
      have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp]
      rw [show e = 2 * k by omega, pow_mul, Nat.pow_mod, hsq, one_pow]
      decide
    · have hle : p % 3 ≤ 1 := by omega
      rw [Nat.pow_mod]
      exact (Nat.mod_le _ _).trans (by simpa using Nat.pow_le_pow_left hle e)
  have hmod : (1 + p ^ e) % 3 = (1 + (p ^ e) % 3) % 3 := by rw [Nat.add_mod]
  omega

lemma three_valuation_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) :
    n.factorization 3 = 1 + (padicValNat 2 n).factorization 3 +
      ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
        ((p + 1).factorization 3 + (n.factorization p).factorization 3) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, haeq]
    exact ha.pos.ne'
  have hv := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ)), zero_add,
    ← Finset.add_sum_erase _ _ h2mem, haeq,
    three_factorization_shift (by decide : 2 % 3 = 2) ha] at hv
  have hseed : (2 + 1 : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  rw [hseed] at hv
  rw [← hv, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · exact three_factorization_shift hp.1 hp.2
  · exact three_factorization_shift_eq_zero hp

private lemma remaining_product_lower_bound {a b : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b)
    {P : ℚ} (hP : 0 ≤ P)
    (heq : (1 + ((2 : ℚ) ^ a)⁻¹) * (1 + ((3 : ℚ) ^ b)⁻¹) * P = 2) :
    (96 / 55 : ℚ) ≤ P := by
  have h2 : (1 + ((2 : ℚ) ^ a)⁻¹) ≤ 33 / 32 := by
    have h := (inv_le_inv₀ (by positivity : (0 : ℚ) < 2 ^ a)
      (by norm_num : (0 : ℚ) < 2 ^ (5 : ℕ))).2 (pow_le_pow_right₀ (by norm_num) ha)
    norm_num at h
    linarith
  have h3 : (1 + ((3 : ℚ) ^ b)⁻¹) ≤ 10 / 9 := by
    have h := (inv_le_inv₀ (by positivity : (0 : ℚ) < 3 ^ b)
      (by norm_num : (0 : ℚ) < 3 ^ (2 : ℕ))).2 (pow_le_pow_right₀ (by norm_num) hb)
    norm_num at h
    linarith
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul h2 h3 (by positivity) (by norm_num)) hP
  rw [heq] at h
  linarith

-- With no other contribution at 3, the full 3-power in n must already divide 3a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (96 / 55 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3,
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p)) →
    n.factorization 3 = 1 + (padicValNat 2 n).factorization 3 →
    3 ^ n.factorization 3 ∣ 3 * padicValNat 2 n →
    3 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- With other contributions, their number is bounded by the exact remaining 3-adic budget.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (96 / 55 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3,
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    let T := (n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    T.Nonempty →
    n.factorization 3 = 1 + (padicValNat 2 n).factorization 3 +
      ∑ p ∈ T, ((p + 1).factorization 3 + (n.factorization p).factorization 3) →
    1 + (padicValNat 2 n).factorization 3 + T.card ≤ n.factorization 3 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn _ ha ha5 _ _ hb hb2 hq8 hEuler hseed _ _
  dsimp only
  intro hweight hdemand
  have hprod := remaining_product_lower_bound ha5 hb2
    (Finset.prod_nonneg fun _ _ => by positivity) hEuler
  let T := (n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have hbalance := three_valuation_balance hn ha
  change n.factorization 3 = 1 + (padicValNat 2 n).factorization 3 +
    ∑ p ∈ T, ((p + 1).factorization 3 + (n.factorization p).factorization 3) at hbalance
  by_cases hT : T.Nonempty
  · have hcard : T.card ≤
        ∑ p ∈ T, ((p + 1).factorization 3 + (n.factorization p).factorization 3) := by
      calc
        T.card = ∑ _p ∈ T, (1 : ℕ) := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro p hp
          have hpmod := (Finset.mem_filter.mp hp).2.1
          have hval := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).1
            (by omega : 3 ∣ p + 1)
          omega
    have hcap : 1 + (padicValNat 2 n).factorization 3 + T.card ≤ n.factorization 3 := by
      omega
    exact (h₂ n hn ha ha5 hb hb2 hq8 hEuler hseed hprod hweight hdemand hT hbalance
      hcap).trans (le_max_right _ _)
  · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    have heven : ∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 → Even (n.factorization p) := by
      intro p hp hpmod
      rcases Nat.even_or_odd (n.factorization p) with he | ho
      · exact he
      · exact (hT ⟨p, Finset.mem_filter.mpr ⟨hp, hpmod, ho⟩⟩).elim
    rw [hempty, Finset.sum_empty, add_zero] at hbalance
    have hdvd : 3 ^ n.factorization 3 ∣ 3 * padicValNat 2 n := by
      rw [hbalance, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 3 (Nat.ordProj_dvd _ _)
    have h3a : 3 ∣ padicValNat 2 n :=
      (Nat.prime_three.dvd_iff_one_le_factorization ha.pos.ne').2 (by omega)
    exact (h₁ n hn ha ha5 hb hb2 hq8 hEuler hseed hprod hweight hdemand heven hbalance hdvd
      h3a).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R1_H2_R1
