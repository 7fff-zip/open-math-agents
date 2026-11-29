import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction of Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2

For a unitary perfect number `n`, every simple odd prime factor `p ∈ S` satisfies
`p + 1 = 1 + p ^ 1 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n`.
Consequently:
1. Every prime factor of `p + 1` is `2`, in `S`, or in `R`.
2. For every `r ∈ S`, `(p + 1).factorization r ≤ (2 * n).factorization r = 1`, so the `S`-part
   of `p + 1` is squarefree: `∏ r ∈ S.filter (· ∣ p + 1), r`.
3. Exactly:
   `p + 1 = 2 ^ (p + 1).factorization 2 * (∏ r ∈ S.filter (fun r => r ∣ p + 1), r) * w p`.

Taking `M = M₁ * M₂`, the inequality `M * w p < p + 1` forces either
`M₁ < 2 ^ (p + 1).factorization 2` (`H1`) or
`M₂ < ∏ r ∈ S.filter (fun r => r ∣ p + 1), r` (`H2`),
completely eliminating `w p` and decoupling the 2-adic part of `p + 1` from its squarefree `S`-part.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical

private lemma shift_dvd_two_mul {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hp_mem : p ∈ n.primeFactors) (hp_fac : n.factorization p = 1) :
    p + 1 ∣ 2 * n := by
  have hsum := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hsum.1.ne'
  have h2n : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
    rw [← hprod, hsum.2]
  have hdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← h2n]
    exact Finset.dvd_prod_of_mem _ hp_mem
  simpa [hp_fac, add_comm] using hdvd

private lemma factorization_prod_prime_pows {U : Finset ℕ} {e : ℕ → ℕ}
    (hU : ∀ r ∈ U, r.Prime) (q : ℕ) :
    (∏ r ∈ U, r ^ e r).factorization q = if q ∈ U then e q else 0 := by
  have hne : ∀ r ∈ U, r ^ e r ≠ 0 := fun r hr => pow_ne_zero _ (hU r hr).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  split_ifs with hq
  · rw [Finset.sum_eq_single q]
    · rw [(hU q hq).factorization_pow, Finsupp.single_eq_same]
    · intro r hr hrq
      rw [(hU r hr).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrq)]
    · intro hq'; exact absurd hq hq'
  · apply Finset.sum_eq_zero
    intro r hr
    have hrq : r ≠ q := fun h => hq (h ▸ hr)
    rw [(hU r hr).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrq)]

private lemma shift_exact_factorization {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hpS : p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)) :
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    let P := ∏ r ∈ S.filter (fun r => r ∣ p + 1), r
    let w := ∏ q ∈ R, q ^ (p + 1).factorization q
    p + 1 = 2 ^ (p + 1).factorization 2 * P * w := by
  intro S R P w
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hpS).1
  have hp_fac : n.factorization p = 1 := (Finset.mem_filter.mp hpS).2.2
  have hdvd : p + 1 ∣ 2 * n := shift_dvd_two_mul hn hp_mem hp_fac
  have hn0 : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have h2n0 : 2 * n ≠ 0 := by omega
  have hp1_ne : p + 1 ≠ 0 := by omega
  have hS_prime : ∀ r ∈ S.filter (fun r => r ∣ p + 1), r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hR_prime : ∀ q ∈ R, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hS_prime r hr).ne_zero)
  have hw_ne : w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hR_prime q hq).ne_zero)
  have h2_ne : 2 ^ (p + 1).factorization 2 ≠ 0 := pow_ne_zero _ (by decide)
  apply Nat.eq_of_factorization_eq hp1_ne (mul_ne_zero (mul_ne_zero h2_ne hP_ne) hw_ne)
  intro q
  rw [Nat.factorization_mul (mul_ne_zero h2_ne hP_ne) hw_ne,
    Nat.factorization_mul h2_ne hP_ne, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_apply,
    factorization_prod_prime_pows hR_prime q]
  have hP_fac : P.factorization q = if q ∈ S.filter (fun r => r ∣ p + 1) then 1 else 0 := by
    have hne : ∀ r ∈ S.filter (fun r => r ∣ p + 1), r ≠ 0 := fun r hr => (hS_prime r hr).ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    split_ifs with hq
    · rw [Finset.sum_eq_single q]
      · exact (hS_prime q hq).factorization_self
      · intro r hr hrq
        rw [(hS_prime r hr).factorization, Finsupp.single_eq_of_ne (Ne.symm hrq)]
      · intro hq'; exact absurd hq hq'
    · apply Finset.sum_eq_zero
      intro r hr
      have hrq : r ≠ q := fun h => hq (h ▸ hr)
      rw [(hS_prime r hr).factorization, Finsupp.single_eq_of_ne (Ne.symm hrq)]
  rw [hP_fac]
  by_cases hq2 : q = 2
  · subst hq2
    have hnotS : 2 ∉ S.filter (fun r => r ∣ p + 1) := by
      simp [S, Finset.mem_filter]
    have hnotR : 2 ∉ R := by simp [R, Finset.mem_filter]
    simp [hnotS, hnotR]
  · have h2q : (if 2 = q then (p + 1).factorization 2 else 0) = 0 := if_neg (Ne.symm hq2)
    rw [h2q, zero_add]
    by_cases hqS : q ∈ S
    · have hnotR : q ∉ R := by
        simp only [S, R, Finset.mem_filter] at hqS ⊢
        omega
      rw [if_neg hnotR, add_zero]
      by_cases hqd : q ∣ p + 1
      · have hqSf : q ∈ S.filter (fun r => r ∣ p + 1) := Finset.mem_filter.mpr ⟨hqS, hqd⟩
        rw [if_pos hqSf]
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
        have hqfac1 : n.factorization q = 1 := (Finset.mem_filter.mp hqS).2.2
        have hle := (Nat.factorization_le_iff_dvd hp1_ne h2n0).mpr hdvd q
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply] at hle
        have h2fac : (2 : ℕ).factorization q = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two]
          exact Finsupp.single_eq_of_ne (by omega)
        have hge : 1 ≤ (p + 1).factorization q := hqp.factorization_pos_of_dvd hp1_ne hqd
        omega
      · have hqSf : q ∉ S.filter (fun r => r ∣ p + 1) := by
          simp [Finset.mem_filter, hqd]
        rw [if_neg hqSf]
        exact Nat.factorization_eq_zero_of_not_dvd hqd
    · have hqSf : q ∉ S.filter (fun r => r ∣ p + 1) := fun h => hqS (Finset.mem_filter.mp h).1
      rw [if_neg hqSf, zero_add]
      by_cases hqR : q ∈ R
      · rw [if_pos hqR]
      · rw [if_neg hqR]
        by_cases hqp : q.Prime
        · have hnot_mem : q ∉ n.primeFactors := by
            intro hmem
            by_cases h1 : n.factorization q = 1
            · exact hqS (Finset.mem_filter.mpr ⟨hmem, hq2, h1⟩)
            · exact hqR (Finset.mem_filter.mpr ⟨hmem, hq2, h1⟩)
          have hndvd_n : ¬ q ∣ n := fun h => hnot_mem (Nat.mem_primeFactors.mpr ⟨hqp, h, hn0⟩)
          have hndvd_2n : ¬ q ∣ 2 * n := by
            intro h
            rcases hqp.dvd_mul.mp h with h2 | hn'
            · have hle : q ≤ 2 := Nat.le_of_dvd (by decide) h2
              have hge : 2 ≤ q := hqp.two_le
              exact hq2 (le_antisymm hle hge)
            · exact hndvd_n hn'
          exact Nat.factorization_eq_zero_of_not_dvd (fun h => hndvd_2n (h.trans hdvd))
        · exact Nat.factorization_eq_zero_of_not_prime (p + 1) hqp

/-- Uniform bound on `p ∈ A` whose shift `p + 1` has a large 2-adic part. -/
def H1 : Prop :=
  ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    4 ≤ S.card → R.Nonempty → 12 ≤ n.factorization 2 →
      (A.filter (fun p => M < 2 ^ (p + 1).factorization 2)).card ≤ L

/-- Uniform bound on `p ∈ A` whose shift `p + 1` has a large squarefree `S`-prime part. -/
def H2 : Prop :=
  ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    4 ≤ S.card → R.Nonempty → 12 ≤ n.factorization 2 →
      (A.filter (fun p => M < ∏ r ∈ S.filter (fun r => r ∣ p + 1), r)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨M₁, L₁, h1⟩ ⟨M₂, L₂, h2⟩
  refine ⟨M₁ * M₂, L₁ + L₂, ?_⟩
  intro n hn
  dsimp only
  intro hS hR h12
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
  let F := A.filter (fun p => M₁ * M₂ * w p < p + 1)
  let F₁ := A.filter (fun p => M₁ < 2 ^ (p + 1).factorization 2)
  let F₂ := A.filter (fun p => M₂ < ∏ r ∈ S.filter (fun r => r ∣ p + 1), r)
  have hsub : F ⊆ F₁ ∪ F₂ := by
    intro p hpF
    obtain ⟨hpA, hlt⟩ := Finset.mem_filter.mp hpF
    have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).1
    have heq : p + 1 = 2 ^ (p + 1).factorization 2 *
        (∏ r ∈ S.filter (fun r => r ∣ p + 1), r) * w p :=
      shift_exact_factorization hn hpS
    rw [Finset.mem_union]
    by_contra hneither
    push Not at hneither
    obtain ⟨hnot1, hnot2⟩ := hneither
    have hle1 : 2 ^ (p + 1).factorization 2 ≤ M₁ := by
      have : ¬ M₁ < 2 ^ (p + 1).factorization 2 := fun h => hnot1 (Finset.mem_filter.mpr ⟨hpA, h⟩)
      omega
    have hle2 : ∏ r ∈ S.filter (fun r => r ∣ p + 1), r ≤ M₂ := by
      have : ¬ M₂ < ∏ r ∈ S.filter (fun r => r ∣ p + 1), r :=
        fun h => hnot2 (Finset.mem_filter.mpr ⟨hpA, h⟩)
      omega
    have hmul1 : 2 ^ (p + 1).factorization 2 * (∏ r ∈ S.filter (fun r => r ∣ p + 1), r) ≤ M₁ * M₂ :=
      Nat.mul_le_mul hle1 hle2
    have hmul2 : p + 1 ≤ M₁ * M₂ * w p := by
      rw [heq]
      exact Nat.mul_le_mul_right (w p) hmul1
    omega
  have hcard : F.card ≤ F₁.card + F₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
  have hF₁ : F₁.card ≤ L₁ := by convert h1 n hn hS hR h12
  have hF₂ : F₂.card ≤ L₂ := by convert h2 n hn hS hR h12
  exact (by convert hcard : _ ≤ F₁.card + F₂.card).trans (Nat.add_le_add hF₁ hF₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
