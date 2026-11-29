import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5

/-! Taking the valuation at an odd prime in the unitary balance equation
expresses its full prime power as a product of contributions from individual
unitary factors. Bound the size and number of these contributions separately. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5 (balance_eq)

/-- Bound the power of a repeated odd prime that can divide one unitary factor. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, ∀ k : ℕ, p ^ k ∣ 1 + q ^ n.factorization q → p ^ k ≤ C

/-- For each fixed repeated odd prime, bound the number of unitary factors it divides. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ K

/-- Recover the entire odd prime power from the factors divisible by its base. -/
private lemma incoming_product {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ≠ 2) :
    p ^ n.factorization p =
      ∏ q ∈ n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q),
        p ^ (1 + q ^ n.factorization q).factorization p := by
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hv := congrArg (fun m : ℕ => m.factorization p) (balance_eq hn)
  change (∏ q ∈ n.primeFactors, f q).factorization p = (2 * n).factorization p at hv
  rw [Nat.factorization_prod_apply (fun q _ => show f q ≠ 0 by dsimp [f]; omega),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp, zero_add] at hv
  change p ^ n.factorization p =
    ∏ q ∈ n.primeFactors.filter (fun q => p ∣ f q), p ^ (f q).factorization p
  rw [← hv, ← Finset.prod_pow_eq_pow_sum]
  symm
  apply Finset.prod_filter_of_ne
  intro q _ h
  by_contra hnd
  exact h (by rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero])

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5.H2 := by
  rintro ⟨C, hC⟩ hcount
  choose K hK using hcount
  let B := ∏ p ∈ range (C + 1), (C + 1) ^ K p
  refine ⟨B, B, ?_⟩
  intro n hn hfour _ _ _ _ _
  have bound (r : ℕ) :
      (∏ p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = r), p ^ n.factorization p) ≤ B := by
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = r)
    have subset : S ⊆ range (C + 1) := by
      intro p hp
      obtain ⟨hpn, hodd, hrep, _⟩ := mem_filter.mp hp
      have hdiv : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
        rw [balance_eq hn]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpn) 2
      obtain ⟨q, hq, hd⟩ := ((Nat.prime_of_mem_primeFactors hpn).prime.dvd_finsetProd_iff _).mp hdiv
      have h := hC n hn hfour p hpn hodd hrep q hq 1 (by simpa using hd)
      simpa [mem_range_succ_iff] using h
    calc
      (∏ p ∈ S, p ^ n.factorization p) ≤ ∏ p ∈ S, (C + 1) ^ K p := by
        apply prod_le_prod'
        intro p hp
        obtain ⟨hpn, hodd, hrep, _⟩ := mem_filter.mp hp
        let T := n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)
        rw [incoming_product hn hodd]
        calc
          (∏ q ∈ T, p ^ (1 + q ^ n.factorization q).factorization p) ≤
              ∏ _q ∈ T, (C + 1) := by
            apply prod_le_prod'
            intro q hq
            exact (hC n hn hfour p hpn hodd hrep q (mem_filter.mp hq).1 _
              (Nat.ordProj_dvd _ _)).trans (Nat.le_succ C)
          _ = (C + 1) ^ T.card := prod_const _
          _ ≤ (C + 1) ^ K p := Nat.pow_le_pow_right (by omega) (hK p n hn hfour hpn hodd hrep)
      _ ≤ B := prod_le_prod_of_subset_of_one_le' subset fun p _ _ => Nat.one_le_pow _ _ (by omega)
  exact ⟨bound 1, bound 3⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2
