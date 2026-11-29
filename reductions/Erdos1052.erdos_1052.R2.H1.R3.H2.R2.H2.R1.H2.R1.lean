import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1

/-!
# Incidences and multiplicities from simple prime successors

The valuation sum separates into a bound on the number of nonzero entries
and a bound on an individual entry. The two bounds can have different
cutoffs for the omitted components.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Count the distinct pairs consisting of a qualifying successor and an omitted prime. -/
def H1 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q + 1 ∧
        (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P))).card ≤ A →
      let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        ∀ r ∈ U, ¬ r ∣ q + 1)
      (∑ r ∈ R \ U, (E.filter (fun q => r ∣ q + 1)).card) ≤ B

/-- Bound the valuation of any one qualifying successor at any omitted prime. -/
def H2 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q + 1 ∧
        (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P))).card ≤ A →
      let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        ∀ r ∈ U, ¬ r ∣ q + 1)
      ∀ r ∈ R \ U, ∀ q ∈ E, r ∣ q + 1 → (q + 1).factorization r ≤ B

theorem valuation_mass_bound (E T : Finset ℕ) (D : ℕ)
    (entry : ∀ r ∈ T, ∀ q ∈ E, r ∣ q + 1 → (q + 1).factorization r ≤ D) :
    (∑ r ∈ T, ∑ q ∈ E, (q + 1).factorization r) ≤
      (∑ r ∈ T, (E.filter (fun q => r ∣ q + 1)).card) * D := by
  calc
    _ ≤ ∑ r ∈ T, ∑ q ∈ E, if r ∣ q + 1 then D else 0 := by
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro q hq
      by_cases hd : r ∣ q + 1
      · simpa only [if_pos hd] using entry r hr q hq hd
      · have hzero : (q + 1).factorization r = 0 := by
          by_contra hv
          exact hd (Nat.dvd_of_factorization_pos hv)
        simp only [if_neg hd, hzero, le_refl]
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r hr
      rw [← sum_filter]
      simp [Nat.nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1.H2 := by
  intro hcount hentry c A
  obtain ⟨C, count⟩ := hcount c A
  obtain ⟨D, entry⟩ := hentry c A
  let B := max C (max D (C * D))
  refine ⟨B, ?_⟩
  intro n hn P R hcard U hU hprod horder hne hlarge hdyadic
  let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
    ∀ r ∈ U, ¬ r ∣ q + 1)
  change (∑ r ∈ R \ U, ∑ q ∈ E, (q + 1).factorization r) ≤ B
  have hC : C ≤ B := le_max_left _ _
  have hD : D ≤ B := (le_max_left D (C * D)).trans (le_max_right C _)
  have hCD : C * D ≤ B := (le_max_right D _).trans (le_max_right C _)
  have hc : (∑ r ∈ R \ U, (E.filter (fun q => r ∣ q + 1)).card) ≤ C :=
    count n hn hcard U hU hprod horder hne (fun r hr => hC.trans_lt (hlarge r hr)) hdyadic
  have hd : ∀ r ∈ R \ U, ∀ q ∈ E, r ∣ q + 1 → (q + 1).factorization r ≤ D :=
    entry n hn hcard U hU hprod horder hne (fun r hr => hD.trans_lt (hlarge r hr)) hdyadic
  exact (valuation_mass_bound E (R \ U) D hd).trans
    ((Nat.mul_le_mul_right D hc).trans hCD)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R1
