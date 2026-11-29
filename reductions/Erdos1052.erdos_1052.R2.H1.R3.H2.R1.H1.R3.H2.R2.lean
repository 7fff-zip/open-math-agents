import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3
import Mathlib

/-!
H1 compares shifted and unshifted reciprocal sums over any finite set of
positive integers, within a factor of two. H2 retains the reciprocal-tail
estimate with weights 1/p in place of 1/(p+1). Main uses the lower comparison
to obtain the original shifted-tail estimate. The unshifted arithmetic
tail bound remains an open sufficient hypothesis; no tail estimate is
claimed proved by this normalization.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2

def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →
    (∑ p ∈ s, (1 / ((p : ℚ) + 1))) ≤ (∑ p ∈ s, (1 / (p : ℚ))) ∧
    (∑ p ∈ s, (1 / (p : ℚ))) ≤ 2 * (∑ p ∈ s, (1 / ((p : ℚ) + 1)))

def H2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∑ p ∈ P.filter (fun p => A < p ∧ p ≤ m), (1 / (p : ℚ)) ≤ 1 / (D : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  intro compare core c D hD
  obtain ⟨A, B, hcore⟩ := core c D hD
  refine ⟨A, B, ?_⟩
  intro n hn P R hP U hU hprod horder hnonempty
  dsimp only
  intro hBm hlarge
  have hb := hcore n hn hP U hU hprod horder hnonempty hBm hlarge
  have hpos : ∀ p ∈ P.filter (fun p => A < p ∧ p ≤ (n.primeFactors \ (R \ U)).card),
      0 < p := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hpn := (Finset.mem_filter.mp hpP).1
    exact (Nat.prime_of_mem_primeFactors hpn).pos
  exact (compare _ hpos).1.trans hb

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2
