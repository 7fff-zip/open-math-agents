import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1

open scoped BigOperators Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H1_R1

/-- Bound the number of binary descendants that supply a factor of 19. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19} : Finset ℕ))
    let A := P.filter fun s => ∃ r ∈ P, r ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s
    (A.filter fun p => 19 ∣ p + 1).card ≤ C

/-- Exclude a fixed prime power from the successors of individual binary descendants. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19} : Finset ℕ))
    let A := P.filter fun s => ∃ r ∈ P, r ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s
    ∀ p ∈ A, ¬ 19 ^ (K + 1) ∣ p + 1

lemma supply_le {A : Finset ℕ} {C K : ℕ}
    (hC : (A.filter fun p => 19 ∣ p + 1).card ≤ C)
    (hK : ∀ p ∈ A, ¬ 19 ^ (K + 1) ∣ p + 1) :
    (∑ p ∈ A, (p + 1).factorization 19) ≤ C * K := by
  let S := A.filter fun p => 19 ∣ p + 1
  have hsubset : S ⊆ A := Finset.filter_subset _ _
  have hsum : (∑ p ∈ S, (p + 1).factorization 19) =
      ∑ p ∈ A, (p + 1).factorization 19 := by
    apply Finset.sum_subset hsubset
    intro p hp hpS
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun hd => hpS (Finset.mem_filter.mpr ⟨hp, hd⟩))
  rw [← hsum]
  have hp : Nat.Prime 19 := by decide
  have hle (p : ℕ) (hpS : p ∈ S) : (p + 1).factorization 19 ≤ K := by
    apply Nat.lt_succ_iff.mp
    by_contra! h
    exact hK p (hsubset hpS) ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h)
  have hbound : (∑ p ∈ S, (p + 1).factorization 19) ≤ S.card * K := by
    simpa only [Nat.nsmul_eq_mul] using Finset.sum_le_card_nsmul S _ K hle
  exact hbound.trans (Nat.mul_le_mul_right K hC)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨K, hK⟩
  refine ⟨C * K, ?_⟩
  intro n hn hS he h20 h28 h4
  exact supply_le (hC n hn hS he h20 h28 h4) (hK n hn hS he h20 h28 h4)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H1_R1
