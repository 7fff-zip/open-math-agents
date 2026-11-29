import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3

/-!
Fixed-core supplier and mod 4 residue reduction for small odd simple primes.

Any odd simple prime p in P is an odd prime, so either p divides the unitary divisor sum
of the fixed core c, or it avoids that finite set and satisfies p mod 4 = 1 or p mod 4 = 3.
H1 isolates the primes dividing the unitary divisor sum of c, which is unconditionally bounded
by the number of distinct prime factors of that nonzero product.
H2 and H3 split the remaining primes in P up to A by residue modulo 4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (P.filter (fun p => p ≤ A ∧ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))).card ≤ k

def H2 : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (P.filter (fun p => p ≤ A ∧
        ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧ p % 4 = 1)).card ≤ k

def H3 : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (P.filter (fun p => p ≤ A ∧
        ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧ p % 4 = 3)).card ≤ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H1 := by
  intro h1 h2 h3 c
  obtain ⟨k1, hk1⟩ := h1 c
  obtain ⟨k2, hk2⟩ := h2 c
  obtain ⟨k3, hk3⟩ := h3 c
  refine ⟨k1 + k2 + k3, fun A => ?_⟩
  obtain ⟨B1, hB1⟩ := hk1 A
  obtain ⟨B2, hB2⟩ := hk2 A
  obtain ⟨B3, hB3⟩ := hk3 A
  refine ⟨max B1 (max B2 B3), fun n hn => ?_⟩
  dsimp only
  intro hP4 U hU hc hpre hne hB hmR
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let D := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let F1 := P.filter (fun p => p ≤ A ∧ p ∣ D)
  let F2 := P.filter (fun p => p ≤ A ∧ ¬ p ∣ D ∧ p % 4 = 1)
  let F3 := P.filter (fun p => p ≤ A ∧ ¬ p ∣ D ∧ p % 4 = 3)
  have hb1 : F1.card ≤ k1 :=
    hB1 n hn hP4 U hU hc hpre hne ((le_max_left _ _).trans_lt hB)
      (fun p hp => ((le_max_left _ _).trans_lt (hmR p hp)))
  have hb2 : F2.card ≤ k2 :=
    hB2 n hn hP4 U hU hc hpre hne (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB)
      (fun p hp => (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hmR p hp)))
  have hb3 : F3.card ≤ k3 :=
    hB3 n hn hP4 U hU hc hpre hne (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hB)
      (fun p hp => (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hmR p hp)))
  have hcover : P.filter (· ≤ A) ⊆ F1 ∪ (F2 ∪ F3) := by
    intro p hp
    obtain ⟨hpP, hpA⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hpP
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hodd : p % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | hmod
      · exact absurd rfl hp2
      · exact hmod
    by_cases hd : p ∣ D
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hpA, hd⟩)
    · have hm4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hm4 with h41 | h43
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpP, hpA, hd, h41⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpP, hpA, hd, h43⟩))
  calc (P.filter (· ≤ A)).card ≤ (F1 ∪ (F2 ∪ F3)).card := Finset.card_le_card hcover
    _ ≤ F1.card + (F2 ∪ F3).card := Finset.card_union_le F1 (F2 ∪ F3)
    _ ≤ F1.card + (F2.card + F3.card) := Nat.add_le_add_left (Finset.card_union_le F2 F3) _
    _ ≤ k1 + k2 + k3 := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1
