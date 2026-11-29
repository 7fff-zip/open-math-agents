import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @masonhargrave
--
-- The step: n unitary perfect, 3 its only repeated odd prime, v_3(n) = 13, a = v_2(n) with
-- a = 8 mod 16, 23 | n, 31 not dividing n, 47 not together with any of 53, 71, 127, and at
-- least one of 47, 53, 71, 127 dividing n; bound a.
-- This file splits it by the first of 47, 53, 71, 127 that divides n. Each case fixes one more
-- prime of the support and records which of the others are absent, which is what the
-- least-prime-first window search of the sibling step (the proof of H1 of the parent reduction,
-- adapted there from the search of @aroth01) needs as its starting state. An exact-arithmetic
-- replay of that search outside Lean terminates in all four cases: about 9.6 million nodes for
-- 47, 0.76 million for 53, 3.5 million for 71 and 1.4 million for 127. The four cases are
-- separate steps so that each certificate gets its own file.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2

-- H1: 47 divides n; then none of 53, 71, 127 does.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → ¬ 127 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 47 does not divide n and 53 does.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    ¬ 47 ∣ n → 53 ∣ n →
    padicValNat 2 n ≤ A

-- H3: neither 47 nor 53 divides n and 71 does.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → 71 ∣ n →
    padicValNat 2 n ≤ A

-- H4: none of 47, 53, 71 divides n and 127 does.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → ¬ 71 ∣ n → 127 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h47 h53 h71 h127
  obtain ⟨A, hA⟩ := h47
  obtain ⟨B, hB⟩ := h53
  obtain ⟨C, hC⟩ := h71
  obtain ⟨D, hD⟩ := h127
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther n4753 n4771 n47127 hSome
  classical
  by_cases c47 : 47 ∣ n
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47
      (fun h => n4753 ⟨c47, h⟩) (fun h => n4771 ⟨c47, h⟩) (fun h => n47127 ⟨c47, h⟩)).trans
      ((Nat.le_max_left A B).trans (Nat.le_max_left _ _))
  by_cases c53 : 53 ∣ n
  · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47 c53).trans
      ((Nat.le_max_right A B).trans (Nat.le_max_left _ _))
  by_cases c71 : 71 ∣ n
  · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47 c53 c71).trans
      ((Nat.le_max_left C D).trans (Nat.le_max_right _ _))
  have c127 : 127 ∣ n := by
    obtain ⟨p, hp, hpn⟩ := hSome
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd hpn c47
    · exact absurd hpn c53
    · exact absurd hpn c71
    · exact hpn
  exact (hD n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47 c53 c71 c127).trans
    ((Nat.le_max_right C D).trans (Nat.le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2
