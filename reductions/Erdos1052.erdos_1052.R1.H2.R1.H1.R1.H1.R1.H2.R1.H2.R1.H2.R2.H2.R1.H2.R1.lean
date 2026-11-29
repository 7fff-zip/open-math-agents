import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @masonhargrave
--
-- The step: n unitary perfect, 3 its only repeated odd prime, v_3(n) = 13, a = v_2(n) with
-- a = 8 mod 16, 31 | n, 23 not dividing n, and at least one of 47, 53, 61, 71 dividing n; bound a.
-- This file splits it by the first of 47, 53, 61, 71 that divides n. Each case fixes one more
-- prime of the support and records the absence of the earlier ones, which is what the
-- least-prime-first window search of the sibling step (the proof of H1 of the parent reduction,
-- adapted there from the search of @aroth01) needs as its starting state. An exact-arithmetic
-- replay of that search outside Lean terminates in the cases 61 (about 23 million nodes) and 71
-- (about 1.5 million nodes); for the cases 47 and 53 it has not terminated so far. The four
-- cases are separate steps so that each certificate gets its own file.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- H1: 47 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    47 ∣ n →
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
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → 53 ∣ n →
    padicValNat 2 n ≤ A

-- H3: neither 47 nor 53 divides n and 61 does.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → 61 ∣ n →
    padicValNat 2 n ≤ A

-- H4: none of 47, 53, 61 divides n and 71 does.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    31 ∣ n → ¬ 23 ∣ n →
    ¬ 47 ∣ n → ¬ 53 ∣ n → ¬ 61 ∣ n → 71 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h47 h53 h61 h71
  obtain ⟨A, hA⟩ := h47
  obtain ⟨B, hB⟩ := h53
  obtain ⟨C, hC⟩ := h61
  obtain ⟨D, hD⟩ := h71
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther hSome
  classical
  by_cases c47 : 47 ∣ n
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47).trans
      ((Nat.le_max_left A B).trans (Nat.le_max_left _ _))
  by_cases c53 : 53 ∣ n
  · exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47 c53).trans
      ((Nat.le_max_right A B).trans (Nat.le_max_left _ _))
  by_cases c61 : 61 ∣ n
  · exact (hC n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47 c53 c61).trans
      ((Nat.le_max_left C D).trans (Nat.le_max_right _ _))
  have c71 : 71 ∣ n := by
    obtain ⟨p, hp, hpn⟩ := hSome
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd hpn c47
    · exact absurd hpn c53
    · exact absurd hpn c61
    · exact hpn
  exact (hD n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther c47 c53 c61 c71).trans
    ((Nat.le_max_right C D).trans (Nat.le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
