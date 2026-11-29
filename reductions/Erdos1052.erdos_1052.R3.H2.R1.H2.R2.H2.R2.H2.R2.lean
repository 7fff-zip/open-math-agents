import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2

/-!
Every odd prime power p^e contributes at least one factor 2 to 1 + p^e, and the 2-adic valuation of
2n is v2(n) + 1, so a unitary perfect n has at most v2(n) + 1 odd prime factors (H1). The number of prime
factors is therefore bounded once v2(n) is bounded on the unitary perfect numbers with at least seven
prime factors (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2.H2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 2, fun n hn h7 => ?_⟩
  have c1 := h1 n hn
  have c2 := hA n hn h7
  have c3 := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2
