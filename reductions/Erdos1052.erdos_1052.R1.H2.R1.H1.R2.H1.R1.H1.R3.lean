import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1

/-!
Every odd prime power p^e exactly dividing a unitary perfect n contributes a factor 2 to 1 + p^e, and the
2-adic valuation of 2n is v2(n) + 1, so n has at most v2(n) + 1 odd prime factors (H1). The counted set
consists of prime factors of n, so it is bounded once v2(n) is bounded under the step's hypotheses (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
      n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H1
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 2, ?_⟩
  intro n
  have hA' := hA n
  dsimp only at hA' ⊢
  intro hn hsq S hS hadm
  have ha := hA' hn hsq S hS hadm
  have hs := h1 n hn
  have hpe := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  refine le_trans (Finset.card_le_card (t := n.primeFactors) ?_) (by omega)
  exact Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hn.2.ne'

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3
