import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2

/-!
Every odd prime power p^e exactly dividing a unitary perfect n contributes a factor 2 to 1 + p^e, and the
2-adic valuation of 2n is v2(n) + 1, so n has at most v2(n) + 1 odd prime factors (H1). The counted set
consists of prime factors of n, so it is bounded once v2(n) is bounded under the step's hypotheses (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    4 ≤ S.card → ∀ T ⊆ S,
      (∀ p ∈ T, ∃ q ∈ R, (∀ r ∈ T, q ∣ r + 1 ↔ r = p) ∧
        n.factorization q = (p + 1).factorization q +
          ∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) →
      n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2.H2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 2, ?_⟩
  intro n
  have hA' := hA n
  dsimp only at hA' ⊢
  intro hn h4 T hT hTp
  have ha := hA' hn h4 T hT hTp
  have hs := h1 n hn
  have hpe := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  refine le_trans (Finset.card_le_card (t := n.primeFactors) ?_) (by omega)
  intro x hx
  have := hT hx
  simp only [Finset.mem_filter] at this
  tauto

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R2
