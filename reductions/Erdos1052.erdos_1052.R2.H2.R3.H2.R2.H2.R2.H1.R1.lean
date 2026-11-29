import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2

/-!
Every prime p in S is odd and contributes at least one factor 2 to 1 + p, while the 2-adic valuation of
the identity's right side is a + 1, so |S| <= a + 1 (H1). Hence the counted subset of S is bounded once
the exponent a is bounded under the hypotheses of the step (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (Set.InjOn d (E : Set ℕ) ∧
        E.card ≤ 30 * (E.filter (fun q => d q ∉ E ∨ d q % 31 ≠ (1+q) % 31)).card) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2.H1
  intro c hc hcf
  obtain ⟨A, hA⟩ := h2 c hc hcf
  refine ⟨A + 1, ?_⟩
  intro a S
  have hA' := hA a S
  have h1' := h1 c hc hcf a S
  dsimp only at hA' h1' ⊢
  intro x0 x1 x2 x3 x4 x5
  have ha := hA' x0 x1 x2 x3 x4 x5
  have hs : S.card ≤ a + 1 := h1' (by assumption) (by assumption) (by assumption)
  apply le_trans (Finset.card_le_card (t := S) ?_) (by omega)
  intro x hx
  simp only [Finset.mem_filter] at hx
  tauto

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R1
