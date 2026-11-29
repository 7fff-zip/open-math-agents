import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1

/-! Split the maximum-154 case with second-largest element 151 or 152: second 152 with third
150..151, second 152 with third at most 149, or second 151. Each case is a smaller rejection search. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1

open Finset

/-- The second-largest element is 152 and the third-largest lies in [150, 151]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 154) →
    (∃ x ∈ A, 150 ≤ x ∧ x ≤ 151) →
    (∀ x ∈ A, 151 < x → x = 154 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 152 and the third-largest is at most 149. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 154) →
    (∀ x ∈ A, 149 < x → x = 154 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 151. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 151 ∈ A → (∀ x ∈ A, 151 < x → x = 154) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 A hA hM hex hrest hc hsq hsum htwo
  have hle : ∀ x ∈ A, x = 154 ∨ x ≤ 152 := fun x hx => by
    by_cases h : x = 154
    · exact Or.inl h
    · exact Or.inr (hrest x (mem_erase.mpr ⟨h, hx⟩))
  by_cases c152 : 152 ∈ A
  · have hsec : ∀ x ∈ A, 152 < x → x = 154 := fun x hx h => by have := hle x hx; omega
    by_cases c1 : ∃ x ∈ A, 150 ≤ x ∧ x ≤ 151
    · exact h1 A hA hM c152 hsec c1 (fun x hx h => by have := hle x hx; omega) hc hsq hsum htwo
    have n1 : ∀ x ∈ A, ¬ (150 ≤ x ∧ x ≤ 151) := fun x hx h => c1 ⟨x, hx, h⟩
    exact h2 A hA hM c152 hsec (fun x hx h => by have := hle x hx; have := n1 x hx; omega)
      hc hsq hsum htwo
  have n152 : ∀ x ∈ A, x ≠ 152 := fun x hx e => c152 (e ▸ hx)
  have c151 : 151 ∈ A := by
    obtain ⟨y, hy, hy151⟩ := hex
    have hyA := mem_of_mem_erase hy
    have := hrest y hy; have := n152 y hyA
    have e : y = 151 := by omega
    exact e ▸ hyA
  exact h3 A hA hM c151 (fun x hx h => by have := hle x hx; have := n152 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1
