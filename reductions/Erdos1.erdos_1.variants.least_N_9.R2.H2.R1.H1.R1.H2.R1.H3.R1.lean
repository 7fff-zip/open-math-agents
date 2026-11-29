import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1

/-! Split the maximum-153, second-largest-152 case by the third-largest element:
150..151, 147..149, 144..146, or at most 143. Each case is the original statement with
that extra hypothesis, so each one can be checked by a separate, smaller rejection search
(the subset lower bounds for maximum 153 put the third-largest element at 139 or above). -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H3_R1

open Finset

/-- The third-largest element lies in [150, 151]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 153) →
    (∃ x ∈ A, 150 ≤ x ∧ x ≤ 151) →
    (∀ x ∈ A, 151 < x → x = 153 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The third-largest element lies in [147, 149]. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 153) →
    (∃ x ∈ A, 147 ≤ x ∧ x ≤ 149) →
    (∀ x ∈ A, 149 < x → x = 153 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The third-largest element lies in [144, 146]. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 153) →
    (∃ x ∈ A, 144 ≤ x ∧ x ≤ 146) →
    (∀ x ∈ A, 146 < x → x = 153 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The third-largest element is at most 143. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 153) →
    (∀ x ∈ A, 143 < x → x = 153 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 A hA hM hs hc hsq hsum htwo
  have hle : ∀ x ∈ A, x ≤ 153 := fun x hx => (mem_Icc.mp (hA hx)).2
  have hsec : ∀ x ∈ A, 152 < x → x = 153 := fun x hx h => by have := hle x hx; omega
  by_cases c1 : ∃ x ∈ A, 150 ≤ x ∧ x ≤ 151
  · exact h1 A hA hM hs hsec c1
      (fun x hx h => by have := hle x hx; omega) hc hsq hsum htwo
  have n1 : ∀ x ∈ A, ¬ (150 ≤ x ∧ x ≤ 151) := fun x hx h => c1 ⟨x, hx, h⟩
  by_cases c2 : ∃ x ∈ A, 147 ≤ x ∧ x ≤ 149
  · exact h2 A hA hM hs hsec c2
      (fun x hx h => by have := hle x hx; have := n1 x hx; omega) hc hsq hsum htwo
  have n2 : ∀ x ∈ A, ¬ (147 ≤ x ∧ x ≤ 149) := fun x hx h => c2 ⟨x, hx, h⟩
  by_cases c3 : ∃ x ∈ A, 144 ≤ x ∧ x ≤ 146
  · exact h3 A hA hM hs hsec c3
      (fun x hx h => by have := hle x hx; have := n1 x hx; have := n2 x hx; omega) hc hsq hsum htwo
  have n3 : ∀ x ∈ A, ¬ (144 ≤ x ∧ x ≤ 146) := fun x hx h => c3 ⟨x, hx, h⟩
  exact h4 A hA hM hs hsec
    (fun x hx h => by have := hle x hx; have := n1 x hx; have := n2 x hx; have := n3 x hx; omega) hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H3_R1
