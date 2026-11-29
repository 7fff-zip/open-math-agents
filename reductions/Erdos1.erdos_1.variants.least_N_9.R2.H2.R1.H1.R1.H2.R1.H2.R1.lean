import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1

/-! Split the maximum-153 case with second-largest element 150 or 151 by the second-largest
element and the third-largest element: (151, third 148..150), (151, third at most 147),
(150, third 147..149), (150, third at most 146). Each case is a smaller rejection search. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

/-- The second-largest element is 151 and the third-largest lies in [148, 150]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 151 ∈ A → (∀ x ∈ A, 151 < x → x = 153) →
    (∃ x ∈ A, 148 ≤ x ∧ x ≤ 150) →
    (∀ x ∈ A, 150 < x → x = 153 ∨ x = 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 151 and the third-largest is at most 147. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 151 ∈ A → (∀ x ∈ A, 151 < x → x = 153) →
    (∀ x ∈ A, 147 < x → x = 153 ∨ x = 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 150 and the third-largest lies in [147, 149]. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 150 ∈ A → (∀ x ∈ A, 150 < x → x = 153) →
    (∃ x ∈ A, 147 ≤ x ∧ x ≤ 149) →
    (∀ x ∈ A, 149 < x → x = 153 ∨ x = 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 150 and the third-largest is at most 146. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 150 ∈ A → (∀ x ∈ A, 150 < x → x = 153) →
    (∀ x ∈ A, 146 < x → x = 153 ∨ x = 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 A hA hM hex hle2 hc hsq hsum htwo
  have hle : ∀ x ∈ A, x ≤ 153 := fun x hx => (mem_Icc.mp (hA hx)).2
  have hle' : ∀ x ∈ A, x = 153 ∨ x ≤ 151 := fun x hx => by
    by_cases h : x = 153
    · exact Or.inl h
    · exact Or.inr (hle2 x (mem_erase.mpr ⟨h, hx⟩))
  by_cases c151 : 151 ∈ A
  · have hsec : ∀ x ∈ A, 151 < x → x = 153 := fun x hx h => by
      have := hle x hx; have := hle' x hx; omega
    by_cases c1 : ∃ x ∈ A, 148 ≤ x ∧ x ≤ 150
    · exact h1 A hA hM c151 hsec c1
        (fun x hx h => by have := hle x hx; have := hle' x hx; omega) hc hsq hsum htwo
    have n1 : ∀ x ∈ A, ¬ (148 ≤ x ∧ x ≤ 150) := fun x hx h => c1 ⟨x, hx, h⟩
    exact h2 A hA hM c151 hsec
      (fun x hx h => by have := hle x hx; have := hle' x hx; have := n1 x hx; omega)
      hc hsq hsum htwo
  have n151 : ∀ x ∈ A, x ≠ 151 := fun x hx e => c151 (e ▸ hx)
  have c150 : 150 ∈ A := by
    obtain ⟨y, hy, hy150⟩ := hex
    have hyA := mem_of_mem_erase hy
    have := hle' y hyA; have := (mem_erase.mp hy).1; have := n151 y hyA
    have e : y = 150 := by omega
    exact e ▸ hyA
  have hsec : ∀ x ∈ A, 150 < x → x = 153 := fun x hx h => by
    have := hle x hx; have := hle' x hx; have := n151 x hx; omega
  by_cases c3 : ∃ x ∈ A, 147 ≤ x ∧ x ≤ 149
  · exact h3 A hA hM c150 hsec c3
      (fun x hx h => by have := hle x hx; have := hle' x hx; have := n151 x hx; omega)
      hc hsq hsum htwo
  have n3 : ∀ x ∈ A, ¬ (147 ≤ x ∧ x ≤ 149) := fun x hx h => c3 ⟨x, hx, h⟩
  exact h4 A hA hM c150 hsec
    (fun x hx h => by
      have := hle x hx; have := hle' x hx; have := n151 x hx; have := n3 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H2_R1
