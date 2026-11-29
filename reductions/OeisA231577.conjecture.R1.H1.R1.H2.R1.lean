import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1

/-!
The exact primality certificates for these disjoint intervals can be checked
independently. The intervals divide the computational work across four files.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 480 < n → n ≤ 3873 → 0 < OeisA231577.a n

def H2 : Prop :=
  ∀ n : ℕ, 3873 < n → n ≤ 14244 → 0 < OeisA231577.a n

def H3 : Prop :=
  ∀ n : ℕ, 14244 < n → n ≤ 15528 → 0 < OeisA231577.a n

def H4 : Prop :=
  ∀ n : ℕ, 15528 < n → n ≤ 20000 → 0 < OeisA231577.a n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA231577_conjecture_R1_H1_R1.H2 := by
  intro c1 c2 c3 c4 n hlo hhi
  by_cases h1 : n ≤ 3873
  · exact c1 n hlo h1
  by_cases h2 : n ≤ 14244
  · exact c2 n (by omega) h2
  by_cases h3 : n ≤ 15528
  · exact c3 n (by omega) h3
  exact c4 n (by omega) hhi

end OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
