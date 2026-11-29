import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
The degree-twelve sign certificate has twenty endpoint values. Each of the
first three blocks contains four endpoints. The last block contains eight.
The boundaries are stated in zero-based interval indices.
-/

namespace OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1_H3_R1

open scoped BigOperators Classical

/-- First and second degree-twelve isolating intervals. -/
def H1 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, i.val < 2 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Third and fourth degree-twelve isolating intervals. -/
def H2 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 2 ≤ i.val → i.val < 4 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Fifth and sixth degree-twelve isolating intervals. -/
def H3 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 4 ≤ i.val → i.val < 6 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Seventh through tenth degree-twelve isolating intervals. -/
def H4 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 6 ≤ i.val → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1.H3 := by
  intro ha hb hc hd
  dsimp only [OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1.H3]
  intro i
  by_cases h2 : i.val < 2
  · exact ha i h2
  by_cases h4 : i.val < 4
  · exact hb i (by omega) h4
  by_cases h6 : i.val < 6
  · exact hc i (by omega) h6
  exact hd i (by omega)

end OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H1_R1_H3_R1
