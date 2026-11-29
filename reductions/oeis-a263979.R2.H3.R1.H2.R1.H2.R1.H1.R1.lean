import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

/-- Recover localization and residual mass from the sign intervals and logarithmic derivative estimates. -/
def H1 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let T := (Set.Ioi (1:ℝ)).indicator F
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  (∀ i : Fin 10, V (((B m i:ℝ)-1)/1000) * V ((B m i:ℝ)/1000) < 0) →
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  let A (u : ℚ) : ℚ := ∑ x : Bool × Fin 10,
    let g : ℚ := B m x.2
    let d := if x.1 then max |u-g/1000| |u-(g-1)/1000| else u+g/1000
    (3/2) / (9/4 + d^2)
  let N := if j=1 then 101 else if j=2 then 95 else 87
  (∀ k : ℕ, k ≤ N → (logDeriv L ⟨2,(k:ℝ)/4⟩).re - (A ((k:ℚ)/4):ℝ) ≤ 13/10) →
  (logDeriv L 2).re ≤ (![273061437/1000000000,422400946/1000000000,889031909/1000000000] : Fin 3 → ℝ) m →
  let T : ℝ := (![251056/10000,235498/10000,217417/10000] : Fin 3 → ℝ) m
  let R : ℝ := (![117/1000,122/1000,126/1000] : Fin 3 → ℝ) m
  ((∀ z : ℂ, L z=0 → |z.im|<T → z.re=1/2) ∧
    ∃ K : Finset ℝ, K.card≤20 ∧ (∀ t∈K, |t|≤26 ∧ L ⟨1/2,t⟩=0) ∧
      (logDeriv L 2).re - ∑ t ∈ K, (3/2)/((3/2)^2+t^2) ≤ R)
/-- Bound the derivative on the quarter grid after subtracting the twenty signed interval contributions. -/
def H2 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  let A (u : ℚ) : ℚ := ∑ x : Bool × Fin 10,
    let g : ℚ := B m x.2
    let d := if x.1 then max |u-g/1000| |u-(g-1)/1000| else u+g/1000
    (3/2) / (9/4 + d^2)
  let N := if j=1 then 101 else if j=2 then 95 else 87
  (∀ k : ℕ, k ≤ N → (logDeriv L ⟨2,(k:ℝ)/4⟩).re - (A ((k:ℚ)/4):ℝ) ≤ 13/10)

/-- The sharper logarithmic derivative bounds at the origin for the three angular harmonics. -/
def H3 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  (logDeriv L 2).re ≤ (![273061437/1000000000,422400946/1000000000,889031909/1000000000] : Fin 3 → ℝ) m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro infer_zero grid central m
  dsimp only
  intro sign
  exact infer_zero m sign (grid m) (central m)

end OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1_H1_R1
