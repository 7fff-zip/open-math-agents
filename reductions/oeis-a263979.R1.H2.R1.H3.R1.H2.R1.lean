import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1
import Mathlib

/-! Pass from a finite zero certificate to all three Euler moments. Statements and proof ingredients come from the verified R2 angular-moment argument. -/

namespace OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- Thirty signed intervals for the three square-lattice harmonics. -/
def H1 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let B : Fin 3 → Fin 10 → ℕ := ![
    ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
    ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
    ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B m i:ℝ)-1)/1000) * V ((B m i:ℝ)/1000) < 0

/-- The real parts of the logarithmic derivative on the quarter grid and at the origin. -/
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
  (∀ k : ℕ, k ≤ N → (logDeriv L ⟨2,(k:ℝ)/4⟩).re - (A ((k:ℚ)/4):ℝ) ≤ 13/10) ∧
  (logDeriv L 2).re ≤ (![273061437/1000000000,422400946/1000000000,889031909/1000000000] : Fin 3 → ℝ) m

/-- Use these data to locate low zeros and control residual mass. -/
def H3 : Prop :=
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

/-- Bound each Euler moment using its zero location and residual mass. -/
def H4 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
  let T : ℝ := (![251056/10000,235498/10000,217417/10000] : Fin 3 → ℝ) m
  let R : ℝ := (![117/1000,122/1000,126/1000] : Fin 3 → ℝ) m
  ((∀ z : ℂ, L z=0 → |z.im|<T → z.re=1/2) ∧
    ∃ K : Finset ℝ, K.card≤20 ∧ (∀ t∈K, |t|≤26 ∧ L ⟨1/2,t⟩=0) ∧
      (logDeriv L 2).re - ∑ t ∈ K, (3/2)/((3/2)^2+t^2) ≤ R) →
  ∀ Y : ℝ, 8000000000 ≤ Y →
  let h := Real.log 2 / 2
  let b : ℝ := 13/2
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  let ρ (p : ℝ) := 1-(Real.log (p/(Real.sqrt 2*Y))/h)^2
  let disk (r : ℝ) := r * ∑' k : ℕ,
    ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
  let N (v : ℕ×ℕ) := v.1^2+v.2^2
  let θ (p : ℕ) :=
    let v := if hv : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ N v=p then Classical.choose hv else (0,0)
    (⟨v.1,v.2⟩ : ℂ).arg
  let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
    e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
  let E (j : ℕ) := ∑ e ∈ A,
    let p := e.1
    let k := e.2
    let u := (p^k:ℕ)
    (disk (ρ u)/(4*h*D)/(p:ℝ)^k)*Real.log p *
      (if p=2 then (-1:ℝ)^(j*k) else if p%4=1 then 2*Real.cos ((4:ℝ)*j*k*θ p)
       else if Even k then 2 else 0)
  |E j| ≤ (![1107/10000,1157/10000,1327/10000] : Fin 3 → ℝ) m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a263979_R1_H2_R1_H3_R1.H2 := by
  intro signs stats locate estimate Y hY
  exact ⟨estimate 0 (locate 0 (signs 0) (stats 0).1 (stats 0).2) Y hY,
    estimate 1 (locate 1 (signs 1) (stats 1).1 (stats 1).2) Y hY,
    estimate 2 (locate 2 (signs 2) (stats 2).1 (stats 2).2) Y hY⟩

end OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1
