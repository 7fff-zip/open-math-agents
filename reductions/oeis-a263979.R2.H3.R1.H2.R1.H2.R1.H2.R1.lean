import OMAReductions.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Separate the absolute explicit formula for an annular Hecke moment from the
transform and zero-mass estimates. Each zero is counted with its divisor multiplicity. -/

namespace OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- Absolute convergence and the explicit formula with the archimedean remainder. -/
def H1 : Prop :=
  ∀ m : Fin 3,
  let j := m.val+1
  let F (x : ℝ) := ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let L (s : ℂ) := (Real.pi:ℂ)^(2*j)/4 * mellin F (s+(2*j:ℕ))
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
  let I := {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun z => L (z+2)) Set.univ z))) // v.1≠0}
  let H (z : ℂ) := ∫ u in -h..h, ((disk (1-(u/h)^2)/(4*h*D):ℝ):ℂ)*Complex.exp (Complex.I*z*(u:ℂ))
  let Z (i : I) :=
    let z : ℂ := i.val.1+2
    ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨z.re-1,z.im⟩:ℂ) * H ⟨z.im,1-z.re⟩
  Summable (fun i => ‖Z i‖) ∧ ‖(E j:ℂ) + ∑' i, Z i‖ < 1/1000000

/-- The low and high zero contributions obey the mode-specific budget. -/
def H2 : Prop :=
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
  let disk (r : ℝ) := r * ∑' k : ℕ,
    ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
  let I := {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun z => L (z+2)) Set.univ z))) // v.1≠0}
  let H (z : ℂ) := ∫ u in -h..h, ((disk (1-(u/h)^2)/(4*h*D):ℝ):ℂ)*Complex.exp (Complex.I*z*(u:ℂ))
  let Z (i : I) :=
    let z : ℂ := i.val.1+2
    ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨z.re-1,z.im⟩:ℂ) * H ⟨z.im,1-z.re⟩
  Summable (fun i => ‖Z i‖) → ‖∑' i, Z i‖ ≤ (![1107/10000,1157/10000,1327/10000] : Fin 3 → ℝ) m - 1/1000000

private lemma combine (x : ℝ) (z : ℂ) (v : ℝ)
    (hx : ‖(x:ℂ)+z‖ < 1/1000000) (hz : ‖z‖ ≤ v-1/1000000) : |x| ≤ v := by
  have h := norm_sub_le ((x:ℂ)+z) z
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at h
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ m
  dsimp only
  intro h Y hY
  obtain ⟨hs,he⟩ := h₁ m Y hY
  exact combine _ _ _ he (h₂ m h Y hY hs)

end OMA.R_oeis_a263979_R2_H3_R1_H2_R1_H2_R1_H2_R1
