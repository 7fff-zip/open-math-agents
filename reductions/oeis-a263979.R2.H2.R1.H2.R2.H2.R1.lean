import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2
import Mathlib

namespace OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R1

open Finset ZMod
open scoped BigOperators Classical

/-- The explicit formula for the zero angular mode, including its pole and archimedean remainder. -/
def H1 : Prop :=
  ∀ Y : ℝ, 8000000000 ≤ Y →
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    let ρ (n : ℝ) := 1-(Real.log (n/(Real.sqrt 2*Y))/h)^2
    let disk (r : ℝ) := r * ∑' k : ℕ,
      ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
    let F (x : ℝ) := ((∑' z : ℤ×ℤ, Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) - 1)
  let U := (Set.Ioi (1:ℝ)).indicator F
  let L (s : ℂ) := (s*(s-1)*(mellin U s + mellin U (1-s))+1)/4
  let I := {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun w => L (w+2)) Set.univ z))) // v.1≠0}
  let H (z : ℂ) := ∫ u in -h..h, ((disk (1-(u/h)^2)/(4*h*D):ℝ):ℂ)*Complex.exp (Complex.I*z*(u:ℂ))
  let Z (i : I) :=
    let z : ℂ := i.val.1+2
    ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨z.re-1,z.im⟩:ℂ) * H ⟨z.im,1-z.re⟩
  let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
      e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
    let E := ∑ e ∈ A,
      let p := e.1
      let k := e.2
      (disk (ρ (p^k:ℕ))/(4*h*D)/(p:ℝ)^k)*Real.log p *
        (if p=2 then 1 else if p%4=1 then 2 else if Even k then 2 else 0)
  ∃ r : ℂ, ‖r‖≤1/10000 ∧ (E:ℂ)=1+r-∑' i, Z i

/-- The verified finite mass bounds the entire transformed zero sum. -/
def H2 : Prop :=
  (∃ S : Finset ℝ,
    (∀ t ∈ S, (0:ℝ) < t ∧ t ≤ 1536 ∧
      riemannZeta ⟨1/2,t⟩ * DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1/2,t⟩ = 0) ∧
    (S.filter (· < 22)).card ≤ 8 ∧
    (11112158070/10000000000:ℝ) ≤ ∑ t ∈ S, 15/(225/4+t^2)) →
  ∀ Y : ℝ, 8000000000 ≤ Y →
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
      let disk (r : ℝ) := r * ∑' k : ℕ,
      ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
    let F (x : ℝ) := ((∑' z : ℤ×ℤ, Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) - 1)
  let U := (Set.Ioi (1:ℝ)).indicator F
  let L (s : ℂ) := (s*(s-1)*(mellin U s + mellin U (1-s))+1)/4
  let I := {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun w => L (w+2)) Set.univ z))) // v.1≠0}
  let H (z : ℂ) := ∫ u in -h..h, ((disk (1-(u/h)^2)/(4*h*D):ℝ):ℂ)*Complex.exp (Complex.I*z*(u:ℂ))
  let Z (i : I) :=
    let z : ℂ := i.val.1+2
    ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨z.re-1,z.im⟩:ℂ) * H ⟨z.im,1-z.re⟩
  ‖∑' i, Z i‖ ≤ 352/100000

private lemma combine (E : ℝ) (r Z : ℂ) (hr : ‖r‖≤1/10000) (hZ : ‖Z‖≤352/100000)
    (he : (E:ℂ)=1+r-Z) : 9963/10000 ≤ E := by
  have h := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.add_re,Complex.one_re] at h
  linarith only [h,(abs_le.mp ((Complex.abs_re_le_norm r).trans hr)).1,
    (abs_le.mp ((Complex.abs_re_le_norm Z).trans hZ)).2]

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H2_R1_H2_R2.H2 := by
  intro formula bound mass Y hY
  obtain ⟨r,hr,he⟩ := formula Y hY
  exact combine _ r _ hr (bound mass Y hY) he

end OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R1
