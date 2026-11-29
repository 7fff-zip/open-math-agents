import OMAReductions.R_oeis_a263979_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R1

open Finset ZMod
open scoped BigOperators Classical

/-- Evaluate the right-line integral using the Euler series and the residues of the pole and gamma factors. -/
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
  let H (z : ℂ) := ∫ u in -h..h, ((disk (1-(u/h)^2)/(4*h*D):ℝ):ℂ)*Complex.exp (Complex.I*z*(u:ℂ))
  let M (s : ℂ) := ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨s.re-1,s.im⟩:ℂ) * H ⟨s.im,1-s.re⟩
  let line (t : ℝ) := 2+(t:ℂ)*Complex.I
  let J := ((1/(2*Real.pi):ℝ):ℂ)*(∫ t : ℝ, M (line t)*logDeriv L (line t))
  let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
      e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
    let E := ∑ e ∈ A,
      let p := e.1
      let k := e.2
      (disk (ρ (p^k:ℕ))/(4*h*D)/(p:ℝ)^k)*Real.log p *
        (if p=2 then 1 else if p%4=1 then 2 else if Even k then 2 else 0)
  ∃ r : ℂ, ‖r‖≤1/10000 ∧ (E:ℂ)=1+r-J

/-- The completed logarithmic derivative evaluates the normalized contour integral as a sum over the divisor. -/
def H2 : Prop :=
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
  let M (s : ℂ) := ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨s.re-1,s.im⟩:ℂ) * H ⟨s.im,1-s.re⟩
  let line (t : ℝ) := 2+(t:ℂ)*Complex.I
  let J := ((1/(2*Real.pi):ℝ):ℂ)*(∫ t : ℝ, M (line t)*logDeriv L (line t))
  (∑' i : I, M (i.val.1+2)) = J

/-- The finite zero-free rectangle localizes the low Gaussian zeros. Reflection preserves the full reciprocal mass. -/
def H3 : Prop :=
  (∀ z : ℂ, 17/20 < z.re → z.re < 1 → 0 ≤ z.im → z.im ≤ 35 →
    riemannZeta z * DirichletCharacter.LFunction (χ₄.ringHomComp (Int.castRingHom ℂ)) z ≠ 0) →
  let F (x : ℝ) := (∑' z : ℤ×ℤ, Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) - 1
  let U := (Set.Ioi (1:ℝ)).indicator F
  let L (s : ℂ) := (s*(s-1)*(mellin U s + mellin U (1-s))+1)/4
  let I := {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun w => L (w+2)) Set.univ z))) // v.1≠0}
  let β (i : I) := (i.val.1+2).re
  let γ (i : I) := (i.val.1+2).im
  let μ (i : I) := (2-β i)/((2-β i)^2+(γ i)^2)
  ∃ e : I ≃ I, (∀ i, 0≤β i ∧ β i≤1) ∧ (∀ i, β (e i)=1-β i) ∧
    (∀ i, |γ (e i)|=|γ i|) ∧ (∀ i, |γ i|≤35 → β i≤17/20) ∧
    Summable μ ∧ (∑' i, μ i) ≤ 36/100

/-- Reflected mass bounds imply the high-scale radial Fourier estimate. -/
def H4 : Prop :=
  ∀ (I : Type) (β γ : I → ℝ),
  let μ (i : I) := (2-β i)/((2-β i)^2+(γ i)^2)
  (∃ e : I ≃ I, (∀ i, 0≤β i ∧ β i≤1) ∧ (∀ i, β (e i)=1-β i) ∧
    (∀ i, |γ (e i)|=|γ i|) ∧ (∀ i, |γ i|≤35 → β i≤17/20) ∧
    Summable μ ∧ (∑' i, μ i) ≤ 36/100) →
  ∀ Y : ℝ, 10^35 ≤ Y →
  let h := Real.log 2/2
  let b : ℝ := 13/2
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  let disk (r : ℝ) := r * ∑' k : ℕ, ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
  let H (z : ℂ) := ∫ u in -h..h, ((disk (1-(u/h)^2)/(4*h*D):ℝ):ℂ)*Complex.exp (Complex.I*z*(u:ℂ))
  ‖∑' i : I, ((Real.sqrt 2*Y:ℝ):ℂ)^(⟨β i-1,γ i⟩:ℂ) * H ⟨γ i,1-β i⟩‖ ≤ 252/1000
  
section

private theorem combine (E : ℝ) (r Z : ℂ) (hr : ‖r‖≤1/10000) (hZ : ‖Z‖≤252/1000)
    (he : (E:ℂ)=1+r-Z) : 747/1000 ≤ E := by
  have h := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.add_re,Complex.one_re] at h
  linarith only [h,(abs_le.mp ((Complex.abs_re_le_norm r).trans hr)).1,
    (abs_le.mp ((Complex.abs_re_le_norm Z).trans hZ)).2]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a263979_R1_H2_R1_H2_R1.H2 := by
  intro hEuler hContour hStats hTransform hRect Y hY
  have hy : (8000000000:ℝ) ≤ Y := by linarith
  obtain ⟨r,hr,he⟩ := hEuler Y hy
  have hz := hContour Y hy
  let F (x : ℝ) := (∑' z : ℤ×ℤ, Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) - 1
  let U := (Set.Ioi (1:ℝ)).indicator F
  let L (s : ℂ) := (s*(s-1)*(mellin U s + mellin U (1-s))+1)/4
  let I := {v : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor (fun w => L (w+2)) Set.univ z))) // v.1≠0}
  let β (i : I) := (i.val.1+2).re
  let γ (i : I) := (i.val.1+2).im
  have hbudget := hTransform I β γ (hStats hRect) Y hY
  exact combine _ r _ hr hbudget (he.trans (congrArg (fun z : ℂ => 1+r-z) hz.symm))

end
end OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R1
