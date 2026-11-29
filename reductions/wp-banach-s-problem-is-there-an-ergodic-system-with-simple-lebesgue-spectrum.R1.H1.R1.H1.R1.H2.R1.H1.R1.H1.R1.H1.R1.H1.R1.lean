import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate FourierTransform
noncomputable section
def H1 : Prop := 
 let U:=UnitAddCircle;let T:=U×U×U;let μ:=AddCircle.haarAddCircle (T:=(1:ℝ));let ν:=μ.prod (μ.prod μ)
 let M:=λ {V:ℝ→ℝ}(h:Periodic V 1)(β:Equiv.Perm T)(k:ℤ)(x:T)=>β.symm ((β x).1+k • (h.lift (β x).2.1:U),(β x).2)
 ∀(n:ℕ)(τ:Fin n→Fin n),
 let P:=Fin n→U→ℝ;let Z:=Fin n→ℂ;let F:=Fin n→T→ℂ
 let S:=λ(v:F)(p:P)(V:ℝ→ℝ)(o l u:ℝ)=>∃(I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
 Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
 (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (λ y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (λ y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity λ y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (λ z=>ENNReal.ofReal (f i z)))∧
 v=(λ k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(λ k z=>∑i,if c i=k then f i z else 0)
 ∀(b:Z),Involutive τ→(∀ i,‖b i‖≤1)→(∀ i,b (τ i)=conj (b i))→∀ v p V o l u (h:Periodic V 1),S v p V o l u→∀(N:ℕ)(s d:ℝ),0<s→0<d→d≤1/100→
 let m:=λ(p:P)=>∫z,∑i,p i z ∂μ
 m p<2→∃(t:ℕ)(a:ℝ)(q:C(U,ℂ)),(∀ z,‖q z‖≤2)∧0<a∧6*a≤1∧d/2≤t*a^2∧t*a^2≤d∧(∫z,Real.sqrt (∑i,p i z)*‖(∑i,((p i z/(∑j,p j z):ℝ):ℂ)*b i)-q z‖^2 ∂μ)≤d∧∀ e>0,∃B:(j:ℕ)→(Fin j→ℤ)→ℤ,∀ L:Fin t→ℤ,(∀ j:Fin t,B j (λ i=>L ⟨i.val,i.isLt.trans j.isLt⟩)<L j)→∃ f p' W,∃(g:Periodic W 1)(l u r:ℝ)(β:Equiv.Perm T),S f p' W 0 l u∧m p'< min 2 (m p+s)∧0<r∧r< min s (1/8)∧r<l∧u<1-r∧(∀ x∈Ioo r (1-r),0<deriv W x)∧Continuous β∧MeasurePreserving β ν ν∧(∀ i,Real.sqrt (∫x,‖v i x-f i (β x)‖^2 ∂ν)<s)∧(∀ k:ℤ,k.natAbs≤N→∀ x,dist (M g β k x) (M h (Equiv.refl T) k x)<s)∧(∑i,∫z,|p i z*(∏j,(1+2*a*((b i-q z)*conj (fourier 1 (L j • z))).re))-p' i z| ∂μ)≤e

def H2 : Prop := 
 let U:=UnitAddCircle;let μ:Measure U:=AddCircle.haarAddCircle
 ∀ (m n:ℕ)(p:Fin m→U→ℝ)(b:Fin m→ℂ)(q A:U→ℂ)(k:ℕ)(l d v:ℝ),
 let S:=fun(f:Fin m→U→ℝ) z=>∑i,f i z
 let E:=fun(f:Fin m→U→ℝ)(a:U→ℂ)(t:ℂ) z=>∑i,f i z*‖a z-t*b i‖^2
 (∀ i z,0≤p i z)→(∀ i,Continuous (p i))→(∀ i,‖b i‖≤1)→ Continuous q→(∀ z,‖q z‖≤2)→ Continuous A→0<l→6*l≤1→0<d→d≤1/100→d/2≤n*l^2→n*l^2≤d→(∫z,S p z ∂μ)≤2→(∫z,Real.sqrt (S p z)*‖(∑i,((p i z/S p z:ℝ):ℂ)*b i)-q z‖^2 ∂μ)≤d→0<v→
 ∃ e:ℝ,0<e∧∀ B:(j:ℕ)→(Fin j→ℤ)→ℤ,∃ L:Fin n→ℤ,(∀ j,0<L j)∧(∀ j:Fin n,B j (fun i=>L ⟨i.val,i.isLt.trans j.isLt⟩)<L j)∧∀ f:Fin m→U→ℝ,(∀ i,Continuous (f i))→(∀ i z,0≤f i z)→
 (∑i,∫z,|p i z*(∏j,(1+2*l*((b i-q z)*conj (fourier 1 (L j • z))).re))-f i z| ∂μ)≤e→
 (∫z,Real.sqrt (S p z) ∂μ)-300*d^2-v≤∫z,Real.sqrt (S f z) ∂μ ∧
 (∑i,∫z,f i z*‖A z+(q z+((n:ℂ)*(l:ℂ))⁻¹*∑j,fourier 1 (L j • z))-((k:ℂ)+1)*b i‖^2 ∂μ)≤(∫z,E p A k z ∂μ)+4/d+v


theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := fun h t => by
  classical
  dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1]
  intro n τ b ht hb hbr v p V o l u hV hin hm k N A s d hA hs hd hu
  let U := UnitAddCircle
  let μ := AddCircle.haarAddCircle (T:=(1:ℝ))
  let T := U×U×U
  let P:=Fin n→U→ℝ;let Z:=Fin n→ℂ;let F:=Fin n→T→ℂ
  let S:=λ(v:F)(p:P)(V:ℝ→ℝ)(o l u:ℝ)=>∃(I:Type)(_:Fintype I)(j:I→ℤ)(A:I→U×U→ℂ)(G:I→U→ℝ→ℂ)(t:I→I)(c:I→Fin n)(f:I→C(U,ℝ))(r:ℝ)(h:Periodic V 1),
  Injective j∧(∀ i,j i≠0)∧o≤l∧u≤o+1∧l≤u∧0<r∧ContDiff ℝ ∞ V∧(∀ x∈Icc (l-2*r) (u+2*r),0<deriv V x)∧
  (∀ i, Continuous (A i)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>A i (y.1,y.2))∧(∀ x y,‖A i (x,y)‖=‖A i (x,0)‖)∧(∀ a (x:ℝ),x∈Ioc o (o+1)→A i (x,a)=G i a x)∧(∀ a,ContDiff ℝ 2 (G i a))∧Continuous (G i).uncurry∧Continuous (λ y:U×ℝ=>deriv (G i y.1) y.2)∧ContDiff ℝ ∞ (λ y:ℝ×ℝ=>G i y.2 y.1)∧(∀ a,support (G i a)⊆Ioc l u)∧(∀ a x,‖G i a x‖=‖G i 0 x‖)∧j (t i)= -j i∧(∀ y,A (t i) y=conj (A i y))∧(∀ a x,G (t i) a x=conj (G i a x))∧c (t i)=τ (c i)∧(∀ z,0≤f i z)∧Measure.map (λ y:U×U=>j i • (h.lift y.1:U)) ((μ.prod μ).withDensity λ y=>ENNReal.ofReal (‖A i y‖^2))=μ.withDensity (λ z=>ENNReal.ofReal (f i z)))∧
  v=(λ k x=>∑i,if c i=k then A i x.2*fourier (j i) x.1 else 0)∧p=(λ k z=>∑i,if c i=k then f i z else 0)
  have props {v p V o l u} (hh : S v p V o l u) : (∀ i,Continuous (v i)) ∧ (∀ i, Continuous (p i)) ∧ ∀ i z, 0 ≤ p i z := by
    rcases hh with ⟨I,fi,j,A,G,t,c,f,r,h,_,_,_,_,_,_,_,_,hall,rfl,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro k; apply continuous_finsetSum; intro i hi
      by_cases h : c i=k
      · simp only [h,if_true];exact ((hall i).1.comp continuous_snd).mul ((fourier (j i)).continuous.comp continuous_fst)
      · simp only [h,if_false];exact continuous_const
    · intro k; apply continuous_finsetSum; intro i hi
      by_cases h : c i=k <;> simp only [h,if_true,if_false];exact (f i).continuous;exact continuous_const
    · intro k z;apply Finset.sum_nonneg; intro i hi;split_ifs
      · exact (hall i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z
      · exact le_rfl
  have h₀ := props hin
  obtain ⟨m,a,q,hq,ha,h6,hlo,hhi,hqe,hmodel⟩ := h n τ b ht hb hbr v p V o l u hV hin N s d hs hd hu hm
  obtain ⟨e,he,sel⟩ := t n m p b q A k a d (d^2) h₀.2.2 h₀.2.1 hb q.continuous hq hA ha h6 hd hu hlo hhi hm.le hqe (sq_pos_of_pos hd)
  obtain ⟨M,hM⟩ := hmodel e he
  obtain ⟨L,_,hL,hselect⟩ := sel M
  obtain ⟨f,p',W,g,l',u',r,β,hS,hm',hr,hrs,hrl,hru,hdW,hβ,mp,hdist,hjet,hl1⟩ := hM L hL
  have h₁ := props hS
  obtain ⟨hhell,hpred⟩ := hselect p' h₁.2.1 h₁.2.2 hl1
  let B := fun z : U => A z+(q z+((m:ℂ)*(a:ℂ))⁻¹*∑ j, fourier 1 (L j • z))
  have hB : Continuous B := by dsimp [B];fun_prop
  refine ⟨f,p',W,g,l',u',β,B,r,hS,hB,?_,?_,hm',hr,hrs,hrl,hru,hdW,hβ,mp,fun i=>⟨h₀.1 i,h₁.1 i,hdist i⟩,hjet⟩
  · rw [integral_finsetSum]; simp only [Nat.cast_add,Nat.cast_one]; refine hpred.trans ?_
    have small : d^2 ≤ 1/d := by rw [le_div_iff₀ hd]; nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 1-d by linarith),sq_nonneg (1-d)]
    linarith [show 4/d+1/d=5/d by ring]
    intro i hi;apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (h₁.2.1 i).mul ((hB.sub continuous_const).norm.pow 2)
  · linarith

end
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
