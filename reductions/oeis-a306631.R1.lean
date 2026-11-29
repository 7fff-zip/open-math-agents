import OMAStatements.S_oeis_a306631
import Mathlib
/-! Alcover's 2019 rounding conjecture. The large-index bounds are Theorem 1.3 of
Banerjee, Paule, Radu and Zeng, New inequalities for p(n) and log p(n),
Ramanujan Journal 61 (2023). The finite half-integer brackets have a separate
kernel-checked certificate using Euler's pentagonal number theorem. -/
namespace OMA.R_oeis_a306631_R1
open OMA.S_oeis_a306631
def H1 : Prop := ∀ n : ℕ, 1≤n →
  f n*(1-1/(2*Real.sqrt n)) < (Fintype.card (Nat.Partition n):ℝ) ∧
  (Fintype.card (Nat.Partition n):ℝ) < f n*(1-1/(3*Real.sqrt n))

def H2 : Prop := ∀ n : ℕ, 10≤n → n<121 →
  f ((n:ℝ)-1/2) < (Fintype.card (Nat.Partition n):ℝ) ∧
  (Fintype.card (Nat.Partition n):ℝ) < f ((n:ℝ)+1/2)
end OMA.R_oeis_a306631_R1
namespace OMA.R_oeis_a306631_R1
open OMA.S_oeis_a306631 Set Real
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306631.main := by
  intro hyp hs
  let edge : ℝ := 6 / Real.pi^2
  let C : ℝ := Real.pi * Real.sqrt (2/3)
  have cpos : 0<C := mul_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  have c_sq : C^2 = Real.pi^2 * (2/3) := by
    rw [show C=Real.pi *Real.sqrt (2/3) from rfl,mul_pow,Real.sq_sqrt (by norm_num)]
  have edge_pos : 0<edge := by unfold edge; positivity
  have f_eq (x:ℝ) : f x = Real.exp (C*Real.sqrt x)/(4*x*Real.sqrt 3) := by
    unfold f C
    rw [show 2*x/3=(2/3)*x by ring,Real.sqrt_mul (by norm_num : 0≤(2/3:ℝ))]
    rw [mul_assoc Real.pi]
  have continuous_f : ContinuousOn f (Ici edge) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have xp:=edge_pos.trans_le hx
    positivity
  have mono_f : StrictMonoOn f (Ici edge) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    have xp:=edge_pos.trans hx
    have rt:=Real.sqrt_pos.2 xp
    have rs:=Real.sq_sqrt xp.le
    have lower : 2 < C*Real.sqrt x := by
      have h : 6 < x*Real.pi^2 := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hx
      have sq : 4 < (C*Real.sqrt x)^2 := by rw [mul_pow,c_sq,rs];nlinarith
      nlinarith [mul_pos cpos rt]
    let g := fun y:ℝ=>Real.exp (C*Real.sqrt y)/(4*y*Real.sqrt 3)
    have same : f =ᶠ[nhds x] g := by
      filter_upwards [eventually_gt_nhds xp] with y hy using f_eq y
    rw [same.deriv_eq]
    have der := (((Real.hasDerivAt_sqrt xp.ne').const_mul C).exp).div
      (((hasDerivAt_id x).const_mul 4).mul_const (Real.sqrt 3)) (by dsimp;positivity)
    change 0<deriv g x
    rw [show deriv g x=_ from der.deriv]
    dsimp
    apply div_pos _ (by positivity)
    have ee:=Real.exp_pos (C*Real.sqrt x)
    have rr : Real.sqrt 3>0 := by positivity
    field_simp [rt.ne']
    have A : 0 < C*x - Real.sqrt x*2 := by nth_rw 1 [←rs]; nlinarith [mul_pos rt (sub_pos.mpr lower)]
    simpa using mul_pos (mul_pos (mul_pos ee (by norm_num : (0:ℝ)<4)) rr) A
  have round_from_bracket {n m:ℕ} (hn:9<n)
     (lo : f ((n:ℝ)-1/2) < (m:ℝ)) (hi : (m:ℝ) < f ((n:ℝ)+1/2)) : a m=(n:ℤ) := by
    have edgeL : edge ≤ (n:ℝ)-1/2 := by
      have N : 9<(n:ℝ) := by exact_mod_cast hn
      have p:=Real.pi_gt_three
      unfold edge
      apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
      nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤n-1/2 by linarith) (sq_nonneg Real.pi)]
    have le : (n:ℝ)-1/2 ≤ n+1/2 := by linarith
    have range := intermediate_value_Icc le (continuous_f.mono (fun x hx=>edgeL.trans hx.1))
    obtain ⟨z,hz,hzm⟩ := range (show (m:ℝ)∈Icc (f ((n:ℝ)-1/2)) (f ((n:ℝ)+1/2)) from ⟨lo.le,hi.le⟩)
    have strict : z < n+1/2 := lt_of_le_of_ne hz.2 (fun h=>by rw [←h,hzm] at hi;exact hi.false)
    let A := {x:ℝ | edge≤x ∧ (m:ℝ)≤f x}
    have mem : z∈A := ⟨edgeL.trans hz.1,hzm.ge⟩
    have lub : (n:ℝ)-1/2 ≤ sInf A := by
      apply le_csInf ⟨_,mem⟩
      intro x hx
      by_contra! b
      have := mono_f hx.1 edgeL b
      exact (not_lt_of_ge hx.2) (this.trans lo)
    have ub := (csInf_le (show BddBelow A from ⟨edge,fun _ h=>h.1⟩) mem).trans_lt strict
    exact round_eq_iff.mpr (by exact_mod_cast (show sInf A∈Ico ((n:ℝ)-1/2) (n+1/2) from ⟨lub,ub⟩))
  have tail_bound (hyp : H1) (n:ℕ) (hn:121≤n) :
    f ((n:ℝ)-1/2) < (Fintype.card (Nat.Partition n):ℝ) ∧
    (Fintype.card (Nat.Partition n):ℝ) < f ((n:ℝ)+1/2) := by
    let x:ℝ:=n
    let y:=x-1/2
    let r:=Real.sqrt x
    let s:=Real.sqrt y
    have hx : 121≤x := by dsimp [x]; exact_mod_cast hn
    have xp : 0<x := by linarith
    have yp : 0<y := by dsimp [y];linarith
    have rs : r^2=x := Real.sq_sqrt xp.le
    have ss : s^2=y := Real.sq_sqrt yp.le
    have rp : 0<r := Real.sqrt_pos.2 xp
    have sp : 0<s := Real.sqrt_pos.2 yp
    have rr : 11≤r := by nlinarith
    have sr : s<r := Real.sqrt_lt_sqrt yp.le (by dsimp [y];linarith)
    have cs : (5/2:ℝ)<C := by
      have pp:=Real.pi_gt_d2
      have a:=c_sq
      nlinarith [cpos,sq_nonneg (Real.pi-3.14)]
    have gap : (5/(8*r):ℝ)< C*(r-s) := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have dy : (r-s)*(r+s)=1/2 := by dsimp [y] at ss;nlinarith
      nlinarith [mul_pos (sub_pos.mpr cs) (sub_pos.mpr sr),mul_pos (sub_pos.mpr sr) (sub_pos.mpr sr),
        mul_pos (sub_pos.mpr cs) (mul_pos rp (sub_pos.mpr sr))]
    have factor : 1 < (1-1/(2*r))*(y/x)*(1+5/(8*r)) := by
      rw [←rs]
      dsimp [y]
      rw [←rs]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr rr) (sq_nonneg r),sq_nonneg (r-1),rp]
    obtain ⟨hlo,hhi⟩:=hyp n (by omega)
    have r3 : 0<Real.sqrt 3 := by positivity
    have main : f y < f x*(1-1/(2*r)) := by
      rw [f_eq,f_eq]
      change Real.exp (C*s)/(4*y*Real.sqrt 3) < Real.exp (C*r)/(4*x*Real.sqrt 3)*(1-1/(2*r))
      rw [show C*r=C*s+C*(r-s) by ring,Real.exp_add]
      have gt := gap.trans_le (by linarith [Real.add_one_le_exp (C*(r-s))] : C*(r-s) ≤ Real.exp (C*(r-s))-1)
      have a : 0<1-1/(2*r) := by rw [sub_pos,div_lt_one (by positivity)];linarith
      have E : 1 < (1-1/(2*r))*(y/x)*Real.exp (C*(r-s)) :=
        factor.trans (mul_lt_mul_of_pos_left (by linarith) (mul_pos a (div_pos yp xp)))
      have z:=Real.exp_pos (C*s)
      field_simp at E ⊢
      nlinarith [mul_pos (mul_pos (mul_pos z r3) rp) (sub_pos.mpr E)]
    refine ⟨main.trans hlo,?_⟩
    have fx : 0<f x := by unfold f;positivity
    have low : edge≤x := by
      unfold edge
      apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
      nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_right hx (sq_nonneg Real.pi)]
    exact hhi.trans ((mul_lt_of_lt_one_right fx (by change 1-1/(3*r)<1; linarith [div_pos zero_lt_one (mul_pos (by norm_num : (0:ℝ)<3) rp)])).trans
        (mono_f low (by change edge≤x+1/2;linarith) (by change x<x+1/2;linarith)))
  intro n hn
  apply round_from_bracket hn
  · exact (if h : n<121 then hs n (by omega) h else tail_bound hyp n (by omega)).1
  · exact (if h : n<121 then hs n (by omega) h else tail_bound hyp n (by omega)).2
end OMA.R_oeis_a306631_R1
