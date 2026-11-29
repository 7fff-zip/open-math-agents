import OMAStatements.S_oeis_a172164
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace SpiralProof

open OMA.S_oeis_a172164

/-- The first two alternating Taylor bounds for the angle of a spiral triangle. -/
theorem atan_bounds {z : ℝ} (hz : 0 ≤ z) :
    z-z^3/3 ≤ Real.arctan z ∧ Real.arctan z ≤ z-z^3/3+z^5/5 := by
  have h₁ : Monotone (fun x : ℝ => Real.arctan x - (x-x^3/3)) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => 1/(1+x^2)-(1-3*x^2/3))
    · intro x
      convert (Real.hasDerivAt_arctan x).sub
        ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)) using 1 <;>
        first | rfl | (funext y; rfl) | (norm_num <;> ring)
    · intro x
      change 0 ≤ 1 / (1+x^2) - (1-3*x^2/3)
      have hp : 0 < 1+x^2 := by positivity
      rw [sub_nonneg, le_div_iff₀ hp]
      nlinarith [sq_nonneg (x^2)]
  have h₂ : Monotone (fun x : ℝ => (x-x^3/3+x^5/5)-Real.arctan x) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => (1-3*x^2/3+5*x^4/5)-1/(1+x^2))
    · intro x
      convert (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).sub (Real.hasDerivAt_arctan x) using 1 <;>
        first | rfl | (funext y; rfl) | (norm_num <;> ring)
    · intro x
      change 0 ≤ (1-3*x^2/3+5*x^4/5)-1/(1+x^2)
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x^3)]
  have a := h₁ hz
  have b := h₂ hz
  simp only [Real.arctan_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    zero_div, sub_zero, add_zero] at a b
  constructor <;> linarith

private theorem sqrt_linear {u : ℝ} (hu : 0 ≤ u) :
    1 + u/2 - u^2/8 ≤ Real.sqrt (1+u) ∧ Real.sqrt (1+u) ≤ 1+u/2 := by
  set s := Real.sqrt (1+u)
  have hsq : s^2=1+u := Real.sq_sqrt (by positivity)
  have hs : 1 ≤ s := by
    dsimp [s]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hup : s ≤ 1+u/2 := by nlinarith [sq_nonneg (s-1)]
  constructor
  · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ s-1) (by linarith : s-1 ≤ u/2)]
  · exact hup

private theorem norm_sqrt_bounds {w : ℝ} (hw : 0 ≤ w) :
    let H := Real.sqrt (1+7*w/6)+Real.sqrt (1+w/6)
    1-w/3 ≤ 2/H ∧ 2/H ≤ 1-w/3+w^2 := by
  intro H
  have a := sqrt_linear (u:=7*w/6) (by positivity)
  have b := sqrt_linear (u:=w/6) (by positivity)
  have lower : 2+2*w/3-25*w^2/144 ≤ H := by dsimp [H]; linarith only [a.1,b.1]
  have upper : H ≤ 2+2*w/3 := by dsimp [H]; linarith only [a.2,b.2]
  have two : 2 ≤ H := by
    have h₁ := Real.one_le_sqrt.mpr (by linarith : 1 ≤ 1+7*w/6)
    have h₂ := Real.one_le_sqrt.mpr (by linarith : 1 ≤ 1+w/6)
    dsimp [H]; linarith
  have pos : 0 < H := by linarith
  constructor
  · rw [le_div_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_left two hw]
  · rw [div_le_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_left upper hw, mul_le_mul_of_nonneg_left two (sq_nonneg w)]

/-- The shift makes the cubic term of the square-root increment agree with
the cubic term of the triangle angle. -/
noncomputable def residual (n : ℕ) : ℝ := swept n - 2*Real.sqrt ((n:ℝ)+7/6)

/-- Each residual increment has absolute value at most the fifth power of the
reciprocal radial leg. These bounds telescope against `1 / (n √n)`. -/
theorem residual_step (n : ℕ) :
    |residual (n+1)-residual n| ≤ (1/Real.sqrt ((n:ℝ)+1))^5 := by
  let t := (n:ℝ)+1
  let r := Real.sqrt t
  let z := 1/r
  let p := Real.sqrt (1+7*z^2/6)
  let q := Real.sqrt (1+z^2/6)
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r^2=t := Real.sq_sqrt ht.le
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hrz : r*z=1 := by dsimp [z]; field_simp
  have ppos : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have qpos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have p2 : p^2=1+7*z^2/6 := Real.sq_sqrt (by positivity)
  have q2 : q^2=1+z^2/6 := Real.sq_sqrt (by positivity)
  have rp : Real.sqrt (t+7/6)=r*p := by
    have a : (r*p)^2=t+7/6 := by rw [mul_pow,p2]; nlinarith [congrArg (fun x : ℝ => x^2) hrz]
    rw [← a,Real.sqrt_sq (by positivity)]
  have rq : Real.sqrt ((n:ℝ)+7/6)=r*q := by
    have a : (r*q)^2=(n:ℝ)+7/6 := by
      rw [mul_pow,q2]; dsimp [t] at hr2; nlinarith [congrArg (fun x : ℝ => x^2) hrz]
    rw [← a,Real.sqrt_sq (by positivity)]
  have diff : 2*(r*p-r*q)=z*(2/(p+q)) := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*z) hrz, congrArg (fun x : ℝ => r*x) p2,
      congrArg (fun x : ℝ => r*x) q2]
  have rad := norm_sqrt_bounds (w:=z^2) (sq_nonneg z)
  change 1-z^2/3 ≤ 2/(p+q) ∧ 2/(p+q) ≤ 1-z^2/3+(z^2)^2 at rad
  have ar := atan_bounds hz
  have inc : residual (n+1)-residual n = Real.arctan z-z*(2/(p+q)) := by
    unfold residual swept
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    change _ + Real.arctan z - 2*Real.sqrt (t+7/6) - (_ - 2*Real.sqrt ((n:ℝ)+7/6)) = _
    rw [rp,rq]
    linarith
  rw [inc]
  change |Real.arctan z - z*(2/(p+q))| ≤ z^5
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left rad.1 hz,
    mul_le_mul_of_nonneg_left rad.2 hz, pow_nonneg hz 5, ar.1, ar.2]

end SpiralProof

namespace SpiralProof
open OMA.S_oeis_a172164

noncomputable def errorBound (k : ℕ) : ℝ := 1 / ((k:ℝ)*Real.sqrt k)

private theorem step_le_budget {k : ℕ} (hk : 0 < k) :
    (1/Real.sqrt ((k:ℝ)+1))^5 ≤ errorBound k - errorBound (k+1) := by
  let a := (k:ℝ)
  let r := Real.sqrt (a+1)
  have ha : 0<a := by dsimp [a]; exact_mod_cast hk
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have r2 : r^2=a+1 := Real.sq_sqrt (by linarith)
  have hh : Real.sqrt a ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hsub : 1/(a*r) ≤ 1/(a*Real.sqrt a) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hh ha.le
  have hmain : (1/r)^5 ≤ 1/(a*r)-1/((a+1)*r) := by
    have aux : (1/r)^5 = 1 / ((a+1)^2*r) := by rw [← r2]; field_simp
    rw [aux]
    have pos : 0 < a+1 := by linarith
    apply (le_of_eq_of_le (b:=1/((a+1)*(a+1)*r)) (by ring_nf))
    calc
      _ ≤ 1/(a*(a+1)*r) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
        linarith
      _ = _ := by field_simp; ring
  unfold errorBound
  push_cast
  exact hmain.trans (sub_le_sub_right hsub _)

theorem residual_budget {k M : ℕ} (hk : 0 < k) (hkm : k ≤ M) :
    |residual M - residual k| ≤ errorBound k := by
  have h : |residual M-residual k| ≤ errorBound k-errorBound M := by
    induction M, hkm using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      have triangle := abs_sub_le (residual (n+1)) (residual n) (residual k)
      have step := (residual_step n).trans (step_le_budget (hk.trans_le hkn))
      linarith
  have : 0 ≤ errorBound M := by unfold errorBound; positivity
  linarith

theorem swept_mono : Monotone swept := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [swept, Finset.sum_range_succ, le_add_iff_nonneg_right]
  exact Real.arctan_nonneg.mpr (by positivity)

theorem exists_cross (j : ℕ) : ∃ k : ℕ, 2*Real.pi*j < swept k := by
  obtain ⟨u, hu⟩ := exists_nat_gt (2*Real.pi*j+4)
  let k := (u+1)^2
  have hu0 : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have hk : 1 ≤ k := by change 0 < (u+1)^2; positivity
  have budget := residual_budget (k:=1) (M:=k) (by decide) hk
  have lb := (abs_le.mp budget).1
  have hbase : -4 ≤ residual 1 := by
    have sp := swept_mono (Nat.zero_le 1)
    have h2 : Real.sqrt (1+7/6 : ℝ) ≤ 2 := by
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    simp [swept] at sp
    unfold residual; norm_num only [Nat.cast_one]
    have sn : 0 ≤ swept 1 := by simpa [swept] using sp
    linarith
  have hb : errorBound 1 = 1 := by norm_num [errorBound]
  have hroot : (u:ℝ)+1 ≤ Real.sqrt ((k:ℝ)+7/6) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    dsimp [k]; push_cast; nlinarith
  refine ⟨k, ?_⟩
  change -(errorBound 1) ≤ (swept k - 2*Real.sqrt ((k:ℝ)+7/6)) - residual 1 at lb
  linarith

theorem crossing_spec {j : ℕ} (hj : 0 < j) : 2*Real.pi*j < swept (crossing j) := by
  rw [crossing, if_neg hj.ne']
  exact Nat.sInf_mem (exists_cross j)

theorem crossing_min {j k : ℕ} (hj : 0 < j) (hk : 2*Real.pi*j < swept k) :
    crossing j ≤ k := by
  rw [crossing, if_neg hj.ne']
  exact Nat.sInf_le hk

theorem crossing_mono : Monotone crossing := by
  intro i j hij
  by_cases i0 : i = 0
  · simp [i0,crossing]
  · have jp : 0 < j := by omega
    apply crossing_min (Nat.pos_of_ne_zero i0)
    apply lt_of_le_of_lt _ (crossing_spec jp)
    gcongr

end SpiralProof

namespace SpiralProof
open OMA.S_oeis_a172164

private theorem budget_sizes {n : ℕ} (h : 100 ≤ n) :
    0 ≤ errorBound n ∧ errorBound n ≤ 1/10 ∧
    1 ≤ Real.sqrt ((n:ℝ)+7/6) ∧
    Real.sqrt ((n:ℝ)+7/6)*errorBound n ≤ 1/40 := by
  have hnr : (100:ℝ) ≤ n := by exact_mod_cast h
  have hn : 0 < (n:ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hr : 1 ≤ Real.sqrt ((n:ℝ)+7/6) := Real.one_le_sqrt.mpr (by linarith)
  have hspos : 0 < Real.sqrt (n:ℝ) := by linarith
  have hroot : Real.sqrt ((n:ℝ)+7/6) ≤ 2*Real.sqrt (n:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hn.le]⟩
  have hsprod := mul_le_mul_of_nonneg_left hs hn.le
  unfold errorBound
  refine ⟨by positivity, ?_, hr, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hnr hspos.le]

private theorem crossing_quadratic {j M : ℕ} (hlarge : 101 ≤ crossing j)
    (hj : 0 < j) (hM : crossing j ≤ M) :
    let X := Real.pi*(j:ℝ) - residual M/2
    X^2 - 7/6 - 1/25 ≤ crossing j ∧ (crossing j : ℝ) ≤ X^2 - 7/6 + 1 + 1/25 := by
  intro X
  obtain ⟨k,hk⟩ : ∃ k, crossing j = k+1 := ⟨crossing j-1, by omega⟩
  have h100 : 100 ≤ k := by omega
  have sk := crossing_spec hj
  rw [hk] at sk
  have prev : swept k ≤ 2*Real.pi*j := by
    by_contra! bad
    have c := crossing_min hj bad
    omega
  have a := abs_le.mp (residual_budget (k:=k) (M:=M) (by omega) (by omega))
  have b := abs_le.mp (residual_budget (k:=k+1) (M:=M) (by omega) (by omega))
  have asz := budget_sizes h100
  have bsz := budget_sizes (n:=k+1) (by omega)
  let r := Real.sqrt ((k:ℝ)+7/6)
  let s := Real.sqrt (((k+1:ℕ):ℝ)+7/6)
  have rsq : r^2 = (k:ℝ)+7/6 := Real.sq_sqrt (by positivity)
  have ssq : s^2 = ((k+1:ℕ):ℝ)+7/6 := Real.sq_sqrt (by positivity)
  change -errorBound k ≤ residual M - (swept k - 2*r) ∧
    residual M - (swept k - 2*r) ≤ errorBound k at a
  change -errorBound (k+1) ≤ residual M - (swept (k+1) - 2*s) ∧
    residual M - (swept (k+1) - 2*s) ≤ errorBound (k+1) at b
  have lo : r-errorBound k/2 ≤ X := by
    dsimp only [X]; linarith [a.2]
  have hi : X ≤ s+errorBound (k+1)/2 := by
    dsimp only [X]; linarith [b.1]
  have pr : 0 ≤ r-errorBound k/2 := by change _ ≤ _; dsimp [r]; linarith [asz.2.1,asz.2.2.1]
  have px : 0 ≤ X := pr.trans lo
  have ls := mul_self_le_mul_self pr lo
  have us := mul_self_le_mul_self px hi
  have rr : r*errorBound k ≤ 1/40 := asz.2.2.2
  have e := sq_nonneg (errorBound k)
  have e' := mul_self_le_mul_self bsz.1 bsz.2.1
  have sr : s*errorBound (k+1) ≤ 1/40 := bsz.2.2.2
  rw [hk]
  push_cast at ssq ⊢
  constructor <;> nlinarith

theorem large_case {j : ℕ} (hj : 0 < j) (hj' : 101 ≤ crossing j) :
    (crossing (j + 2) : ℤ) - 2 * crossing (j + 1) + crossing j ∈
      ({18, 19, 20, 21} : Finset ℤ) := by
  let M := crossing (j+2)
  have h₀ := crossing_quadratic (M:=M) hj' hj (crossing_mono (by omega : j ≤ j+2))
  have h₁ := crossing_quadratic (M:=M) (hj'.trans (crossing_mono (by omega : j ≤ j+1)))
    (by omega : 0<j+1) (crossing_mono (by omega : j+1≤j+2))
  have h₂ := crossing_quadratic (M:=M) (hj'.trans (crossing_mono (by omega : j ≤ j+2)))
    (by omega : 0<j+2) (le_refl M)
  dsimp only at h₀ h₁ h₂
  push_cast at h₀ h₁ h₂
  set t := residual M/2
  have pid : 19.7 < 2*Real.pi^2 := by nlinarith [Real.pi_gt_d4, sq_nonneg (Real.pi-3.1415)]
  have piu : 2*Real.pi^2 < 19.8 := by
    have a := mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d4
    nlinarith
  have polynomial : (Real.pi*((j:ℝ)+2)-t)^2 - 2*(Real.pi*((j:ℝ)+1)-t)^2
      +(Real.pi*(j:ℝ)-t)^2 = 2*Real.pi^2 := by ring
  have exactlow : (17:ℝ) < (crossing (j+2):ℝ)-2*(crossing (j+1):ℝ)+(crossing j:ℝ) := by
    linarith only [h₀.1,h₁.2,h₂.1,polynomial,pid]
  have exacthigh : (crossing (j+2):ℝ)-2*(crossing (j+1):ℝ)+(crossing j:ℝ) < 22 := by
    linarith only [h₀.2,h₁.1,h₂.2,polynomial,piu]
  have low : (17:ℤ) < (crossing (j+2):ℤ)-2*crossing (j+1)+crossing j := by exact_mod_cast exactlow
  have high : (crossing (j+2):ℤ)-2*crossing (j+1)+crossing j < 22 := by exact_mod_cast exacthigh
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end SpiralProof

namespace SpiralFinite

private def upperPoly {K : Type*} [Field K] (x : K) : K :=
  x - x^3/3 + x^5/5 - x^7/7 + x^9/9 - x^11/11 + x^13/13

private def lowerPoly {K : Type*} [Field K] (x : K) : K :=
  upperPoly x - x^15/15

private theorem upperDeriv (x : ℝ) :
    HasDerivAt upperPoly (1 - x^2 + x^4 - x^6 + x^8 - x^10 + x^12) x := by
  unfold upperPoly
  convert (((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)).add ((hasDerivAt_pow 9 x).div_const 9)).sub ((hasDerivAt_pow 11 x).div_const 11)).add ((hasDerivAt_pow 13 x).div_const 13)) using 1 <;> first | rfl | (funext y; rfl) | (norm_num <;> ring)

private theorem upperArctan (x : ℝ) (hx : 0 ≤ x) : Real.arctan x ≤ upperPoly x := by
  let F : ℝ → ℝ := fun t => upperPoly t - Real.arctan t
  have der (t : ℝ) : HasDerivAt F (t^14 / (1+t^2)) t := by
    convert (upperDeriv t).sub (Real.hasDerivAt_arctan t) using 1 <;> first | rfl | (funext y; rfl) | (field_simp [show 1+t^2 ≠ 0 by positivity] <;> ring)
  have mono : Monotone F := monotone_of_deriv_nonneg (fun t => (der t).differentiableAt)
    (fun t => by rw [(der t).deriv]; positivity)
  simpa [F, upperPoly, sub_nonneg] using mono hx

private theorem lowerArctan (x : ℝ) (hx : 0 ≤ x) : lowerPoly x ≤ Real.arctan x := by
  let F : ℝ → ℝ := fun t => Real.arctan t - lowerPoly t
  have der (t : ℝ) : HasDerivAt F (t^16 / (1+t^2)) t := by
    convert (Real.hasDerivAt_arctan t).sub ((upperDeriv t).sub ((hasDerivAt_pow 15 t).div_const 15)) using 1 <;> first | rfl | (funext y; rfl) | (field_simp [show 1+t^2 ≠ 0 by positivity] <;> ring)
  have mono : Monotone F := monotone_of_deriv_nonneg (fun t => (der t).differentiableAt)
    (fun t => by rw [(der t).deriv]; positivity)
  simpa [F, lowerPoly, upperPoly, sub_nonneg] using mono hx

private def xLower (i : ℕ) : ℚ := (Nat.sqrt (10^12 / (i+1)) : ℚ) / 10^6
private def xUpper (i : ℕ) : ℚ := xLower i + 1/10^6

private def angleLower (i : ℕ) : ℚ := if i=0 then (3141592/1000000)/4 else lowerPoly (xLower i)
private def angleUpper (i : ℕ) : ℚ := if i=0 then (3141593/1000000)/4 else upperPoly (xUpper i)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem gridCertification : ∀ i : Fin 186,
    0 ≤ xLower i ∧ xLower i ≤ xUpper i ∧
    (xLower i)^2 * ((i.val:ℚ)+1) ≤ 1 ∧ 1 ≤ (xUpper i)^2 * ((i.val:ℚ)+1) := by
  decide +kernel

private theorem angleBounds (i : ℕ) (hi : i < 186) :
    (angleLower i : ℝ) ≤ Real.arctan (1 / Real.sqrt ((i:ℝ)+1)) ∧
    Real.arctan (1 / Real.sqrt ((i:ℝ)+1)) ≤ (angleUpper i : ℝ) := by
  by_cases h0 : i=0
  · subst i
    norm_num [angleLower, angleUpper, Real.arctan_one]
    constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  let l : ℝ := xLower i
  let u : ℝ := xUpper i
  let y : ℝ := (i:ℝ)+1
  have cert : 0 ≤ l ∧ l ≤ u ∧ l^2*y ≤ 1 ∧ 1 ≤ u^2*y := by
    dsimp [l,u,y]
    exact_mod_cast gridCertification ⟨i,hi⟩
  have hy : 0 < y := by dsimp [y]; positivity
  have hs := Real.sqrt_pos.mpr hy
  have sl : (l * Real.sqrt y)^2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hy.le]; exact cert.2.2.1
  have su : 1 ≤ (u * Real.sqrt y)^2 := by rw [mul_pow, Real.sq_sqrt hy.le]; exact cert.2.2.2
  have ll : l ≤ 1/Real.sqrt y := by
    apply (le_div_iff₀ hs).2
    by_contra! hh
    have hv := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hh
    nlinarith only [hv, sl]
  have uu : 1/Real.sqrt y ≤ u := by
    apply (div_le_iff₀ hs).2
    by_contra! hh
    have hv := mul_self_lt_mul_self (mul_nonneg (cert.1.trans cert.2.1) hs.le) hh
    nlinarith only [hv,su]
  have lower := (lowerArctan l cert.1).trans (Real.arctan_strictMono.monotone ll)
  have upper := (Real.arctan_strictMono.monotone uu).trans (upperArctan u (cert.1.trans cert.2.1))
  unfold angleLower angleUpper
  simp only [if_neg h0]
  unfold lowerPoly upperPoly at *
  push_cast
  exact ⟨lower, upper⟩


open OMA.S_oeis_a172164

private def sumLower (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, angleLower i
private def sumUpper (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, angleUpper i

private theorem sumBounds (k : ℕ) (hk : k ≤ 186) :
    (sumLower k : ℝ) ≤ swept k ∧ swept k ≤ (sumUpper k : ℝ) := by
  unfold sumLower sumUpper swept
  push_cast
  constructor
  · exact Finset.sum_le_sum fun i hi => (angleBounds i ((Finset.mem_range.mp hi).trans_le hk)).1
  · exact Finset.sum_le_sum fun i hi => (angleBounds i ((Finset.mem_range.mp hi).trans_le hk)).2

private theorem sweptMono : Monotone swept := by
  apply monotone_nat_of_le_succ
  intro k
  rw [swept, swept, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (Real.arctan_nonneg.mpr (by positivity))

private theorem fromBounds (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hkMax : k ≤ 186)
    (before : sumUpper (k-1) < 2*(3141592/1000000)*(j:ℚ))
    (after : 2*(3141593/1000000)*(j:ℚ) < sumLower k) : crossing j = k := by
  have b : (sumUpper (k-1):ℝ) < 2*(3141592/1000000)*(j:ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 before
    push_cast at h
    exact h
  have a : 2*(3141593/1000000)*(j:ℝ) < (sumLower k:ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 after
    push_cast at h
    exact h
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have pb : (3141592/1000000:ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have pa : Real.pi < (3141593/1000000:ℝ) := by linarith [Real.pi_lt_d6]
  have b' : swept (k-1) ≤ 2*Real.pi*j :=
    (sumBounds _ (by omega)).2.trans (b.le.trans (by gcongr <;> linarith))
  have a' : 2*Real.pi*j < swept k :=
    lt_of_le_of_lt (by gcongr <;> linarith) (a.trans_le (sumBounds k hkMax).1)
  rw [crossing, if_neg hj.ne']
  apply le_antisymm (Nat.sInf_le a')
  apply le_csInf ⟨k,a'⟩
  intro x hx
  by_contra! hh
  have hy : swept x ≤ 2*Real.pi*j := (sweptMono (by omega : x ≤ k-1)).trans b'
  exact (not_lt_of_ge hy) hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allCrossings :
    (sumUpper (17-1) < 2*(3141592/1000000)*(1:ℚ) ∧
      2*(3141593/1000000)*(1:ℚ) < sumLower 17) ∧
    (sumUpper (54-1) < 2*(3141592/1000000)*(2:ℚ) ∧
      2*(3141593/1000000)*(2:ℚ) < sumLower 54) ∧
    (sumUpper (110-1) < 2*(3141592/1000000)*(3:ℚ) ∧
      2*(3141593/1000000)*(3:ℚ) < sumLower 110) ∧
    (sumUpper (186-1) < 2*(3141592/1000000)*(4:ℚ) ∧
      2*(3141593/1000000)*(4:ℚ) < sumLower 186) := by
  decide +kernel

theorem crossing_one : crossing 1 = 17 :=
  fromBounds 1 17 (by decide) (by decide) (by decide) allCrossings.1.1 allCrossings.1.2

theorem crossing_two : crossing 2 = 54 :=
  fromBounds 2 54 (by decide) (by decide) (by decide) allCrossings.2.1.1 allCrossings.2.1.2

theorem crossing_three : crossing 3 = 110 :=
  fromBounds 3 110 (by decide) (by decide) (by decide) allCrossings.2.2.1.1 allCrossings.2.2.1.2

theorem crossing_four : crossing 4 = 186 :=
  fromBounds 4 186 (by decide) (by decide) (by decide) allCrossings.2.2.2.1 allCrossings.2.2.2.2

end SpiralFinite
open OMA.S_oeis_a172164

theorem OMA.solution : type_of% @OMA.S_oeis_a172164.main := by
  intro j
  by_cases h : 3 ≤ j
  · apply SpiralProof.large_case (by omega)
    have bound := SpiralProof.crossing_mono h
    rw [SpiralFinite.crossing_three] at bound
    omega
  · have zero : crossing 0 = 0 := by simp [crossing]
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      norm_num [zero, SpiralFinite.crossing_one, SpiralFinite.crossing_two,
        SpiralFinite.crossing_three, SpiralFinite.crossing_four]
