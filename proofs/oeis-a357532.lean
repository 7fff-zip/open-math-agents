import OMAStatements.S_oeis_a357532

namespace Manyama
noncomputable section
open Real OMA.S_oeis_a357532

def X (n : ℕ) : ℝ := n/3
def h (n : ℕ) : ℝ := (X n)^(1/3:ℝ)
def v (n : ℕ) : ℝ := h n+2/9
def rate (n : ℕ) : ℝ := 1-2/(3*v n)
def tangent (n : ℕ) : ℝ := exp ((v n)^2/3) * (1/rate n)^(X n+1) * Gamma (X n+1)

end
end Manyama

namespace Manyama
noncomputable section
open Real Finset

def tag (n j : ℕ) (y : ℝ) : ℝ := if j%3=n%3 then y^j/j.factorial else 0
def block (n : ℕ) (y : ℝ) : ℝ := ∑ j ∈ range (n+1), tag n j y
def zeta : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def rot (n : ℕ) : ℂ := zeta^(2*(n%3))

lemma zeta_data : zeta^3=1 ∧ (zeta^2).re = -1/2 ∧ ‖zeta‖=1 := by
  have sq:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext <;> norm_num [zeta,pow_succ,Complex.mul_re,Complex.mul_im] <;> nlinarith [sq,show Real.sqrt 3*(Real.sqrt 3)^2=Real.sqrt 3*3 by rw [sq]]
  · norm_num [zeta,pow_two,Complex.mul_re];nlinarith
  · rw [Complex.norm_def];apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
    norm_num [zeta,Complex.normSq_apply];nlinarith

lemma residue_id (n j : ℕ) : 1+2*(rot n*zeta^j).re = if j%3=n%3 then 3 else 0 := by
  have zm (k : ℕ) : zeta^k=zeta^(k%3) := by
    conv_lhs => rw [←Nat.mod_add_div k 3]
    rw [pow_add,pow_mul,zeta_data.1,one_pow,mul_one]
  unfold rot;rw [←pow_add,zm]
  by_cases hh : j%3=n%3
  · have h0 : (2*(n%3)+j)%3=0 := by omega
    norm_num [h0,hh]
  · have h0 : (2*(n%3)+j)%3=1 ∨ (2*(n%3)+j)%3=2 := by omega
    rcases h0 with e | e
    · norm_num [hh,e,zeta]
    · norm_num [hh,e,zeta_data.2.1]

lemma sumtag (n : ℕ) (y : ℝ) :
    HasSum (fun j => 3*tag n j y) (exp y+2*(rot n*Complex.exp (zeta*y)).re) := by
  have a : HasSum (fun j : ℕ => y^j/(j.factorial:ℝ)) (exp y) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y
  have b : HasSum (fun j : ℕ => (zeta*(y:ℂ))^j/(j.factorial:ℂ))
      (Complex.exp (zeta*y)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (zeta*y)
  refine (a.add ((Complex.hasSum_re (b.mul_left (rot n))).mul_left 2)).congr_fun ?_
  intro j
  have eq : (rot n*((zeta*y)^j/(j.factorial:ℂ))).re =
      (rot n*zeta^j).re*(y^j/(j.factorial:ℝ)) := by
    rw [mul_pow]
    change (rot n * (zeta^j * ((y:ℂ)^j) / (j.factorial:ℂ))).re = _
    rw [show rot n*(zeta^j*(y:ℂ)^j/(j.factorial:ℂ)) =
      (rot n*zeta^j)*((y^j/(j.factorial:ℝ):ℝ):ℂ) by push_cast;ring]
    exact Complex.re_mul_ofReal _ _
  rw [eq]
  have rr:=residue_id n j
  calc
    3*tag n j y = (if j%3=n%3 then 3 else 0)*(y^j/(j.factorial:ℝ)) := by
      by_cases h:j%3=n%3 <;> simp [tag,h]
    _ = _ := by rw [←rr];ring

end
end Manyama

namespace Manyama
noncomputable section
open Real Finset

lemma block_error (n : ℕ) {y : ℝ} (hy : 0≤y) :
    |3*block n y-exp y| ≤ 2+(3/(2:ℝ)^n)*exp (2*y) := by
  let f:=fun j:ℕ=>3*tag n j y
  let g:=fun j:ℕ=>(2*y)^j/(j.factorial:ℝ)
  let C:=3/(2:ℝ)^n
  have hz:=sumtag n y
  have hg : HasSum g (exp (2*y)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (2*y)
  have fn : ∀ j, 0 ≤ f j := by intro j;unfold f tag;split <;> positivity
  have gn : ∀ j, 0 ≤ g j := by intro j;dsimp [g];positivity
  have hat (j : ℕ) : f (j+(n+1)) ≤ C*g (j+(n+1)) := by
    have hh : n ≤ j+(n+1) := by omega
    let k:=j+(n+1)
    have p2 : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hh
    have dn : (0:ℝ)<k.factorial := by positivity
    change 3*tag n k y ≤ (3/2^n)*((2*y)^k/k.factorial)
    rw [mul_pow];unfold tag
    split
    · have jp:=mul_le_mul_of_nonneg_right p2 (show 0≤y^k by positivity)
      have ppos : (0:ℝ)<2^n := by positivity
      field_simp
      nlinarith
    · rw [mul_zero];positivity
  have ht := ((summable_nat_add_iff (n+1)).2 hz.summable).tsum_le_tsum hat
    (((summable_nat_add_iff (n+1)).2 hg.summable).mul_left C)
  have tailg := hg.summable.sum_add_tsum_nat_add (n+1)
  rw [hg.tsum_eq] at tailg
  have gt : (∑' j, g (j+(n+1))) ≤ exp (2*y) := by
    linarith [Finset.sum_nonneg (s:=range (n+1)) (fun j _ => gn j)]
  have tupper : (∑' j, f (j+(n+1))) ≤ C*exp (2*y) := calc
    _ ≤ ∑' j, C*g (j+(n+1)) := ht
    _ = C*(∑' j, g (j+(n+1))) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left gt (by dsimp [C];positivity)
  have tlower : 0 ≤ ∑' j, f (j+(n+1)) := tsum_nonneg (fun j => fn _)
  have full:=hz.summable.sum_add_tsum_nat_add (n+1)
  rw [hz.tsum_eq,←Finset.mul_sum] at full
  change 3*block n y+(∑' j, f (j+(n+1)))= _ at full
  have zn : ‖rot n‖=1 := by rw [rot,norm_pow,zeta_data.2.2,one_pow]
  have cr : ‖Complex.exp (zeta*y)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.re_mul_ofReal]
    apply Real.exp_le_one_iff.mpr
    change (-1/2)*y≤0
    nlinarith
  have ee:=Complex.abs_re_le_norm (rot n*Complex.exp (zeta*y))
  rw [norm_mul,zn,one_mul] at ee
  have e:=abs_le.mp (ee.trans cr)
  dsimp [C] at tupper
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end
end Manyama

namespace Manyama
noncomputable section
open Real Finset Set MeasureTheory OMA.S_oeis_a357532

def weight (x l t : ℝ) : ℝ := t^x*exp (-(l*t))
def moment (x l : ℝ) : ℝ := (1/l)^(x+1)*Gamma (x+1)

lemma integral_weight {x l : ℝ} (hx : 0≤x) (hl : 0<l) :
    ∫ t in Ioi (0:ℝ), weight x l t = moment x l := by
  simpa [weight,moment] using integral_rpow_mul_exp_neg_mul_Ioi (a:=x+1) (by linarith) hl

lemma weight_int {x l : ℝ} (hx : 0≤x) (hl : 0<l) :
    IntegrableOn (weight x l) (Ioi 0) := by
  by_contra hh
  have eq:=integral_undef hh
  rw [integral_weight hx hl] at eq
  exact (show 0 < moment x l by unfold moment;positivity).ne' eq

lemma integer_moment (j : ℕ) : moment j 1=j.factorial := by
  simp [moment,Real.Gamma_nat_eq_factorial]

lemma block_reindex (n : ℕ) (y : ℝ) : block n y =
    ∑ k ∈ range (n/3+1), y^(n-3*k)/(n-3*k).factorial := by
  unfold block tag
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_nbij' (fun k=>n-3*k) (fun j=>(n-j)/3) <;> try simp only [Finset.mem_range,mem_filter]
  all_goals intros;first | trivial | omega

lemma kernel_eq (n : ℕ) {t : ℝ} (tp : 0<t) :
    weight (X n) 1 t*block n (t^(2/3:ℝ)) =
    ∑ k ∈ range (n/3+1), weight (n-2*k:ℕ) 1 t / ((n-3*k).factorial:ℝ) := by
  rw [block_reindex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have k3 : 3*k≤n := by have := Finset.mem_range.mp hk;omega
  have k2 : 2*k≤n := by omega
  have poweq : t^(X n)*(t^(2/3:ℝ))^(n-3*k) = t^((n-2*k:ℕ):ℝ) := by
    rw [← Real.rpow_mul_natCast tp.le,←Real.rpow_add tp]
    congr 1
    unfold X
    rw [Nat.cast_sub k3,Nat.cast_sub k2]
    push_cast;ring
  unfold weight;linear_combination (norm := ring_nf) (exp (-(1*t))/((n-3*k).factorial:ℝ))*poweq

def kernel (n : ℕ) (t : ℝ) := weight (X n) 1 t*block n (t^(2/3:ℝ))

lemma finite_integrable (n : ℕ) : IntegrableOn (kernel n) (Ioi 0) := by
  have hh : IntegrableOn (fun t : ℝ => ∑ k ∈ range (n/3+1),
      weight (n-2*k:ℕ) 1 t / ((n-3*k).factorial:ℝ)) (Ioi 0) :=
    integrable_finsetSum _ (fun k _=> (weight_int (by positivity) (by norm_num)).div_const _)
  apply hh.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (kernel_eq n ht).symm

lemma integral_kernel (n : ℕ) : (∫ t in Ioi (0:ℝ), kernel n t)= a n := by
  unfold kernel
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht=>kernel_eq n ht)]
  rw [integral_finsetSum _ (fun k _=> (weight_int (by positivity) (by norm_num)).div_const _)]
  unfold a
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_div,integral_weight (by positivity) (by norm_num),integer_moment]

end
end Manyama

namespace Manyama
noncomputable section
open Set MeasureTheory Real

def W2 (x l b t : ℝ) := weight x l t*(t-b)^2
def variance (x l b : ℝ) := (x+1)/l^2+((x+1)/l-b)^2

lemma wt_succ (x l : ℝ) {t : ℝ} (ht : 0<t) :
    weight (x+1) l t = weight x l t*t := by
  simp [weight,Real.rpow_add ht,mul_right_comm]

lemma w2_expand (x l b : ℝ) {t : ℝ} (ht : 0<t) :
    W2 x l b t = weight ((x+1)+1) l t-(2*b)*weight (x+1) l t+b^2*weight x l t := by
  unfold W2
  rw [wt_succ _ _ ht,wt_succ _ _ ht]
  ring

lemma w2_int {x l : ℝ} (hx : 0≤x) (hl : 0<l) (b : ℝ) :
    IntegrableOn (W2 x l b) (Ioi 0) := by
  have ii := ((weight_int (x:=(x+1)+1) (by linarith) hl).sub
    ((weight_int (x:=x+1) (by linarith) hl).const_mul (2*b))).add
      ((weight_int hx hl).const_mul (b^2))
  apply ii.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (w2_expand x l b ht).symm

lemma moment_succ {x l : ℝ} (hx : 0≤x) (hl : 0<l) :
    moment (x+1) l=moment x l*((x+1)/l) := by
  unfold moment
  rw [Real.rpow_add (by positivity : 0<(1:ℝ)/l),Real.rpow_one,
    Real.Gamma_add_one (by linarith : x+1≠0)]
  ring

lemma integral_w2 {x l : ℝ} (hx : 0≤x) (hl : 0<l) (b : ℝ) :
    ∫ t in Ioi (0:ℝ), W2 x l b t = moment x l*variance x l b := by
  have i₀:=weight_int hx hl
  have i₁:=weight_int (x:=x+1) (by linarith) hl
  have i₂:=weight_int (x:=(x+1)+1) (by linarith) hl
  have isub : IntegrableOn (fun t => weight ((x+1)+1) l t-(2*b)*weight (x+1) l t) (Ioi 0) := i₂.sub (i₁.const_mul (2*b))
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => w2_expand x l b ht),
    integral_add isub (i₀.const_mul (b^2)),
    integral_sub i₂ (i₁.const_mul (2*b)),integral_const_mul,integral_const_mul,
    integral_weight hx hl,integral_weight (by linarith : 0≤x+1) hl,
    integral_weight (by linarith : 0≤(x+1)+1) hl,
    moment_succ (by linarith : 0≤x+1) hl,moment_succ hx hl]
  unfold variance;field_simp;ring

end
end Manyama

namespace Manyama
noncomputable section
open Real

def line (v t : ℝ) := v^2/3+2*t/(3*v)

lemma power_tangent {v t : ℝ} (vp : 0<v) (tp : 0≤t) :
    0 ≤ line v t-t^(2/3:ℝ) ∧ line v t-t^(2/3:ℝ) ≤ (t-v^3)^2/(3*v^4) := by
  let u:=t^(1/3:ℝ)
  have up : 0≤u := Real.rpow_nonneg tp _
  have cu : u^3=t := by
    dsimp [u];rw [←Real.rpow_mul_natCast tp];norm_num
  have su : t^(2/3:ℝ)=u^2 := by
    dsimp [u];rw [←Real.rpow_mul_natCast tp];norm_num
  rw [su,←cu]
  have diff : line v (u^3)-u^2=(u-v)^2*(2*u+v)/(3*v) := by
    unfold line;field_simp;ring
  rw [diff]
  refine ⟨by positivity,?_⟩
  have eq : u^3-v^3=(u-v)*(u^2+u*v+v^2) := by ring
  have good : 0≤(u^2+u*v+v^2)^2-(2*u+v)*v^3 := by
    ring_nf;positivity
  rw [eq,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (u-v)) vp.le) good]

lemma two_power_bound {t : ℝ} (tp : 0≤t) : 2*t^(2/3:ℝ) ≤ t/2+5 := by
  have hh:=(power_tangent (v:=8/3) (by norm_num) tp).1
  unfold line at hh;linarith

lemma exp_approx {v t : ℝ} (vp : 0<v) (tp : 0≤t) :
    |exp (t^(2/3:ℝ))-exp (line v t)| ≤ exp (line v t)*((t-v^3)^2/(3*v^4)) := by
  obtain ⟨lo,hi⟩:=power_tangent vp tp
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have hs:=Real.add_one_le_exp (t^(2/3:ℝ)-line v t)
  have scaled:=mul_le_mul_of_nonneg_left hs (exp_pos (line v t)).le
  rw [← exp_add,add_sub_cancel] at scaled
  nlinarith [mul_le_mul_of_nonneg_left hi (exp_pos (line v t)).le]

end
end Manyama

namespace Manyama
noncomputable section
open Real Set MeasureTheory OMA.S_oeis_a357532

def E (n : ℕ) := exp ((v n)^2/3)
def cutoff (n : ℕ) : ℝ := (3/(2:ℝ)^n)*exp 5

lemma x_nonneg (n : ℕ) : 0≤X n := by unfold X;positivity
lemma vpos (n : ℕ) : 0<v n := by unfold v h;positivity [x_nonneg n]
lemma Epos (n : ℕ) : 0<E n := exp_pos _

lemma tangent_weight (n : ℕ) (t : ℝ) :
    weight (X n) 1 t*exp (line (v n) t)=E n*weight (X n) (rate n) t := by
  unfold weight E line rate
  rw [mul_assoc,←exp_add,mul_left_comm _ (t^X n),←exp_add]
  congr 2
  ring

lemma envelope (n : ℕ) {t : ℝ} (ht : 0<t) :
    |3*kernel n t - E n*weight (X n) (rate n) t| ≤
    2*weight (X n) 1 t+cutoff n*weight (X n) (1/2) t+
      (E n/(3*(v n)^4))*W2 (X n) (rate n) ((v n)^3) t := by
  let w:=weight (X n) 1 t
  let y:=t^(2/3:ℝ)
  have wp : 0≤w := by unfold w weight;positivity
  have yp : 0≤y := Real.rpow_nonneg ht.le _
  have b:=block_error n yp
  have d:=exp_approx (vpos n) ht.le
  have tot:=abs_sub_le (3*block n y) (exp y) (exp (line (v n) t))
  have e : |3*block n y-exp (line (v n) t)| ≤
      (2+(3/(2:ℝ)^n)*exp (2*y))+exp (line (v n) t)*((t-(v n)^3)^2/(3*(v n)^4)) := by
    exact tot.trans (add_le_add b d)
  have upper := mul_le_mul_of_nonneg_left e wp
  have cut : w*exp (2*y) ≤ exp 5*weight (X n) (1/2) t := by
    have ec:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (two_power_bound ht.le)) wp
    calc
      _ ≤ w*exp (t/2+5) := ec
      _ = _ := by
        unfold w weight;rw [mul_assoc,←exp_add,mul_left_comm _ (t^X n),←exp_add];congr 2;ring
  have wtan : w*exp (line (v n) t)=E n*weight (X n) (rate n) t := tangent_weight n t
  have escale := mul_le_mul_of_nonneg_left cut (by positivity : (0:ℝ)≤3/2^n)
  unfold kernel
  rw [← tangent_weight,show 3*(weight (X n) 1 t*block n y)-weight (X n) 1 t*exp (line (v n) t) =
    w*(3*block n y-exp (line (v n) t)) by dsimp [w];ring,abs_mul,abs_of_nonneg wp]
  apply upper.trans
  unfold cutoff W2
  linear_combination (norm := ring_nf) escale + ((t-v n^3)^2/(3*v n^4))*wtan
  dsimp [w];linarith

lemma integral_bound (n : ℕ) (rp : 0 < rate n) :
    |3*a n-tangent n| ≤ 2*moment (X n) 1+cutoff n*moment (X n) (1/2)+
      (E n/(3*(v n)^4))*(moment (X n) (rate n)*variance (X n) (rate n) ((v n)^3)) := by
  let x:=X n;let l:=rate n;let b:=v n^3
  let C:=E n/(3*v n^4)
  have iF:=finite_integrable n
  have iR:=weight_int (x_nonneg n) rp
  have i₁:=weight_int (x_nonneg n) (by norm_num : (0:ℝ)<1)
  have i₂:=weight_int (x_nonneg n) (by norm_num : (0:ℝ)<1/2)
  have iV:=w2_int (x_nonneg n) rp b
  have il : IntegrableOn (fun t=>3*kernel n t-E n*weight x l t) (Ioi 0) :=
    (iF.const_mul 3).sub (iR.const_mul (E n))
  have ir₀ : IntegrableOn (fun t=>2*weight x 1 t+cutoff n*weight x (1/2) t) (Ioi 0) :=
    (i₁.const_mul 2).add (i₂.const_mul (cutoff n))
  have ir : IntegrableOn (fun t=>2*weight x 1 t+cutoff n*weight x (1/2) t+C*W2 x l b t) (Ioi 0) :=
    ir₀.add (iV.const_mul C)
  have eqL : (∫ t in Ioi (0:ℝ), 3*kernel n t-E n*weight x l t)=3*a n-tangent n := by
    rw [integral_sub (iF.const_mul 3) (iR.const_mul (E n)), integral_const_mul,integral_const_mul,integral_kernel,integral_weight (x_nonneg n) rp]
    unfold tangent E moment;ring
  have eqR : (∫ t in Ioi (0:ℝ), 2*weight x 1 t+cutoff n*weight x (1/2) t+C*W2 x l b t)=
      2*moment x 1+cutoff n*moment x (1/2)+C*(moment x l*variance x l b) := by
    rw [integral_add ir₀ (iV.const_mul C),integral_add (i₁.const_mul 2) (i₂.const_mul (cutoff n)),
      integral_const_mul,integral_const_mul,integral_const_mul,
      integral_weight (x_nonneg n) (by norm_num : (0:ℝ)<1),
      integral_weight (x_nonneg n) (by norm_num : (0:ℝ)<1/2),integral_w2 (x_nonneg n) rp]
  rw [←eqL,←eqR]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae il.abs ir ?_)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact envelope n ht
end
end Manyama

namespace Manyama
noncomputable section
open Real Filter OMA.S_oeis_a357532

lemma cube_h (n : ℕ) : (h n)^3=X n := by
  unfold h
  rw [←Real.rpow_mul_natCast (x_nonneg n)];norm_num

lemma htends : Tendsto h atTop atTop := by
  have xt : Tendsto X atTop atTop := by
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<3)
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp xt

lemma rate_bounds {n : ℕ} (hn : 1≤h n) : 0<rate n ∧ rate n ≤ 1 := by
  unfold rate
  have vp:=vpos n
  have vv : 1≤v n := by unfold v;linarith
  constructor
  · have : 2/(3*v n)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  · linarith [div_nonneg (by norm_num : (0:ℝ)≤2) (show 0≤3*v n by positivity)]

lemma variance_small {n : ℕ} (hn : 1≤h n) :
    variance (X n) (rate n) ((v n)^3)/(3*(v n)^4) ≤ 18/h n := by
  rw [←cube_h n]
  let z:=h n-1
  have hz : 0≤z := by dsimp [z];linarith
  have hh : h n=z+1 := by dsimp [z];ring
  unfold variance rate v;rw [hh]
  have fr : 1-2/(3*(z+1+2/9))=(z+5/9)/(z+1+2/9) := by
    field_simp;ring
  rw [fr]
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

lemma relative_est {n : ℕ} (hn : 1≤h n) :
    |3*a n/tangent n-1| ≤
      2/E n + 6*exp 5*((2:ℝ)^(-(2/3):ℝ))^n + 18/h n := by
  obtain ⟨rp,rl⟩:=rate_bounds hn
  have xb:=x_nonneg n
  let M:=moment (X n) (rate n)
  let G:=Gamma (X n+1)
  have gp : 0<G := Real.Gamma_pos_of_pos (by linarith)
  have ep:=Epos n
  have ml : G ≤ M := by
    change G≤(1/rate n)^(X n+1)*G
    have r:=Real.one_le_rpow (show 1≤1/rate n by apply (le_div_iff₀ rp).mpr;linarith) (show 0≤X n+1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right r gp.le]
  have mp : 0<M := gp.trans_le ml
  have et : tangent n=E n*M := by unfold tangent E M moment;ring
  have tp : 0<tangent n := et ▸ mul_pos ep mp
  have bp:=integral_bound n rp
  have m1 : moment (X n) 1=G := by simp [moment,G]
  have m2 : moment (X n) (1/2)=(2:ℝ)^(X n+1)*G := by norm_num [moment,G]
  rw [m1,m2] at bp
  have ege : 1≤E n := Real.one_le_exp (by positivity)
  have cm : cutoff n*(2:ℝ)^(X n+1)=6*exp 5*((2:ℝ)^(-(2/3):ℝ))^n := by
    unfold cutoff X
    rw [Real.rpow_add (by norm_num),Real.rpow_one,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    have ex : (n:ℝ)/3=(-(2/3):ℝ)*(n:ℝ)+(n:ℝ) := by ring
    rw [ex,Real.rpow_add (by norm_num),Real.rpow_natCast]
    field_simp;ring
  rw [div_sub_one tp.ne',abs_div,abs_of_pos tp]
  apply (div_le_iff₀ tp).mpr
  have var:=variance_small hn
  have varmul:=mul_le_mul_of_nonneg_right var (mul_pos ep mp).le
  have cv : 0≤cutoff n*(2:ℝ)^(X n+1) := by unfold cutoff;positivity
  have gm : G≤E n*M := by nlinarith [mul_le_mul_of_nonneg_right ege mp.le]
  rw [et,←cm]
  change _ ≤ (2/E n+cutoff n*2^(X n+1)+18/h n)*(E n*M)
  rw [et] at bp
  apply bp.trans
  have htwo : 2/E n*(E n*M)=2*M := by field_simp
  change 2*G+cutoff n*(2^(X n+1)*G)+(E n/(3*v n^4))*(M*variance (X n) (rate n) (v n^3)) ≤ _
  linear_combination (norm := ring_nf) 2*ml + mul_le_mul_of_nonneg_left gm cv + varmul - htwo
  exact le_rfl

end
end Manyama


namespace Manyama
open Real Filter
open scoped Topology

noncomputable def stirCore (x : ℝ) := (x+1/2)*log x - x
noncomputable def gammaCorr (x : ℝ) := log (Gamma (x+1)) - stirCore x

lemma correction_int : Tendsto (fun m : ℕ => gammaCorr m) atTop (𝓝 (log (sqrt (2*Real.pi)))) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const ((1/2)*log 2)
  rw [show log (sqrt Real.pi) + (1/2)*log 2 = log (sqrt (2*Real.pi)) by
    rw [log_sqrt (by positivity), log_sqrt (by positivity), log_mul (by norm_num) pi_ne_zero]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num) hn.ne',
    log_div hn.ne' (exp_pos _).ne', log_exp]
  simp only [gammaCorr, Gamma_nat_eq_factorial, stirCore]
  ring

private theorem gamma_shift {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    0 ≤ log (Gamma (m+d+1))-log (Gamma (m+1))-d*log m ∧
    log (Gamma (m+d+1))-log (Gamma (m+1))-d*log m ≤ 1/m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rcases hd.eq_or_lt with rfl|dp
  · simp [mp.le]
  have feq {y : ℝ} (hy : 0<y) : log (Gamma (y+1)) = log (Gamma y)+log y := by
    rw [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne',add_comm]
  have lo := BohrMollerup.f_add_nat_ge convexOn_log_Gamma (@feq) (n:=m+1) (by omega) dp
  have hi := BohrMollerup.f_add_nat_le convexOn_log_Gamma (@feq) (n:=m+1) (by omega) dp hd'
  push_cast at lo hi
  rw [add_sub_cancel_right] at lo
  rw [show (m:ℝ)+1+d=m+d+1 by ring] at hi lo
  have muldiff : d*(log (m+1)-log m) ≤ (1:ℝ)/m := by
    have ratio : (0:ℝ)<(m+1)/m := by positivity
    have bound := log_le_sub_one_of_pos ratio
    rw [log_div (by positivity) mp.ne'] at bound
    have e : ((m:ℝ)+1)/m-1=1/m := by field_simp <;> ring
    rw [e] at bound
    calc
      _ ≤ d*(1/m) := mul_le_mul_of_nonneg_left bound hd
      _ ≤ 1/m := mul_le_of_le_one_left (by positivity) hd'
  simp only [Function.comp_apply] at lo hi
  constructor <;> linarith

private theorem core_shift {m d : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    0 ≤ stirCore (m+d) - stirCore m - d*log m ∧
    stirCore (m+d) - stirCore m - d*log m ≤ 2/m := by
  have mp : 0 < m := by linarith
  have mdp : 0 < m+d := by linarith
  have rp : 0 < (m+d)/m := div_pos mdp mp
  have lb := one_sub_inv_le_log_of_pos rp
  have ub := log_le_sub_one_of_pos rp
  rw [log_div mdp.ne' mp.ne'] at lb ub
  have e : (m+d)/m - 1 = d/m := by field_simp <;> ring
  have f : 1-((m+d)/m)⁻¹ = d/(m+d) := by rw [inv_div]; field_simp <;> ring
  rw [e] at ub
  rw [f] at lb
  have v : stirCore (m+d) - stirCore m - d*log m =
      (m+d+1/2)*(log (m+d)-log m)-d := by unfold stirCore; ring
  rw [v]
  have lp : 0 ≤ log (m+d)-log m := sub_nonneg.mpr (log_le_log mp (by linarith))
  constructor
  · have h := (div_le_iff₀ mdp).mp lb
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ub (show 0 ≤ m+d+1/2 by linarith)
    apply (le_div_iff₀ mp).2
    have z : ((m+d+1/2)*(d/m))*m = (m+d+1/2)*d := by field_simp <;> ring
    have h' := mul_le_mul_of_nonneg_right h mp.le
    rw [z] at h'
    nlinarith [mul_le_mul_of_nonneg_right hd' hd]

lemma gammaCorr_tendsto : Tendsto gammaCorr atTop (𝓝 (log (sqrt (2*Real.pi)))) := by
  have base := correction_int.comp (tendsto_nat_floor_atTop (α:=ℝ))
  have err : Tendsto (fun x : ℝ => gammaCorr x - gammaCorr ⌊x⌋₊) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have den : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
    have upper : Tendsto (fun x : ℝ => 2/(⌊x⌋₊:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp den).const_mul 2
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ upper
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    let m := ⌊x⌋₊
    have hm : 1 ≤ m := (Nat.le_floor (by norm_num; linarith))
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
    let d : ℝ := x-m
    have hd : 0 ≤ d := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have hd' : d ≤ 1 := by dsimp [d,m]; linarith [Nat.lt_floor_add_one x]
    have g := gamma_shift hm hd hd'
    have f := core_shift hmr hd hd'
    have eqx : (m:ℝ)+d=x := by dsimp [d]; ring
    rw [eqx] at g f
    change |gammaCorr x - gammaCorr (m:ℝ)| ≤ 2/m
    unfold gammaCorr
    rw [abs_le]
    constructor <;> linarith [g.1,g.2,f.1,f.2,show (1:ℝ)/m ≤ 2/m by gcongr <;> norm_num]
  convert base.add err using 1 <;> simp [Function.comp_def]

end Manyama


namespace Manyama
open Real Filter
open scoped Topology

private lemma constDiv (c : ℝ) : Tendsto (fun x : ℝ => c/x) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul c

/-- Third-order logarithm error on the reciprocal scale. -/
noncomputable def logError (c z : ℝ) :=
  z^3 * (log (1+c/z) - c/z + (c/z)^2/2 - (c/z)^3/3)

lemma logError_tendsto (c : ℝ) : Tendsto (logError c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun z : ℝ => (2*|c|^4)/z) ?_ (constDiv _)
  filter_upwards [eventually_ge_atTop (2*|c| + 1)] with z hz
  have hp : 0 < z := by linarith [abs_nonneg c]
  have habs : |-c/z| = |c|/z := by rw [abs_div, abs_neg, abs_of_pos hp]
  have hhalf : |c|/z < 1/2 := by apply (div_lt_iff₀ hp).2; linarith
  have less : |-c/z| < 1 := by rw [habs]; linarith
  have hl := Real.abs_log_sub_add_sum_range_le less 3
  rw [habs] at hl
  norm_num [Finset.sum_range_succ] at hl
  rw [Real.norm_eq_abs, logError, abs_mul, abs_of_pos (pow_pos hp 3)]
  have he : -c / z + (-c / z)^2/2 + (-c / z)^3/3 + log (1- -c/z)
      = log (1+c/z)-c/z+(c/z)^2/2-(c/z)^3/3 := by
    rw [neg_div, sub_neg_eq_add]; ring
  have hbound : |log (1+c/z)-c/z+(c/z)^2/2-(c/z)^3/3| ≤ (|c|/z)^4/(1-|c|/z) := by
    rw [← he]
    convert hl using 2 <;> ring_nf
  calc
    _ ≤ z^3 * ((|c|/z)^4/(1-|c|/z)) := mul_le_mul_of_nonneg_left hbound (pow_nonneg hp.le _)
    _ ≤ 2*|c|^4/z := by
      have hden : 0 < 1-|c|/z := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hden]
      have hterm : 0 ≤ |c|^4 / z := by positivity
      calc
        z ^ 3 * (|c| / z) ^ 4 = |c|^4 / z := by field_simp <;> ring
        _ ≤ 2*|c|^4/z*(1-|c|/z) := by
          calc
            _ ≤ (|c|^4/z)*(2*(1-|c|/z)) := le_mul_of_one_le_right hterm (by linarith)
            _ = _ := by ring

noncomputable def shiftedLog (z : ℝ) := log (1+(2/9:ℝ)/z) - log (1+(-4/9:ℝ)/z)

lemma shiftedLog_zero : Tendsto shiftedLog atTop (𝓝 0) := by
  have lim (c : ℝ) : Tendsto (fun z : ℝ => log (1+c/z)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add (constDiv c)).log
      (show (1:ℝ)+0 ≠ 0 by norm_num))
  unfold shiftedLog
  simpa using (lim (2/9)).sub (lim (-4/9))

lemma tangentLogLimit :
    Tendsto (fun z : ℝ => (z+2/9)^2/3 + (z^3+1)*shiftedLog z - z^2 - (2/9)*z)
      atTop (𝓝 (4/81)) := by
  have hlim := (((logError_tendsto (2/9)).sub (logError_tendsto (-4/9))).add
    shiftedLog_zero).add_const (4/81)
  simp only [sub_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp [logError, shiftedLog]
  field_simp
  ring

end Manyama


namespace Manyama
open Real Filter OMA.S_oeis_a357532
open scoped Topology

private lemma Xlim : Tendsto X atTop atTop := by
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<3)

private lemma hlim : Tendsto h atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Xlim

lemma scalar : Tendsto (fun n : ℕ => (tangent n / 3) / normal n) atTop (𝓝 constant) := by
  have limit := (Real.continuous_exp.continuousAt.tendsto.comp ((gammaCorr_tendsto.comp Xlim).add (tangentLogLimit.comp hlim))).div_const
    (3*sqrt 3)
  rw [exp_add, exp_log (by positivity)] at limit
  have eqC : sqrt (2*Real.pi)*exp (4/81)/(3*sqrt 3)=constant := by unfold constant; ring
  rw [eqC] at limit
  refine limit.congr' ?_
  filter_upwards [hlim.eventually_gt_atTop 1, eventually_gt_atTop 0] with n hz hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have xp : 0 < X n := by unfold X; positivity
  have zp : 0 < h n := by linarith
  have zcube : h n^3 = X n := by
    unfold h
    rw [← rpow_mul_natCast xp.le]
    norm_num
  have zsquare : (X n)^(2/3:ℝ) = (h n)^2 := by
    unfold h
    rw [← rpow_mul_natCast xp.le]
    norm_num
  have vp : 0 < v n := by unfold v; linarith
  have rp : 0 < rate n := by
    unfold rate v
    have : (2:ℝ)/(3*(h n+2/9)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have rat : (1:ℝ)/rate n = (1+(2/9:ℝ)/h n)/(1+(-4/9:ℝ)/h n) := by
    have hd : 0 < 1+(-4/9:ℝ)/h n := by
      have hh : -(1:ℝ) < (-4/9:ℝ)/h n := (lt_div_iff₀ zp).2 (by linarith)
      linarith
    apply (div_eq_div_iff rp.ne' hd.ne').2
    unfold rate v
    field_simp [zp.ne', show h n+2/9 ≠ 0 by linarith] <;> ring
  have ld : log (1/rate n) = shiftedLog (h n) := by
    rw [rat, shiftedLog, log_div]
    · positivity
    · have : (0:ℝ) < 1+(-4/9:ℝ)/h n := by
        have hh : -(1:ℝ) < (-4/9:ℝ)/h n := (lt_div_iff₀ zp).2 (by linarith)
        linarith
      exact this.ne'
  have nrep : (n:ℝ) = 3*X n := by unfold X; ring
  have ln : log (n:ℝ) = log 3 + log (X n) := by
    conv_lhs => rw [nrep]
    exact log_mul (by norm_num) xp.ne'
  have npow : 0 < normal n := by unfold normal; positivity
  have tp : 0 < tangent n := by
    unfold tangent
    exact mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos (by positivity) _))
      (Gamma_pos_of_pos (by linarith))
  apply Real.log_injOn_pos
  · change 0 < exp _ / (3*sqrt 3)
    positivity
  · change 0 < tangent n/3/normal n
    positivity
  change log (exp (gammaCorr (X n) + ((h n+2/9)^2/3 +
    (h n^3+1)*shiftedLog (h n) - h n^2 - (2/9)*h n)) / (3*sqrt 3)) =
    log (tangent n / 3 / normal n)
  rw [log_div (by positivity) (by positivity), log_exp, log_mul (by norm_num) (by positivity),
    log_sqrt (by norm_num), log_div (by positivity) npow.ne',
    log_div tp.ne' (by norm_num)]
  unfold tangent
  rw [log_mul (by positivity) (Gamma_pos_of_pos (by linarith : 0 < X n+1)).ne',
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow (by positivity),ld]
  have nval : normal n = (n:ℝ)^(X n+1/2) / (3^(X n) *
      exp (X n-(X n)^(2/3:ℝ)-(2/9)*h n)) := rfl
  rw [nval,log_div (by positivity) (by positivity),log_rpow np,
    log_mul (by positivity) (exp_pos _).ne',log_rpow (by norm_num),log_exp,
    ln, zsquare, zcube]
  unfold gammaCorr stirCore v
  ring

end Manyama

namespace Manyama
noncomputable section
open Real Filter OMA.S_oeis_a357532
open scoped Topology

lemma relative_limit : Tendsto (fun n : ℕ => 3*a n/tangent n) atTop (𝓝 1) := by
  have vt : Tendsto v atTop atTop := htends.atTop_add tendsto_const_nhds
  have et : Tendsto E atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    exact ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp vt).atTop_div_const (by norm_num : (0:ℝ)<3)
  have l₁ : Tendsto (fun n => 2/E n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp et).const_mul 2
  have l₂ : Tendsto (fun n : ℕ => 6*exp 5*((2:ℝ)^(-(2/3):ℝ))^n) atTop (𝓝 0) := by
    have e:=tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤(2:ℝ)^(-(2/3):ℝ) by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    simpa using e.const_mul (6*exp 5)
  have l₃ : Tendsto (fun n => 18/h n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htends).const_mul 18
  have err : Tendsto (fun n : ℕ => 3*a n/tangent n-1) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [htends.eventually_ge_atTop 1] with n hn
      exact relative_est hn
    · simpa using (l₁.add l₂).add l₃
  simpa using err.add (tendsto_const_nhds (x:=1))

lemma result : Statement := by
  have lim:=relative_limit.mul scalar
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [htends.eventually_ge_atTop 1] with n hn
  have rp:=(rate_bounds hn).1
  have tp : 0<tangent n := by
    unfold tangent;positivity [x_nonneg n]
  change (3*a n/tangent n)*((tangent n/3)/normal n)=a n/normal n
  field_simp [tp.ne']

end
end Manyama

theorem OMA.solution : type_of% @OMA.S_oeis_a357532.main := Manyama.result
