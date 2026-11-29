import OMAStatements.S_oeis_a358560


/-! From Manyama’s factorial sum and the kernel suggested by van Hoeij.
The Gamma variance and Stirling interpolation also occur in the A357532 proof (PR 61170). -/

namespace Manyama
noncomputable section
open Real OMA.S_oeis_a358560
def B : ℝ := A^2/4
def v (n : ℕ) : ℝ := h n + 2*A/9
def rate (n : ℕ) : ℝ := 1 - 2*A/(3*v n) + B/(3*(v n)^2)
def intercept (n : ℕ) : ℝ := A*(v n)^2/3-2*B*(v n)/3
def tangent (n : ℕ) : ℝ :=
  exp (intercept n)*(1/rate n)^(X n+1/2)*Gamma (X n+1/2)
def mainScale (n : ℕ) : ℝ := (4:ℝ)^(X n)*tangent n/(3*sqrt Real.pi)
end
end Manyama

namespace Manyama
noncomputable section
open Real Finset OMA.S_oeis_a358560

def coeff (n k : ℕ) : ℕ := (n-k).choose (2*k)
def poly (n : ℕ) (t : ℝ) := ∑ k ∈ range (n/3+1), (coeff n k:ℝ)*(4*t)^k

lemma coeff_vanish {n k : ℕ} (h : n<3*k) : coeff n k=0 := by
  unfold coeff;apply Nat.choose_eq_zero_of_lt;omega

lemma coeff_rec (n k : ℕ) : coeff (n+3) (k+1)+coeff (n+1) (k+1) =
    2*coeff (n+2) (k+1)+coeff n k := by
  by_cases h:3*k≤n
  · obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show k≤n by omega)
    rw [hd]
    unfold coeff
    simp only [show k+d+3-(k+1)=d+2 by omega,show k+d+1-(k+1)=d by omega,
      show k+d+2-(k+1)=d+1 by omega,show k+d-k=d by omega,
      show 2*(k+1)=2*k+2 by omega]
    rw [Nat.choose_succ_succ (d+1) (2*k+1),Nat.choose_succ_succ d (2*k+1),
      Nat.choose_succ_succ d (2*k)]
    simp only [Nat.succ_eq_add_one,show 2*k+1+1=2*k+2 by omega]
    omega
  · rw [coeff_vanish (by omega : n+3<3*(k+1)),coeff_vanish (by omega : n+1<3*(k+1)),
      coeff_vanish (by omega : n+2<3*(k+1)),coeff_vanish (by omega : n<3*k)]

lemma poly_extend {n m : ℕ} (hm : n/3 < m) (t : ℝ) :
    poly n t=∑ k ∈ range m, (coeff n k:ℝ)*(4*t)^k := by
  unfold poly;apply Finset.sum_subset (range_mono (by omega))
  intro k _ h;have hn : n<3*k := by simp only [mem_range] at h;omega
  simp [coeff_vanish hn]

lemma poly_rec (n : ℕ) (t : ℝ) :
    poly (n+3) t=2*poly (n+2) t-poly (n+1) t+4*t*poly n t := by
  have pr (s : ℕ) (hs:s ≤ 3) : poly (n+s) t =
      1+∑ k ∈ range (n+1), (coeff (n+s) (k+1):ℝ)*(4*t)^(k+1) := by
    rw [poly_extend (m:=n+2) (by omega),sum_range_succ']
    simp [coeff,add_comm]
  rw [pr 3 (by decide),pr 2 (by decide),pr 1 (by decide),poly_extend (m:=n+1) (by omega : n/3<n+1)]
  have eq : ∀ k, (coeff (n+3) (k+1):ℝ)*(4*t)^(k+1) =
      2*((coeff (n+2) (k+1):ℝ)*(4*t)^(k+1))- (coeff (n+1) (k+1):ℝ)*(4*t)^(k+1)+
      4*t*((coeff n k:ℝ)*(4*t)^k) := by
    intro k
    have cr : (coeff (n+3) (k+1):ℝ)+coeff (n+1) (k+1)=2*coeff (n+2) (k+1)+coeff n k := by exact_mod_cast coeff_rec n k
    simp only [pow_succ]
    linear_combination ((4*t)^k*(4*t))*cr
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  ring

lemma poly_small (t : ℝ) : poly 0 t=1 ∧ poly 1 t=1 ∧ poly 2 t=1 := by
  norm_num [poly,coeff,Finset.sum_range_succ]

end
end Manyama

namespace Manyama
noncomputable section
open Real OMA.S_oeis_a358560

def rho (L : ℝ) := L*(L-1)^2/4
def ampl (L : ℝ) := L/(3*L-1)
def res (L : ℝ) (n : ℕ) := poly n (rho L)-ampl L*L^n
def red (L : ℝ) (n : ℕ) := res L n/(L-1)^n
def slope (L : ℝ) := (2-L)/(L-1)

lemma res3 (L : ℝ) (n : ℕ) : res L (n+3)=
    2*res L (n+2)-res L (n+1)+4*rho L*res L n := by
  unfold res
  rw [poly_rec]
  unfold rho
  simp only [pow_succ];ring

lemma res2 {L : ℝ} (hl : 1≤L) (n : ℕ) :
    res L (n+2)=(2-L)*res L (n+1)-(L-1)^2*res L n := by
  induction n with
  | zero =>
    obtain ⟨f₀,f₁,f₂⟩:=poly_small (rho L)
    have ha : (3*L-1)*ampl L=L := by unfold ampl;field_simp [show 3*L-1≠0 by linarith]
    simp only [res,Nat.zero_add,f₀,f₁,f₂,pow_zero,pow_one,mul_one]
    linear_combination (1-L)*ha
  | succ n ih =>
    rw [res3]
    unfold rho
    linear_combination L*ih

lemma red2 {L : ℝ} (hl : 2≤L) (n : ℕ) : red L (n+2)=slope L*red L (n+1)-red L n := by
  unfold red slope;rw [res2 (by linarith:1≤L)]
  simp only [pow_succ]
  field_simp [show L-1≠0 by linarith]

def energy (L : ℝ) (n : ℕ) := (red L n)^2+(red L (n+1))^2-slope L*red L n*red L (n+1)

lemma energy_constant {L : ℝ} (hl : 2≤L) (n : ℕ) : energy L n=energy L 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←ih];unfold energy;rw [red2 hl n];ring

lemma large_pole {L : ℝ} (hl : 2≤L) (n : ℕ) : |res L n|≤3*(L-1)^n := by
  have dp : 0<L-1 := by linarith
  have ts : 0<3*L-1 := by linarith
  have sp : -1 ≤ slope L ∧ slope L≤0 := by
    unfold slope
    exact ⟨(le_div_iff₀ dp).mpr (by linarith),(div_nonpos_of_nonpos_of_nonneg (by linarith) dp.le)⟩
  have ap : 0≤ampl L ∧ ampl L≤1 := by
    unfold ampl
    exact ⟨div_nonneg (by linarith) ts.le,(div_le_one ts).mpr (by linarith)⟩
  obtain ⟨p0,p1,_⟩:=poly_small (rho L)
  have r₀ : |red L 0|≤1 := by simpa [red,res,p0] using (abs_le.mpr (show -1≤1-ampl L ∧ 1-ampl L≤1 by constructor <;> linarith))
  have r₁ : |red L 1|≤1 := by
    simp only [red,res,p1,pow_one]
    rw [abs_div,abs_of_pos dp,div_le_one dp,abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ap.2 (show 0≤L by linarith)]
    · nlinarith [mul_nonneg ap.1 (show 0≤L by linarith)]
  have ec : energy L 0≤3 := by
    unfold energy
    have rr:=abs_le.mp r₀;have ss:=abs_le.mp r₁
    have sm : |slope L|≤1 := abs_le.mpr ⟨sp.1,by linarith [sp.2]⟩
    have prod : |slope L*red L 0*red L 1|≤1 := by
      rw [abs_mul,abs_mul];calc
        _ ≤ 1*1*1 := by gcongr
        _ = (1:ℝ) := by norm_num
    nlinarith [sq_abs (red L 0),sq_abs (red L 1),
      sq_le_sq₀ (abs_nonneg _) (by norm_num: (0:ℝ)≤1) |>.2 r₀,
      sq_le_sq₀ (abs_nonneg _) (by norm_num: (0:ℝ)≤1) |>.2 r₁,(abs_le.mp prod).1]
  have e₁ : 0≤ slope L+1 := by linarith [sp.1]
  have e₂ : 0≤1-slope L := by linarith [sp.2]
  have es : (slope L)^2≤1 := by nlinarith [mul_nonneg e₁ e₂]
  have ee:=(energy_constant hl n).trans_le ec
  unfold energy at ee
  have rs : (red L n)^2≤4 := by
    nlinarith [sq_nonneg (2*red L (n+1)-slope L*red L n),
      mul_nonneg (sub_nonneg.mpr es) (sq_nonneg (red L n))]
  have ab : |red L n|≤3 := by nlinarith [sq_abs (red L n)]
  rw [red,abs_div,abs_of_pos (pow_pos dp n)] at ab
  exact (div_le_iff₀ (pow_pos dp n)).mp ab

lemma poly_nonneg {t : ℝ} (ht : 0≤t) (n : ℕ) : 0≤poly n t := by unfold poly;positivity

lemma small_poly {t : ℝ} (ht : 0≤t) (hu : t≤1) (n : ℕ) : poly n t≤4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · rw [(poly_small t).1,pow_zero]
    rcases n with _|n
    · rw [(poly_small t).2.1];norm_num
    rcases n with _|n
    · rw [(poly_small t).2.2];norm_num
    have h₀:=ih n (by omega);have h₂:=ih (n+2) (by omega)
    rw [poly_rec]
    have cc:=mul_le_mul_of_nonneg_right hu (poly_nonneg ht n)
    simp only [pow_succ] at *
    nlinarith [poly_nonneg ht (n+1),pow_nonneg (by norm_num : (0:ℝ)≤4) n]

lemma pole_error {L : ℝ} (hl : 1≤L) (n : ℕ) :
    |res L n|≤2*(4:ℝ)^n+3*(4*rho L)^(X n) := by
  have pp : 0≤rho L := by unfold rho;positivity
  have rp : 0≤(4*rho L)^(X n) := by positivity
  by_cases h:2≤L
  · have d : 0≤L-1 := by linarith
    have cube : (L-1)^3≤4*rho L := by unfold rho;nlinarith [sq_nonneg (L-1)]
    have powbd:=Real.rpow_le_rpow (pow_nonneg d _) cube (show 0≤X n by unfold X;positivity)
    rw [←Real.rpow_natCast_mul d] at powbd
    push_cast at powbd
    rw [show (3:ℝ)*X n=n by unfold X;ring,Real.rpow_natCast] at powbd
    linarith [large_pole h n,pow_nonneg (by norm_num : (0:ℝ)≤4) n]
  · have bound : rho L≤1 := by
      unfold rho
      have ss : (L-1)^2≤1 := by nlinarith [mul_nonneg (show 0≤L by linarith) (show 0≤2-L by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left ss (show 0≤L by linarith)]
    have amp : 0≤ampl L ∧ ampl L≤1 := by
      unfold ampl
      exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
    have pbd:=small_poly pp bound n
    have lbd:=pow_le_pow_left₀ (show 0≤L by linarith) (show L≤(4:ℝ) by linarith) n
    have pos4 : 0≤(4:ℝ)^n := by positivity
    unfold res
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right amp.2 (pow_nonneg (by linarith : 0≤L) n),poly_nonneg pp n],by nlinarith [mul_nonneg amp.1 (pow_nonneg (by linarith : 0≤L) n)]⟩
end
end Manyama

namespace Manyama
noncomputable section
open Real Set Finset MeasureTheory OMA.S_oeis_a358560
def weight (x l t : ℝ) := t^x*exp (-(l*t))
def moment (x l : ℝ) := (1/l)^(x+1)*Gamma (x+1)
lemma integral_weight {x l : ℝ} (hx : -1<x) (hl : 0<l) :
    ∫ t in Ioi (0:ℝ), weight x l t = moment x l := by
  simpa [weight,moment] using integral_rpow_mul_exp_neg_mul_Ioi (a:=x+1) (by linarith) hl
lemma weight_int {x l : ℝ} (hx : -1<x) (hl : 0<l) :
    IntegrableOn (weight x l) (Ioi 0) := by
  by_contra hh
  have eq:=integral_undef hh
  rw [integral_weight hx hl] at eq
  have gx:=Real.Gamma_pos_of_pos (by linarith : 0 < x+1)
  exact (show 0 < moment x l by unfold moment;positivity).ne' eq

lemma half_fact (k : ℕ) : (4:ℝ)^k*Gamma (k+1/2)=sqrt π*(2*k).factorial/k.factorial := by
  induction k with
  | zero => norm_num [Real.Gamma_one_half_eq]
  | succ k ih =>
    have hp : 0<(k:ℝ)+1/2 := by positivity
    rw [Nat.cast_succ,show (k:ℝ)+1+1/2=(k+1/2)+1 by ring,Real.Gamma_add_one hp.ne',
      show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ k,pow_succ]
    push_cast
    calc
      _ = ((k:ℝ)+1/2)*4*((4:ℝ)^k*Gamma (k+1/2)) := by ring
      _ = _ := by rw [ih];field_simp;ring

lemma integrated_coeff {n k : ℕ} (hk : k≤n/3) :
    (coeff n k:ℝ)*((4:ℝ)^k*Gamma (k+1/2)) =
    sqrt π*((n-k).factorial:ℝ)/((k.factorial:ℝ)*(n-3*k).factorial) := by
  have hh : 2*k≤n-k := by omega
  have hc:=Nat.choose_mul_factorial_mul_factorial hh
  rw [show n-k-2*k=n-3*k by omega] at hc
  have hcr : (coeff n k:ℝ)*(2*k).factorial*(n-3*k).factorial=(n-k).factorial := by exact_mod_cast hc
  rw [half_fact]
  field_simp
  exact hcr

def base (t : ℝ) := weight (-1/2) 1 t
def raw (n : ℕ) (t : ℝ) := base t*poly n t

lemma raw_eq (n : ℕ) {t : ℝ} (tp : 0<t) : raw n t =
    ∑ k ∈ Finset.range (n/3+1), ((coeff n k:ℝ)*4^k)*weight (k-1/2) 1 t := by
  unfold raw base poly;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have poweq : t^((k:ℝ)-1/2)=t^(-1/2:ℝ)*t^k := by
    rw [show (k:ℝ)-1/2=-1/2+k by ring,Real.rpow_add tp,Real.rpow_natCast]
  unfold weight;rw [poweq,mul_pow];ring

lemma raw_int (n : ℕ) : IntegrableOn (raw n) (Ioi 0) := by
  have hh : IntegrableOn (fun t => ∑ k ∈ Finset.range (n/3+1),
    ((coeff n k:ℝ)*4^k)*weight (k-1/2) 1 t) (Ioi 0) :=
    integrable_finsetSum _ (fun k _ => (weight_int (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)).const_mul _)
  apply hh.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (raw_eq n ht).symm

lemma integral_raw (n : ℕ) : (∫ t in Ioi (0:ℝ),raw n t) = sqrt π*a n := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => raw_eq n ht)]
  rw [integral_finsetSum _ (fun k _ => (weight_int (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)).const_mul _)]
  unfold a
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hs : k≤n/3 := by have:=Finset.mem_range.mp hk;omega
  rw [integral_const_mul,integral_weight (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)]
  simp only [moment,div_one,Real.one_rpow,one_mul,show (k:ℝ)-1/2+1=k+1/2 by ring]
  convert integrated_coeff hs using 1 <;> ring

end
end Manyama

namespace Manyama
noncomputable section
open Real Set MeasureTheory Filter

def φ (w : ℝ) := ((w^3-w)/2)^2
def φ' (w : ℝ) := (w^3-w)*(3*w^2-1)/2
def ψ (w : ℝ) := w^6/4
def ψ' (w : ℝ) := 3*w^5/2

structure MapData (f d : ℝ→ℝ) (b : ℝ) : Prop where
  image : f '' Ioi 1 = Ioi b
  deriv : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (d x) (Ioi 1) x
  mono : MonotoneOn f (Ioi 1)

lemma φdata : MapData φ φ' 0 := by
  have mon : StrictMonoOn φ (Ici 1) := by
    intro a ha b hb hab
    change 1≤a at ha;change 1≤b at hb
    have pos : 0 < b^2+a*b+a^2-1 := by
      nlinarith [mul_le_mul_of_nonneg_right ha (show 0≤b by linarith),sq_nonneg (a-1),sq_nonneg (b-1)]
    have a3 : 0≤a^3-a := by
      nlinarith [mul_nonneg (show 0≤a*(a+1) by positivity [show (0:ℝ)≤a by linarith]) (sub_nonneg.mpr ha)]
    unfold φ
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    nlinarith [mul_pos (sub_pos.mpr hab) pos]
  have lim : Tendsto φ atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have a3 : x≤(x^3-x)/2 := by
      nlinarith [mul_nonneg (show 0≤x*(x+2) by positivity [show (0:ℝ)≤x by linarith]) (show 0≤x-2 by linarith)]
    calc
      x ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
      _ ≤ _ := pow_le_pow_left₀ (by linarith) a3 2
  have cont : ContinuousOn φ (Ici 1) := by unfold φ;fun_prop
  refine ⟨by simpa [φ] using cont.image_Ioi_of_strictMonoOn mon lim,?_,(mon.mono Ioi_subset_Ici_self).monotoneOn⟩
  intro x _
  apply HasDerivAt.hasDerivWithinAt
  have hh : HasDerivAt φ (2*((x^3-x)/2)^1*((3*x^2-1)/2)) x :=
    (((hasDerivAt_pow 3 x).sub (hasDerivAt_id x)).div_const 2).pow 2
  rw [show φ' x=2*((x^3-x)/2)^1*((3*x^2-1)/2) by unfold φ';ring]
  exact hh

lemma ψdata : MapData ψ ψ' (1/4) := by
  have mon : StrictMonoOn ψ (Ici 1) := by
    intro a ha b _ hab
    change 1≤a at ha
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact pow_lt_pow_left₀ hab (by linarith) (by decide)
  have lim : Tendsto ψ atTop atTop := by
    exact (tendsto_pow_atTop (by decide : (6:ℕ)≠0)).atTop_div_const (by norm_num : (0:ℝ)<4)
  have cont : ContinuousOn ψ (Ici 1) := by unfold ψ;fun_prop
  refine ⟨by simpa [ψ] using cont.image_Ioi_of_strictMonoOn mon lim,?_,(mon.mono Ioi_subset_Ici_self).monotoneOn⟩
  intro x _
  apply HasDerivAt.hasDerivWithinAt
  have hh : HasDerivAt ψ (6*x^5/4) x := (hasDerivAt_pow 6 x).div_const 4
  rw [show ψ' x=6*x^5/4 by unfold ψ';ring]
  exact hh

lemma MapData.integral {f d : ℝ→ℝ} {b : ℝ} (hd : MapData f d b) (g : ℝ→ℝ) :
    (∫ u in Ioi b,g u) = ∫ w in Ioi (1:ℝ), d w*g (f w) := by
  rw [←hd.image];exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd.deriv hd.mono g

lemma MapData.integrable {f d : ℝ→ℝ} {b : ℝ} (hd : MapData f d b) (g : ℝ→ℝ) :
    IntegrableOn g (Ioi b) ↔ IntegrableOn (fun w=>d w*g (f w)) (Ioi 1) := by
  rw [←hd.image]
  exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd.deriv hd.mono (g:=g)

end
end Manyama

namespace Manyama
noncomputable section
open Real Set MeasureTheory OMA.S_oeis_a358560

def g (t : ℝ) := A*(t^(1/3:ℝ))^2-B*t^(1/3:ℝ)
def profile (n : ℕ) (t : ℝ) := weight (X n-1/2) 1 t*exp (g t)
def W (n : ℕ) (w : ℝ) := w^(2*n+2)*exp (-φ w)
def principal (n : ℕ) : ℝ := ∫ w in Ioi (1:ℝ),W n w

lemma apos : 0<A := by unfold A;positivity
lemma Acube : A^3=2 := by unfold A;rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)];norm_num
lemma A4 : (4:ℝ)^(1/3:ℝ)=A^2 := by
  unfold A
  rw [show (4:ℝ)=2^(2:ℕ) by norm_num,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  norm_num

lemma ψprofile {w : ℝ} (hw : 1<w) (n : ℕ) :
    (4:ℝ)^(X n)/3*(ψ' w*profile n (ψ w))=W n w := by
  have wp : 0<w := by linarith
  have qp : 0<ψ w := by unfold ψ;positivity
  have rt : (ψ w)^(1/3:ℝ)=w^2/A^2 := by
    unfold ψ
    rw [Real.div_rpow (by positivity) (by norm_num),←Real.rpow_natCast_mul wp.le,A4]
    norm_num
  have sg : (ψ w)^(1/2:ℝ)=w^3/2 := by
    unfold ψ
    rw [Real.div_rpow (by positivity) (by norm_num),←Real.rpow_natCast_mul wp.le]
    norm_num [←Real.sqrt_eq_rpow]
  have qx : (ψ w)^(X n)=w^(2*n)/(4:ℝ)^(X n) := by
    unfold ψ
    rw [Real.div_rpow (by positivity) (by norm_num),←Real.rpow_natCast_mul wp.le]
    rw [show ((6:ℕ):ℝ)*X n=(2*n:ℕ) by unfold X;push_cast;ring,Real.rpow_natCast]
  have gg : g (ψ w)=w^4/2-w^2/4 := by
    unfold g B;rw [rt]
    field_simp [apos.ne']
    nlinarith [Acube,show A^3*w^4=2*w^4 by rw [Acube]]
  unfold profile weight
  rw [mul_assoc (ψ w ^(X n-1/2)),←exp_add,gg,show -(1*ψ w)+(w^4/2-w^2/4)= -φ w by unfold φ ψ;ring,
    Real.rpow_sub qp,qx,sg]
  unfold W ψ'
  have pp : 0<(4:ℝ)^(X n) := by positivity
  field_simp [pp.ne',wp.ne'];ring

lemma common {w : ℝ} (hw : 1<w) : φ w=rho (w^2) ∧ 0<φ' w ∧ 0<φ w := by
  have ww : 0<w^2-1 := by nlinarith [sq_nonneg (w-1)]
  have hp : 0<w^3-w := by nlinarith [mul_pos (show 0<w by linarith) ww]
  refine ⟨?_,?_,?_⟩
  · unfold φ rho;ring
  · unfold φ';positivity [show (0:ℝ)<3*w^2-1 by linarith]
  · unfold φ;positivity

lemma pole_profile {w : ℝ} (hw : 1<w) (n : ℕ) :
    (φ' w*base (φ w))*(ampl (w^2)*(w^2)^n)=W n w := by
  have hr : 0 < (w^3-w)/2 := by nlinarith [mul_pos (show 0<w by linarith) (show 0<w^2-1 by nlinarith [sq_nonneg (w-1)])]
  have rp : 0 < 3*w^2-1 := by nlinarith [sq_nonneg (w-1)]
  have ph:= (common hw).2.2
  have p : (φ w)^(-1/2:ℝ)=((w^3-w)/2)⁻¹ := by
    rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg ph.le,←Real.sqrt_eq_rpow,φ,Real.sqrt_sq hr.le]
  unfold base weight
  rw [p,one_mul]
  have c : φ' w * ((w^3-w)/2)⁻¹ * ampl (w^2) = w^2 := by
    unfold φ' ampl
    rw [show (w^3-w)*(3*w^2-1)/2=(3*w^2-1)*((w^3-w)/2) by ring,
      mul_assoc (3*w^2-1) ((w^3-w)/2), mul_inv_cancel₀ hr.ne', mul_one]
    field_simp [rp.ne']
  unfold W
  rw [←pow_mul,pow_add]
  linear_combination (exp (-φ w)*w^(2*n))*c

end
end Manyama

namespace Manyama
noncomputable section
open Real Set Filter MeasureTheory OMA.S_oeis_a358560

def bound (n : ℕ) (t : ℝ) := (2*4^n)*base t+(3*(4:ℝ)^(X n))*weight (X n-1/2) 1 t

lemma bound_int (n : ℕ) : IntegrableOn (bound n) (Ioi 0) := by
  have xp : 0≤X n := by unfold X;positivity
  exact ((weight_int (by norm_num : -(1:ℝ)< -1/2) (by norm_num : (0:ℝ)<1)).const_mul _).add
    ((weight_int (by linarith : -1<X n-1/2) (by norm_num : (0:ℝ)<1)).const_mul _)

lemma bound_value (n : ℕ) : (∫ t in Ioi (0:ℝ),bound n t) =
    2*4^n*sqrt π+3*4^(X n)*Gamma (X n+1/2) := by
  have xp : 0≤X n := by unfold X;positivity
  unfold bound base
  rw [integral_add ((weight_int (by norm_num : -(1:ℝ)< -1/2) (by norm_num : (0:ℝ)<1)).const_mul _)
    ((weight_int (by linarith : -1<X n-1/2) (by norm_num : (0:ℝ)<1)).const_mul _),
    integral_const_mul,integral_const_mul,integral_weight (by norm_num) (by norm_num),integral_weight (by linarith) (by norm_num)]
  norm_num [moment,show X n-1/2+1=X n+1/2 by ring,Gamma_one_half_eq]

lemma raw_dom (n : ℕ) {w : ℝ} (hw : 1<w) :
    |φ' w*raw n (φ w)-W n w|≤φ' w*bound n (φ w) := by
  obtain ⟨ww,dp,tp⟩:=common hw
  have bpos : 0≤base (φ w) := by unfold base weight;positivity
  have bop : base (φ w)*(φ w)^(X n)=weight (X n-1/2) 1 (φ w) := by
    unfold base weight;rw [mul_right_comm,←Real.rpow_add tp];ring_nf
  rw [←pole_profile hw n]
  unfold raw;rw [←mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg dp.le bpos)]
  rw [ww] at *
  have re:=pole_error (show 1≤w^2 by nlinarith [sq_nonneg (w-1)]) n
  unfold res at re
  have rr:=mul_le_mul_of_nonneg_left re (mul_nonneg dp.le bpos)
  rw [Real.mul_rpow (by norm_num) tp.le] at rr
  unfold bound
  calc
    _ ≤ _ := rr
    _ = _ := by rw [←bop];ring

lemma raw_principal_error (n : ℕ) :
    |sqrt π*a n-principal n| ≤ 2*4^n*sqrt π+3*4^(X n)*Gamma (X n+1/2) := by
  let r:=fun w=>φ' w*raw n (φ w)
  let d:=fun w=>φ' w*bound n (φ w)
  have ir : IntegrableOn r (Ioi 1) := (φdata.integrable _).mp (raw_int n)
  have id' : IntegrableOn d (Ioi 1) := (φdata.integrable _).mp (bound_int n)
  have dm : ∀ᵐ w ∂volume.restrict (Ioi (1:ℝ)), |r w-W n w|≤d w := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))] with w hw
    exact raw_dom n hw
  have iw : IntegrableOn (W n) (Ioi 1) := by
    apply (ir.abs.add id').mono'
    · apply Continuous.aestronglyMeasurable
      unfold W φ;fun_prop
    filter_upwards [dm] with w hw
    simp only [Real.norm_eq_abs,Pi.add_apply]
    linarith [abs_sub_abs_le_abs_sub (W n w) (r w),abs_sub_comm (W n w) (r w)]
  rw [←integral_raw,φdata.integral,←bound_value,φdata.integral (bound n)]
  unfold principal
  rw [←integral_sub ir iw]
  exact (abs_integral_le_integral_abs).trans (integral_mono_ae (ir.sub iw).abs id' dm)

lemma principal_eq (n : ℕ) : principal n =
    (4:ℝ)^(X n)/3*(∫ t in Ioi (1/4:ℝ),profile n t) := by
  rw [ψdata.integral,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  exact (ψprofile hw n).symm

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

lemma w2_int {x l : ℝ} (hx : -1<x) (hl : 0<l) (b : ℝ) :
    IntegrableOn (W2 x l b) (Ioi 0) := by
  have ii := ((weight_int (x:=(x+1)+1) (by linarith) hl).sub
    ((weight_int (x:=x+1) (by linarith) hl).const_mul (2*b))).add
      ((weight_int hx hl).const_mul (b^2))
  apply ii.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (w2_expand x l b ht).symm

lemma moment_succ {x l : ℝ} (hx : -1<x) (hl : 0<l) :
    moment (x+1) l=moment x l*((x+1)/l) := by
  unfold moment
  rw [Real.rpow_add (by positivity : 0<(1:ℝ)/l),Real.rpow_one,
    Real.Gamma_add_one (by linarith : x+1≠0)]
  ring

lemma integral_w2 {x l : ℝ} (hx : -1<x) (hl : 0<l) (b : ℝ) :
    ∫ t in Ioi (0:ℝ), W2 x l b t = moment x l*variance x l b := by
  have i₀:=weight_int hx hl
  have i₁:=weight_int (x:=x+1) (by linarith) hl
  have i₂:=weight_int (x:=(x+1)+1) (by linarith) hl
  have isub : IntegrableOn (fun t => weight ((x+1)+1) l t-(2*b)*weight (x+1) l t) (Ioi 0) := i₂.sub (i₁.const_mul (2*b))
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => w2_expand x l b ht),
    integral_add isub (i₀.const_mul (b^2)),
    integral_sub i₂ (i₁.const_mul (2*b)),integral_const_mul,integral_const_mul,
    integral_weight hx hl,integral_weight (by linarith : -1<x+1) hl,
    integral_weight (by linarith : -1<(x+1)+1) hl,
    moment_succ (by linarith : -1<x+1) hl,moment_succ hx hl]
  unfold variance;field_simp;ring

end
end Manyama

namespace Manyama
noncomputable section
open Real Set MeasureTheory Filter OMA.S_oeis_a358560
open scoped Topology
def E (n : ℕ) := exp (intercept n)
def line (n : ℕ) (t : ℝ) := intercept n+(1-rate n)*t
def cut (n : ℕ) := (Ioi (1/4:ℝ)).indicator (profile n)
lemma Xp (n : ℕ) : 0≤X n := by unfold X;positivity
lemma hcube (n : ℕ) : h n^3=X n := by
  unfold h;rw [←rpow_mul_natCast (Xp n)];norm_num
lemma Abounds : 1≤A ∧ A≤2 := by
  exact ⟨Real.one_le_rpow (by norm_num) (by norm_num), Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)⟩
lemma vp (n : ℕ) : 0<v n := by unfold v h;positivity [Xp n,apos]
lemma rateBounds {n : ℕ} (hn : 4≤h n) : 1/2≤rate n ∧ rate n≤1 := by
  have vv : 4≤v n := by unfold v;linarith [apos]
  have pp:=vp n
  have ab:=Abounds
  have ah : A^2≤4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ab.2) (show 0≤2+A by linarith [ab.1])]
  unfold rate B
  constructor <;> field_simp [pp.ne'] <;>
    nlinarith [mul_nonneg (show 0≤3*v n-4*A by linarith [ab.2]) pp.le,
      mul_le_mul_of_nonneg_right vv apos.le,sq_nonneg A]
lemma tangent_weight (n : ℕ) (t : ℝ) :
    weight (X n-1/2) 1 t*exp (line n t)=E n*weight (X n-1/2) (rate n) t := by
  unfold weight E line
  rw [mul_assoc,←exp_add,mul_left_comm _ (t^(X n-1/2)),←exp_add];congr 2;ring

lemma tangent_bounds {n : ℕ} (hn : 4≤h n) {t : ℝ} (ht : 0≤t) :
    0 ≤ line n t-g t ∧ line n t-g t ≤ (t-v n^3)^2/v n^4 := by
  let u:=t^(1/3:ℝ)
  have up : 0≤u := Real.rpow_nonneg ht _
  have cu : u^3=t := by dsimp [u];rw [←Real.rpow_mul_natCast ht];norm_num
  let w:=v n
  have wp : 0<w := vp n
  have ww : 4≤w := by dsimp [w,v];linarith [apos]
  have ab:=Abounds
  have bp : 0≤B := by unfold B;positivity
  have bup : B≤1 := by unfold B;nlinarith [mul_nonneg (sub_nonneg.mpr ab.2) (show 0≤2+A by linarith [ab.1])]
  have aw : 2*B≤A*w := by nlinarith [mul_le_mul_of_nonneg_right ab.1 wp.le]
  have bl : 0≤A*w*(2*u+w)-B*(u+2*w) := by
    nlinarith [mul_nonneg (show 0≤2*A*w-B by linarith) up,
      mul_nonneg (show 0≤A*w-2*B by linarith) wp.le]
  have diff : line n t-g t=(u-w)^2*(A*w*(2*u+w)-B*(u+2*w))/(3*w^2) := by
    change intercept n+(1-rate n)*t-(A*u^2-B*u)=_
    unfold intercept rate;change A*w^2/3-2*B*w/3+(1-(1-2*A/(3*w)+B/(3*w^2)))*t-_=_
    rw [←cu];field_simp [wp.ne'];ring
  rw [diff]
  refine ⟨by positivity,?_⟩
  have good : 0≤(u^2+u*w+w^2)^2-(2*u+w)*w^3 := by ring_nf;positivity
  have drop : A*w*(2*u+w)-B*(u+2*w)≤3*w*(2*u+w) := by
    nlinarith [mul_nonneg (show 0≤(3-A)*w by positivity [show 0≤3-A by linarith [ab.2]]) (show 0≤2*u+w by positivity),
      mul_nonneg bp (show 0≤u+2*w by positivity)]
  change _ ≤ (t-w^3)^2/w^4
  rw [←cu,show u^3-w^3=(u-w)*(u^2+u*w+w^2) by ring,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (u-w)) (pow_nonneg wp.le 4)) (sub_nonneg.mpr drop),
    mul_nonneg (mul_nonneg (sq_nonneg (u-w)) (sq_nonneg w)) good]

lemma envelope {n : ℕ} (hn : 4≤h n) {t : ℝ} (ht : 0<t) :
    |cut n t-E n*weight (X n-1/2) (rate n) t| ≤
      (E n/v n^4)*W2 (X n-1/2) (rate n) (v n^3) t := by
  let b:=weight (X n-1/2) 1 t
  have bp : 0≤b := by dsimp [b,weight];positivity
  have ee:=exp_pos (line n t)
  let Z:= (t-v n^3)^2/v n^4
  have cmp : |cut n t-b*exp (line n t)|≤ b*exp (line n t)*Z := by
    by_cases ht' : 1/4<t
    · simp only [cut,Set.indicator_of_mem (show t∈Ioi (1/4:ℝ) from ht'),profile]
      change |b*exp (g t)-b*exp (line n t)| ≤ _
      obtain ⟨lo,hi⟩:=tangent_bounds hn ht.le
      rw [←mul_sub,abs_mul,abs_of_nonneg bp,abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (by linarith)))]
      have hs:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g t-line n t)) ee.le
      rw [←exp_add,add_sub_cancel] at hs
      dsimp [Z]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ bp
      nlinarith [mul_le_mul_of_nonneg_left hi ee.le]
    · rw [cut,Set.indicator_of_notMem (show t∉Ioi (1/4:ℝ) from ht'),zero_sub,abs_neg,abs_of_nonneg (mul_nonneg bp ee.le)]
      have vv : 4≤v n := by unfold v;linarith [apos]
      have hh : v n^2 ≤ v n^3-t := by
        nlinarith [mul_nonneg (show 0≤v n-3 by linarith) (sq_nonneg (v n)),sq_nonneg (v n-1)]
      have hz : 1≤Z := by
        apply (le_div_iff₀ (pow_pos (vp n) 4)).mpr
        nlinarith [sq_le_sq₀ (sq_nonneg (v n)) (by linarith [sq_nonneg (v n)] : 0≤v n^3-t) |>.2 hh]
      exact le_mul_of_one_le_right (mul_nonneg bp ee.le) hz
  change |cut n t- weight (X n-1/2) 1 t*exp (line n t)| ≤ weight (X n-1/2) 1 t*exp (line n t)*Z at cmp
  rw [tangent_weight] at cmp
  unfold W2;convert cmp using 1; dsimp [Z] <;>ring
end
end Manyama

namespace Manyama
noncomputable section
open Real Set MeasureTheory OMA.S_oeis_a358560

lemma cut_integral (n : ℕ) : (∫ t in Ioi (0:ℝ),cut n t) = ∫ t in Ioi (1/4:ℝ),profile n t := by
  rw [cut,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))]

lemma cut_error {n : ℕ} (hn : 4≤h n) :
    |(∫ t in Ioi (1/4:ℝ),profile n t)/tangent n-1| ≤ variance (X n-1/2) (rate n) (v n^3)/v n^4 := by
  let x:=X n-1/2
  let l:=rate n
  let b:=v n^3
  have xp : -1<x := by dsimp [x];linarith [Xp n]
  have lp : 0<l := by dsimp [l];linarith [(rateBounds hn).1]
  have tp : 0< moment x l := by unfold moment;positivity [Gamma_pos_of_pos (by linarith : 0<x+1)]
  have ep : 0<E n := exp_pos _
  have tan : tangent n=E n*moment x l := by unfold tangent E moment;dsimp [x,l];rw [show X n-1/2+1=X n+1/2 by ring];ring
  have iW:=weight_int xp lp
  have iV:=w2_int xp lp b
  have iT:=iW.const_mul (E n)
  have iB:=iV.const_mul (E n/v n^4)
  have ae : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), |cut n t-E n*weight x l t| ≤ E n/v n^4*W2 x l b t := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact envelope hn ht
  have iC : IntegrableOn (cut n) (Ioi 0) := by
    apply (iT.abs.add iB).mono'
    · unfold cut profile weight g
      apply Measurable.aestronglyMeasurable
      apply Measurable.indicator _ measurableSet_Ioi
      fun_prop
    filter_upwards [ae] with t ht
    simp only [Real.norm_eq_abs,Pi.add_apply]
    linarith [abs_sub_abs_le_abs_sub (cut n t) (E n*weight x l t)]
  have hh : |(∫ t in Ioi (0:ℝ),cut n t)-E n*moment x l|≤E n/v n^4*(moment x l*variance x l b) := by
    rw [←integral_w2 xp lp b,←integral_weight xp lp,←integral_const_mul,←integral_sub iC iT,←integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae (iC.sub iT).abs iB ae)
  rw [cut_integral] at hh
  rw [tan,show (∫ t in Ioi (1/4:ℝ),profile n t)/(E n*moment x l)-1=
    ((∫ t in Ioi (1/4:ℝ),profile n t)-E n*moment x l)/(E n*moment x l) by field_simp [(mul_pos ep tp).ne'],abs_div,abs_of_pos (mul_pos ep tp)]
  apply (div_le_iff₀ (mul_pos ep tp)).mpr
  calc
    _ ≤ _ := hh
    _ = _ := by change E n/v n^4*(moment x l*variance x l b)=variance x l b/v n^4*(E n*moment x l);ring
end
end Manyama

namespace Manyama
noncomputable section
open Real Set Filter OMA.S_oeis_a358560
open scoped Topology
lemma X_top : Tendsto X atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<3)
lemma h_top : Tendsto h atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp X_top
lemma v_top : Tendsto v atTop atTop := by
  apply tendsto_atTop_mono' atTop _ h_top
  exact Eventually.of_forall (fun n => by unfold v;linarith [apos])
lemma v_inv : Tendsto (fun n : ℕ => (v n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp v_top
lemma var_limit : Tendsto (fun n : ℕ => variance (X n-1/2) (rate n) (v n^3)/v n^4) atTop (𝓝 0) := by
  let c:=2*A/9
  let r:=fun y:ℝ => 1-2*A/3*y+B/3*y^2
  let f:=fun y:ℝ =>
    ((1-c*y)^3+(1/2)*y^3)*y/(r y)^2+
      (((3*c^2-B/3)*y+(1/2-c^3)*y^2)/(r y))^2
  have hc : ContinuousAt f 0 := by
    dsimp [f,r];fun_prop (disch:=norm_num)
  have fz : f 0=0 := by simp [f,r]
  rw [←fz]
  refine (hc.tendsto.comp v_inv).congr' ?_
  filter_upwards [h_top.eventually_ge_atTop 4] with n hn
  change f (v n)⁻¹ = _
  have pp:=(vp n).ne'
  have rr : r (v n)⁻¹=rate n := by dsimp [r];unfold rate;ring
  have rp : 0<rate n := by linarith [(rateBounds hn).1]
  have ex : X n=(v n-c)^3 := by rw [←hcube];unfold v;dsimp [c];ring
  have rprod : rate n*v n^3=v n^3-2*A/3*v n^2+B/3*v n := by unfold rate;field_simp [pp]
  have momentR : ((1-c*(v n)⁻¹)^3+(1/2)*(v n)⁻¹^3)=(X n+1/2)/v n^3 := by
    rw [ex];field_simp [pp]
  have drift : (3*c^2-B/3)*(v n)⁻¹+(1/2-c^3)*(v n)⁻¹^2 =
      ((X n+1/2)-rate n*v n^3)/v n^2 := by
    rw [ex,rprod];dsimp [c];field_simp [pp];ring
  dsimp only [f]
  rw [rr,momentR,drift]
  unfold variance
  field_simp [pp,rp.ne'];ring

lemma intercept_top : Tendsto intercept atTop atTop := by
  apply tendsto_atTop_mono' atTop _ v_top
  filter_upwards [v_top.eventually_ge_atTop (3+2*B)] with n hn
  have vp':=vp n
  unfold intercept
  nlinarith [mul_le_mul_of_nonneg_right Abounds.1 (sq_nonneg (v n)),
    mul_nonneg vp'.le (show 0≤v n-(3+2*B) by linarith)]
lemma gamma_small : Tendsto (fun n : ℕ => 4^(X n)*Gamma (X n+1/2)/mainScale n) atTop (𝓝 0) := by
  have l := ((tendsto_const_nhds (x:=3*sqrt π)).mul (tendsto_inv_atTop_zero.comp (tendsto_exp_atTop.comp intercept_top)))
  rw [mul_zero] at l
  apply squeeze_zero' _ _ l
  · filter_upwards [h_top.eventually_ge_atTop 4] with n hn
    have rp : 0<rate n := by linarith [(rateBounds hn).1]
    have gp:=Gamma_pos_of_pos (by linarith [Xp n] : 0<X n+1/2)
    unfold mainScale tangent;positivity
  filter_upwards [h_top.eventually_ge_atTop 4] with n hn
  have rp : 0<rate n := by linarith [(rateBounds hn).1]
  have gp:=Gamma_pos_of_pos (by linarith [Xp n] : 0<X n+1/2)
  have pw : 1≤(1/rate n)^(X n+1/2) := Real.one_le_rpow ((one_le_div rp).2 (rateBounds hn).2) (by linarith [Xp n])
  have ew:=exp_pos (intercept n)
  have sqp:=Real.sqrt_pos.2 Real.pi_pos
  change 4^(X n)*Gamma (X n+1/2)/mainScale n≤(3*sqrt π)*(exp (intercept n))⁻¹
  unfold mainScale tangent
  have p4 : 0<(4:ℝ)^(X n) := by positivity
  generalize (4:ℝ)^(X n) = k at p4 ⊢
  generalize Gamma (X n+1/2) = G at gp ⊢
  generalize (1/rate n)^(X n+1/2) = P at pw ⊢
  generalize exp (intercept n) = T at ew ⊢
  have pp : 0<P := by linarith
  field_simp [ew.ne',gp.ne',p4.ne',pp.ne',sqp.ne']
  exact pw

lemma exp_small : Tendsto (fun n:ℕ => (4:ℝ)^n/normal n) atTop (𝓝 0) := by
  have l:=Real.tendsto_exp_neg_atTop_nhds_zero.comp X_top
  apply squeeze_zero' _ _ l
  · filter_upwards [X_top.eventually_gt_atTop 0] with n hn
    unfold normal;positivity
  filter_upwards [X_top.eventually_ge_atTop (exp (2*log 4+2)),h_top.eventually_ge_atTop 4] with n hn hz
  have xp : 0<X n := lt_of_lt_of_le (exp_pos _) hn
  have lg : 2*log 4+2≤log (X n) := by simpa using log_le_log (exp_pos _) hn
  have good : 0≤A*(h n)^2-A^2*h n/36 := by
    have aa : 0≤36*h n-A := by linarith [Abounds.2]
    nlinarith [mul_nonneg (mul_nonneg apos.le (by linarith : 0≤h n)) aa]
  change (4:ℝ)^n/normal n≤exp (-X n)
  unfold normal
  rw [←Real.rpow_natCast (4:ℝ) n,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),Real.rpow_def_of_pos xp,
    ←exp_add,←exp_add,←exp_sub,exp_le_exp]
  have xn : (n:ℝ)=3*X n := by unfold X;ring
  rw [xn]
  nlinarith [mul_le_mul_of_nonneg_right lg xp.le]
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
    have e : ((m:ℝ)+1)/m-1=1/m := by field_simp; ring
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
  have e : (m+d)/m - 1 = d/m := by field_simp; ring
  have f : 1-((m+d)/m)⁻¹ = d/(m+d) := by rw [inv_div]; field_simp; ring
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
    have z : ((m+d+1/2)*(d/m))*m = (m+d+1/2)*d := by field_simp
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
    constructor <;> linarith [g.1,g.2,f.1,f.2,show (1:ℝ)/m ≤ 2/m by gcongr; norm_num]
  convert base.add err using 1 <;> simp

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
    convert hl using 2
  calc
    _ ≤ z^3 * ((|c|/z)^4/(1-|c|/z)) := mul_le_mul_of_nonneg_left hbound (pow_nonneg hp.le _)
    _ ≤ 2*|c|^4/z := by
      have hden : 0 < 1-|c|/z := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hden]
      have hterm : 0 ≤ |c|^4 / z := by positivity
      calc
        z ^ 3 * (|c| / z) ^ 4 = |c|^4 / z := by field_simp
        _ ≤ 2*|c|^4/z*(1-|c|/z) := by
          calc
            _ ≤ (|c|^4/z)*(2*(1-|c|/z)) := le_mul_of_one_le_right hterm (by linarith)
            _ = _ := by ring

open OMA.S_oeis_a358560

noncomputable def scaledLog (z : ℝ) := 2*log (1+(2*A/9)/z) -
  log (1+(-5*A/18)/z) - log (1+(A/18)/z)

lemma scaledLog_zero : Tendsto scaledLog atTop (𝓝 0) := by
  have lim (c : ℝ) : Tendsto (fun z : ℝ => log (1+c/z)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add (constDiv c)).log (show (1:ℝ)+0 ≠ 0 by norm_num))
  unfold scaledLog
  simpa using ((((lim (2*A/9)).const_mul 2).sub (lim (-5*A/18))).sub (lim (A/18)))

lemma A_cube : A^3=2 := by
  unfold A
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma tangentLogLimit :
    Tendsto (fun z : ℝ => A*(z+2*A/9)^2/3-2*B*(z+2*A/9)/3 +
      (z^3+1/2)*scaledLog z - A*z^2 + A^2*z/36)
      atTop (𝓝 (-1/81)) := by
  have hlim := (((((logError_tendsto (2*A/9)).const_mul 2).sub (logError_tendsto (-5*A/18))).sub
    (logError_tendsto (A/18))).add (scaledLog_zero.const_mul (1/2))).add_const (-1/81)
  simp only [mul_zero,sub_zero,zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp [logError,scaledLog,B]
  field_simp
  ring_nf
  rw [A_cube]
  ring

end Manyama

namespace Manyama
open Real Filter OMA.S_oeis_a358560
open scoped Topology

private lemma Xlim : Tendsto X atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<3)

private lemma zlim : Tendsto h atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Xlim

private lemma shiftGamma :
    Tendsto (fun x : ℝ => log (Gamma (x+1/2))-x*log x+x) atTop (𝓝 (log (sqrt (2*Real.pi)))) := by
  have sh : Tendsto (fun x : ℝ => x+(-1/2)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with x hx
    linarith
  have l := ((gammaCorr_tendsto.comp sh).add (tendsto_mul_log_one_add_div_atTop (-1/2))).add_const (1/2)
  rw [show log (sqrt (2*Real.pi))+(-1/2)+1/2=log (sqrt (2*Real.pi)) by ring] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have xp : 0 < x := by linarith
  have hp : 0 < 1+(-1/2:ℝ)/x := by
    have : -(1:ℝ)<(-1/2:ℝ)/x := (lt_div_iff₀ xp).2 (by linarith)
    linarith
  have hx' : x + (-1/2) = x*(1+(-1/2)/x) := by field_simp
  change gammaCorr (x+(-1/2)) + x*log (1+(-1/2)/x) + 1/2 = _
  unfold gammaCorr stirCore
  rw [show x+(-1/2)+1=x+1/2 by ring,show x+(-1/2)+1/2=x by ring,hx',log_mul xp.ne' hp.ne']
  field_simp
  ring

lemma scalar : Tendsto (fun n : ℕ => mainScale n / normal n) atTop (𝓝 constant) := by
  let cen := fun z : ℝ => A*(z+2*A/9)^2/3-2*B*(z+2*A/9)/3 +
        (z^3+1/2)*scaledLog z - A*z^2 + A^2*z/36
  have limit := (Real.continuous_exp.continuousAt.tendsto.comp
    ((shiftGamma.comp Xlim).add (tangentLogLimit.comp zlim))).div_const (3*sqrt Real.pi)
  rw [exp_add, exp_log (by positivity),sqrt_mul (by norm_num)] at limit
  have eqC : sqrt 2*sqrt Real.pi*exp (-1/81)/(3*sqrt Real.pi)=constant := by
    unfold constant
    field_simp
  rw [eqC] at limit
  apply limit.congr'
  filter_upwards [zlim.eventually_gt_atTop (A+2),eventually_gt_atTop 0] with n hz hn
  have ap : 0<A := by unfold A; positivity
  have xp : 0<X n := by unfold X; positivity
  have zp : 0<h n := by linarith
  have vp : 0<v n := by unfold v; linarith
  have zcube : h n^3=X n := by
    unfold h
    rw [←rpow_mul_natCast xp.le]
    norm_num
  let z := h n
  let t := 1+(2*A/9)/z
  let b := 1+(-5*A/18)/z
  let c := 1+(A/18)/z
  have zz : 0<z := zp
  have tp : 0<t := by dsimp [t]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have bp : 0<b := by
    have : -(1:ℝ)<(-5*A/18)/z := (lt_div_iff₀ zz).2 (by dsimp [z];linarith)
    dsimp [b];linarith
  have rf : rate n = (b*c)/(t*t) := by
    apply (eq_div_iff (mul_pos tp tp).ne').2
    unfold rate B v
    dsimp [t,b,c,z]
    field_simp [zp.ne',show h n + 2*A/9 ≠ 0 by linarith]
    ring
  have rp : 0<rate n := rf ▸ div_pos (mul_pos bp cp) (mul_pos tp tp)
  have lr : log (1/rate n)=scaledLog (h n) := by
    rw [rf,one_div,log_inv,log_div (mul_pos bp cp).ne' (mul_pos tp tp).ne',
      log_mul bp.ne' cp.ne', log_mul tp.ne' tp.ne']
    change _ = 2*log t-log b-log c
    ring
  have gp : 0 < Gamma (X n+1/2) := Gamma_pos_of_pos (by linarith)
  have tanp : 0<tangent n := by unfold tangent; positivity
  have mp : 0 < mainScale n := by unfold mainScale; positivity
  have np : 0<normal n := by unfold normal; positivity
  apply Real.log_injOn_pos
  · change 0<exp _ / (3*sqrt Real.pi)
    positivity
  · change 0 < mainScale n/normal n
    positivity
  change log (exp (log (Gamma (X n+1/2))-X n*log (X n)+X n + cen (h n))/(3*sqrt Real.pi)) =
    log (mainScale n/normal n)
  rw [log_div (exp_pos _).ne' (by positivity),log_exp,log_div mp.ne' np.ne']
  unfold mainScale normal tangent
  rw [log_div (by positivity) (by positivity)]
  repeat' rw [log_mul (by positivity) (by positivity)]
  repeat' rw [log_exp]
  repeat' rw [log_rpow (by positivity)]
  rw [lr]
  dsimp [cen,intercept,v]
  rw [zcube]
  ring
end Manyama

namespace Manyama
noncomputable section
open OMA.S_oeis_a358560 Set Real Filter MeasureTheory
open scoped Topology
lemma result : Statement := by
  let i := fun n : ℕ => ∫ t in Ioi (1/4:ℝ),profile n t
  have limitI : Tendsto (fun n:ℕ => i n/tangent n) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ var_limit
    filter_upwards [h_top.eventually_ge_atTop 4] with n hn
    exact cut_error hn
  have pat {n : ℕ} (hn : 4≤h n) : 0<tangent n ∧ 0< mainScale n ∧ 0<normal n := by
    have rp : 0<rate n := by linarith [(rateBounds hn).1]
    have gp:=Gamma_pos_of_pos (by linarith [Xp n] : 0<X n+1/2)
    have tp : 0<tangent n := by unfold tangent;positivity
    have xp : 0<X n := by rw [←hcube];positivity [show 0<h n by linarith]
    exact ⟨tp,by unfold mainScale;positivity,by unfold normal;positivity⟩
  have pLim : Tendsto (fun n : ℕ => principal n/(sqrt π*normal n)) atTop (𝓝 constant) := by
    have lim:=limitI.mul scalar
    rw [one_mul] at lim
    apply lim.congr'
    filter_upwards [h_top.eventually_ge_atTop 4] with n hn
    change i n/tangent n*(mainScale n/normal n)=_
    rw [principal_eq];unfold mainScale;dsimp [i]
    field_simp [(pat hn).1.ne']
  have sz := ((exp_small.const_mul 2).add ((gamma_small.mul scalar).const_mul (3/sqrt π)))
  rw [mul_zero,zero_mul,mul_zero,add_zero] at sz
  have eLim : Tendsto (fun n:ℕ => a n/normal n-principal n/(sqrt π*normal n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ sz
    filter_upwards [h_top.eventually_ge_atTop 4] with n hn
    obtain ⟨tp,mp,np⟩:=pat hn
    have sp:=sqrt_pos.2 Real.pi_pos
    change |a n/normal n-principal n/(sqrt π*normal n)| ≤
      2*((4:ℝ)^n/normal n)+(3/sqrt π)*(4^(X n)*Gamma (X n+1/2)/mainScale n*(mainScale n/normal n))
    rw [show a n/normal n-principal n/(sqrt π*normal n)=(sqrt π*a n-principal n)/(sqrt π*normal n) by field_simp,
      abs_div,abs_of_pos (mul_pos sp np)]
    apply (div_le_iff₀ (mul_pos sp np)).mpr
    calc
      _ ≤ _ := raw_principal_error n
      _ = _ := by field_simp [np.ne',mp.ne',sp.ne']
  have goal:=eLim.add pLim
  rw [zero_add] at goal
  exact goal.congr (fun n => sub_add_cancel _ _)
end
end Manyama

theorem OMA.solution : type_of% @OMA.S_oeis_a358560.main := Manyama.result
