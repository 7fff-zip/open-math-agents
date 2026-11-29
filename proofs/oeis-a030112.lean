import OMAStatements.S_oeis_a030112
import Mathlib

/- Cloitre’s conjecture for the k-plate matrix. Ian Bruce obtained its general spectrum in 1986. -/


namespace OMA.S_oeis_a030112.Glass
open Real

noncomputable def v (k j : ℕ) : ℝ := sin ((2*(j:ℝ)+2)*halfAngle k)
noncomputable def edge {k} (i j : Fin k) : ℝ := if k ≤ i.val+j.val+1 then 1 else 0

noncomputable def mass (k : ℕ) : ℝ := ∑ j : Fin k, (v k j.val)^2
noncomputable def weight (k : ℕ) : ℝ := ∑ j : Fin k, v k j.val

theorem half_pos (k : ℕ) : 0 < halfAngle k := by unfold halfAngle; positivity
theorem end_eq (k : ℕ) : (2*(k:ℝ)+1)*halfAngle k = π/2 := by
  unfold halfAngle; field_simp

private theorem sin_step (x : ℝ) (j : ℕ) :
    2*sin x*sin ((2*(j:ℝ)+2)*x) =
      cos ((2*(j:ℝ)+1)*x) - cos ((2*((j+1:ℕ):ℝ)+1)*x) := by
  rw [show (2*(j:ℝ)+1)*x = (2*(j:ℝ)+2)*x-x by ring,
    show (2*((j+1:ℕ):ℝ)+1)*x = (2*(j:ℝ)+2)*x+x by push_cast; ring,
    cos_sub,cos_add]
  ring

private theorem cos_step (x : ℝ) (j : ℕ) :
    2*sin (2*x)*cos ((4*(j:ℝ)+4)*x) =
      sin ((4*((j+1:ℕ):ℝ)+2)*x) - sin ((4*(j:ℝ)+2)*x) := by
  rw [show (4*(j:ℝ)+2)*x = (4*(j:ℝ)+4)*x-2*x by ring,
      show (4*((j+1:ℕ):ℝ)+2)*x = (4*(j:ℝ)+4)*x+2*x by push_cast; ring,
      sin_sub,sin_add]; ring

private theorem tail_tel (f : ℕ → ℝ) (s k : ℕ) :
    (∑ j ∈ Finset.range k, if s ≤ j then f j - f (j+1) else 0) =
      if s ≤ k then f s-f k else 0 := by
  induction k with
  | zero => by_cases h : s=0 <;> simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : s ≤ k
    · simp only [if_pos h,if_pos (show s≤k+1 by omega)]; ring
    · by_cases h1 : s≤k+1
      · have he : s=k+1 := by omega
        subst s; simp
      · simp only [if_neg h,if_neg h1,zero_add]

private theorem tail_sin (k s : ℕ) (hs : s≤k) :
    (2*sin (halfAngle k)) * (∑ j ∈ Finset.range k, if s≤j then v k j else 0) =
      cos ((2*(s:ℝ)+1)*halfAngle k) := by
  rw [Finset.mul_sum]
  trans (∑ j ∈ Finset.range k, if s ≤ j then
      cos ((2*(j:ℝ)+1)*halfAngle k)-cos ((2*((j+1:ℕ):ℝ)+1)*halfAngle k) else 0)
  · apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all [v,sin_step]
  · rw [tail_tel (fun j : ℕ => cos ((2*(j:ℝ)+1)*halfAngle k)),if_pos hs,end_eq,cos_pi_div_two,sub_zero]

theorem eigen {k} (i : Fin k) :
    (∑ j : Fin k, edge i j * v k j.val) = rate k * v k i.val := by
  let s := k-1-i.val
  have hc (j : ℕ) : k ≤ i.val+j+1 ↔ s≤j := by dsimp [s]; omega
  have he : (∑ j : Fin k, edge i j*v k j.val) =
      ∑ j ∈ Finset.range k, if s≤j then v k j else 0 := by
    simp only [edge,hc,ite_mul,one_mul,zero_mul]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => if s≤j then v k j else 0) k
  have hs := tail_sin k s (by dsimp [s]; omega)
  have he' : (2*(s:ℝ)+1)*halfAngle k =
      π/2 - (2*(i.val:ℝ)+2)*halfAngle k := by
    have hint : (s:ℝ) = k-1-(i.val:ℝ) := by
      have hib := i.isLt
      dsimp [s]
      rw [Nat.cast_sub (by omega : i.val ≤ k-1),Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    rw [hint,←end_eq k]; ring
  rw [he',cos_pi_div_two_sub] at hs
  rw [he]
  change _ = (2*sin (halfAngle k))⁻¹ * sin ((2*(i.val:ℝ)+2)*halfAngle k)
  have hsin : 0 < sin (halfAngle k) := by
    apply sin_pos_of_pos_of_lt_pi (half_pos k)
    have h := end_eq k
    nlinarith [half_pos k,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (half_pos k).le,pi_pos]
  rw [←hs,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem coord_pos {k} (j : Fin k) : 0 < v k j.val := by
  apply sin_pos_of_pos_of_lt_pi
  · positivity [half_pos k]
  · have hh : ((j.val:ℝ)+1) ≤ k := by exact_mod_cast j.isLt
    have hz := mul_nonneg (sub_nonneg.mpr hh) (half_pos k).le
    nlinarith [end_eq k,pi_pos,half_pos k]

theorem coord_lt {k} (i j : Fin k) (h : i<j) : v k i.val < v k j.val := by
  apply sin_lt_sin_of_lt_of_le_pi_div_two
  · have hh := half_pos k
    have hprod : 0 ≤ (2*(i.val:ℝ)+2)*halfAngle k := by positivity
    linarith [pi_pos]
  · have hh : ((j.val:ℝ)+1) ≤ k := by exact_mod_cast j.isLt
    have hz := mul_nonneg (sub_nonneg.mpr hh) (half_pos k).le
    nlinarith [end_eq k,half_pos k]
  · have hh : (i.val:ℝ)<j.val := by exact_mod_cast h
    exact mul_lt_mul_of_pos_right (by linarith) (half_pos k)

theorem edge_symm {k} (i j : Fin k) : edge i j = edge j i := by simp [edge,add_comm i.val j.val]
theorem edge_nonneg {k} (i j : Fin k) : 0 ≤ edge i j := by unfold edge; split <;> norm_num

theorem last_eq {k} (hk : 0<k) : v k (k-1) = cos (halfAngle k) := by
  unfold v
  rw [show (2*((k-1:ℕ):ℝ)+2)*halfAngle k = π/2-halfAngle k by
    have hc : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by exact_mod_cast Nat.cast_sub (R:=ℝ) hk
    rw [hc,←end_eq k]; ring, sin_pi_div_two_sub]

theorem weight_eq (k : ℕ) : 2*sin (halfAngle k)*weight k = cos (halfAngle k) := by
  unfold weight; rw [Fin.sum_univ_eq_sum_range (v k)]
  simpa using tail_sin k 0 (Nat.zero_le k)

theorem mass_eq (k : ℕ) (hk : 0<k) : mass k=(2*(k:ℝ)+1)/4 := by
  let x := halfAngle k
  have h2 : 0 < sin (2*x) := by
    apply sin_pos_of_pos_of_lt_pi
    · dsimp [x]; positivity [half_pos k]
    · dsimp [x]
      have hK : (1:ℝ)≤k := by exact_mod_cast hk
      nlinarith [end_eq k,half_pos k,mul_nonneg (sub_nonneg.mpr hK) (half_pos k).le,pi_pos]
  have tel := tail_tel (fun j : ℕ => -sin ((4*(j:ℝ)+2)*x)) 0 k
  simp only [Nat.zero_le,ite_true,Nat.cast_zero,mul_zero,zero_add,neg_sub_neg] at tel
  rw [show (4*(k:ℝ)+2)*x=π by dsimp [x]; nlinarith [end_eq k],sin_pi] at tel
  have hcos : 2*sin (2*x)*(∑ j ∈ Finset.range k, cos ((4*(j:ℝ)+4)*x)) = -sin (2*x) := by
    rw [Finset.mul_sum]
    simp_rw [cos_step]
    linarith
  have hc : (∑ j ∈ Finset.range k, cos ((4*(j:ℝ)+4)*x)) = -(1/2:ℝ) := by
    apply (mul_left_cancel₀ (a:=2*sin (2*x)) (by positivity))
    linarith
  have ht (j : ℕ) : (v k j)^2 = (1-cos ((4*(j:ℝ)+4)*x))/2 := by
    unfold v
    rw [show (4*(j:ℝ)+4)*x=2*((2*(j:ℝ)+2)*halfAngle k) by dsimp [x]; ring,cos_two_mul]
    nlinarith [sin_sq_add_cos_sq ((2*(j:ℝ)+2)*halfAngle k)]
  unfold mass
  rw [Fin.sum_univ_eq_sum_range fun j => (v k j)^2]
  simp_rw [ht]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,hc]
  simp; ring

end OMA.S_oeis_a030112.Glass
namespace CloitreMixing
open Filter Topology

private theorem oscillation {ι : Type*} [Fintype ι] (ℓ : ι)
    (P : ι → ι → ℝ) (a : ℝ) (hp : ∀ i j, 0 ≤ P i j) (ha : ∀ i, a≤P i ℓ)
    (hr : ∀ i, ∑ j, P i j=1) (Y : ι → ℝ) (D : ℝ) (hD : ∀ i j, |Y i-Y j| ≤ D) (i j : ι) :
    |(∑ s, P i s*Y s)-(∑ s, P j s*Y s)| ≤ (1-a)*D := by
  classical
  letI : Nonempty ι := ⟨ℓ⟩
  obtain ⟨m,hm⟩ := Finite.exists_min Y
  let R := fun i s => P i s - if s=ℓ then a else 0
  have nonneg (i s) : 0 ≤ R i s := by
    by_cases h : s=ℓ <;> simp [R,h,hp,ha]
  have mass (i) : ∑ s, R i s = 1-a := by
    simp [R,Finset.sum_sub_distrib,hr]
  let Z := fun i => ∑ s, R i s*(Y s-Y m)
  have bounds (i) : 0≤Z i ∧ Z i≤(1-a)*D := by
    constructor
    · exact Finset.sum_nonneg (fun s _ => mul_nonneg (nonneg i s) (sub_nonneg.mpr (hm s)))
    · rw [←mass i,Finset.sum_mul]
      exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hD s m)) (nonneg i s))
  have relation (i) : (∑ s, P i s*Y s) = a*Y ℓ+(1-a)*Y m+Z i := by
    have hR : (∑ s, R i s*Y s) = (∑ s, P i s*Y s)-a*Y ℓ := by
      simp only [R,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hZ : Z i = (∑ s, R i s*Y s)-(1-a)*Y m := by
      simp only [Z,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mass]
    linarith
  rw [relation,relation,abs_le]
  have hi := bounds i; have hj := bounds j; constructor <;> linarith

theorem limit {ι : Type*} [Fintype ι] (ℓ : ι) (P : ι → ι → ℝ) (a : ℝ) (ha0 : 0<a) (ha1 : a≤1)
    (hp : ∀ i j,0≤P i j) (ha : ∀ i,a≤P i ℓ) (hr : ∀ i,∑ j,P i j=1)
    (Y : ℕ → ι → ℝ) (evol : ∀ n i,Y (n+1) i=∑ j,P i j*Y n j)
    (w : ι → ℝ) (hw : ∀ i, 0≤w i) (hm : ∑ j,w j = 1) (C : ℝ)
    (conserved : ∀ n, ∑ j,w j*Y n j = C) (i : ι) : Tendsto (fun n => Y n i) atTop (𝓝 C) := by
  classical
  let S := ∑ j, |Y 0 j|
  have bound (n) (j k : ι) : |Y n j-Y n k| ≤ (2*S)*(1-a)^n := by
    induction n generalizing j k with
    | zero =>
      simp only [pow_zero,mul_one]
      have hb (s) : |Y 0 s| ≤ S := Finset.single_le_sum (fun t _ => abs_nonneg (Y 0 t)) (Finset.mem_univ s)
      have h := abs_sub (Y 0 j) (Y 0 k)
      linarith [hb j,hb k]
    | succ n ih =>
      rw [evol,evol]
      calc
        _ ≤ _ := oscillation ℓ P a hp ha hr (Y n) _ ih j k
        _ = _ := by ring
  have avg (n) : |Y n i-C| ≤ (2*S)*(1-a)^n := by
    rw [←conserved n]
    calc
      _ = |∑ j,w j*(Y n i-Y n j)| := by
        rw [Finset.sum_congr rfl (fun j _ => mul_sub (w j) (Y n i) (Y n j)),Finset.sum_sub_distrib,←Finset.sum_mul,hm,one_mul]
      _ ≤ ∑ j,|w j*(Y n i-Y n j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j,w j*((2*S)*(1-a)^n) := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul,abs_of_nonneg (hw j)]; exact mul_le_mul_of_nonneg_left (bound n i j) (hw j))
      _ = _ := by rw [←Finset.sum_mul,hm,one_mul]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0≤1-a) (by linarith : 1-a<1)).const_mul (2*S)
  simpa only [mul_zero,Real.norm_eq_abs] using
    squeeze_zero (fun n => abs_nonneg (Y n i-C)) avg (by simpa only [mul_zero] using hz)

end CloitreMixing

namespace OMA.S_oeis_a030112.Glass
open Real Filter Topology

private theorem rate_pos (k : ℕ) : 0 < rate k := by
  have hx := half_pos k
  have hx' : halfAngle k < π := by
    have h := end_eq k
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) hx.le,pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi hx hx'
  unfold rate; positivity

noncomputable def walk {k} (n : ℕ) (i : Fin k) : ℝ := component k n i
private theorem walk0 {k} (i : Fin k) : walk 0 i=1 := by
  simp [walk,component,Matrix.one_apply]
private theorem walk_succ {k} (n : ℕ) (i : Fin k) :
    walk (n+1) i = ∑ j,edge i j*walk n j := by
  unfold walk component
  simp only [pow_succ,Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,mul_comm]
  congr 1
  simp only [plate,edge,add_comm j.val i.val]
  split <;> norm_num

theorem last_bound {k} (hk : 0<k) (i : Fin k) :
    v k i.val ≤ v k (k-1) := by
  let l : Fin k := ⟨k-1,by omega⟩
  by_cases hi : i=l
  · subst i; exact le_rfl
  · have hh : i<l := by
      change i.val<k-1
      have ne : i.val ≠ k-1 := fun he => hi (Fin.ext he)
      omega
    exact (coord_lt i l hh).le

private theorem rate_one {k} (hk : 0<k) : 1≤rate k := by
  let l : Fin k := ⟨k-1,by omega⟩
  have h : (∑ j : Fin k, edge l j*v k j.val) ≥ v k l.val := by
    have h1 : edge l l=1 := by
      unfold edge; dsimp [l]; rw [if_pos (by omega)]
    simpa only [h1,one_mul] using Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin k))) =>
      mul_nonneg (edge_nonneg l j) (coord_pos j).le) (Finset.mem_univ l)
  rw [eigen] at h
  have hz := coord_pos l
  by_contra hh
  have := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hz
  linarith

noncomputable def prob {k} (i j : Fin k) : ℝ := edge i j * v k j.val / (rate k * v k i.val)
noncomputable def piW {k} (i : Fin k) : ℝ := (v k i.val)^2 / mass k
noncomputable def normalized {k} (n : ℕ) (i : Fin k) : ℝ := walk n i / ((rate k)^n * v k i.val)

theorem numeric_convergence (k : ℕ) (hk : 0<k) :
    Tendsto (fun n : ℕ => (glass k n:ℝ)/(rate k)^n) atTop
      (𝓝 ((weight k/mass k)*v k (k-1))) := by
  classical
  let l : Fin k := ⟨k-1,by omega⟩
  have hr := rate_pos k
  have hm : 0 < mass k := by rw [mass_eq _ hk]; positivity
  have hp (i j : Fin k) : 0 ≤ prob i j := by
    unfold prob; exact div_nonneg (mul_nonneg (edge_nonneg i j) (coord_pos j).le)
      (mul_pos hr (coord_pos i)).le
  have hδ (i : Fin k) : (rate k)⁻¹ ≤ prob i l := by
    have he : edge i l=1 := by unfold edge; dsimp [l]; rw [if_pos (by omega)]
    rw [prob,he,one_mul,le_div_iff₀ (mul_pos hr (coord_pos i)),←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
    exact last_bound hk i
  have hrow (i : Fin k) : ∑ j, prob i j=1 := by
    simp only [prob,←Finset.sum_div,eigen]
    exact div_self (mul_pos hr (coord_pos i)).ne'
  have hw (i : Fin k) : 0≤piW i := div_nonneg (sq_nonneg _) hm.le
  have hw1 : ∑ i : Fin k, piW i=1 := by
    simp only [piW,←Finset.sum_div]; exact div_self hm.ne'
  have law (n : ℕ) (i : Fin k) : normalized (n+1) i = ∑ j, prob i j * normalized n j := by
    have he (j : Fin k) : prob i j * normalized n j = edge i j * walk n j / ((rate k)^(n+1)*v k i.val) := by
      unfold normalized prob
      field_simp [hr.ne',(coord_pos i).ne',(coord_pos j).ne',pow_succ]; ring
    rw [normalized,walk_succ,Finset.sum_congr rfl (fun j _ => he j),Finset.sum_div]
  have invariant (j : Fin k) : (∑ i, piW i*prob i j) = piW j := by
    have he (i : Fin k) : piW i*prob i j = (edge j i*v k i.val)*(v k j.val/(mass k*rate k)) := by
      unfold piW prob
      rw [edge_symm i j]
      field_simp [hm.ne',hr.ne',(coord_pos i).ne']
    rw [Finset.sum_congr rfl (fun i _ => he i),←Finset.sum_mul,eigen,piW]
    field_simp [hm.ne',hr.ne']
  have hc (n : ℕ) : ∑ i : Fin k, piW i * normalized n i = weight k / mass k := by
    induction n with
    | zero =>
      have ht (i : Fin k) : piW i*normalized 0 i = v k i.val/mass k := by
        unfold piW normalized
        rw [walk0,pow_zero,one_mul]; field_simp [hm.ne',(coord_pos i).ne']
      rw [Finset.sum_congr rfl (fun i _ => ht i),←Finset.sum_div,weight]
    | succ n ih =>
      simp_rw [law n,Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simpa only [←Finset.sum_mul,invariant] using ih
  have ht := CloitreMixing.limit l (@prob k) (rate k)⁻¹ (inv_pos.mpr hr)
    ((inv_le_one₀ hr).mpr (rate_one hk)) hp hδ hrow (@normalized k) law (@piW k) hw hw1 _ hc l
  have hmul := ht.mul_const (v k l.val)
  apply hmul.congr'
  filter_upwards with n
  simp only [glass,dif_pos hk,normalized,walk,l]
  have hl' : v k (k-1) ≠ 0 := (coord_pos l).ne'
  field_simp [hr.ne',hl']

end OMA.S_oeis_a030112.Glass

namespace OMA.S_oeis_a030112.Glass
open Real Filter Topology

private lemma sin_angle (k : ℕ) : 0 < sin (halfAngle k) := by
  apply sin_pos_of_pos_of_lt_pi (half_pos k)
  nlinarith [end_eq k,half_pos k,pi_pos,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (half_pos k).le]

private lemma lead_eq {k : ℕ} (hk : 0<k) : weight k/mass k * v k (k-1) = leading k := by
  let s := sin (halfAngle k)
  let c := cos (halfAngle k)
  have hs : 0<s := sin_angle k
  have hM : (2*(k:ℝ)+1) ≠ 0 := by positivity
  have hw : 2*s*weight k=c := weight_eq k
  have hn : s^2+c^2=1 := sin_sq_add_cos_sq _
  rw [mass_eq _ hk,last_eq hk]
  change weight k/((2*(k:ℝ)+1)/4)*c = (4*(2*s)⁻¹-((2*s)⁻¹)⁻¹)/(2*(k:ℝ)+1)
  rw [inv_inv]
  field_simp [hs.ne',hM]
  nlinarith [congrArg (fun x : ℝ => x*c) hw]

theorem lower {k : ℕ} (hk : 2≤k) : 1<leading k := by
  have hp : 0<k := by omega
  let l : Fin k := ⟨k-1,by omega⟩
  let i : Fin k := ⟨0,by omega⟩
  have hi : i<l := by change 0<k-1; omega
  have hh : mass k < ∑ j : Fin k, v k j.val*v k l.val := by
    unfold mass
    apply Finset.sum_lt_sum
    · intro j _
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (last_bound hp j) (coord_pos j).le
    · refine ⟨i,Finset.mem_univ _,?_⟩
      rw [pow_two]; exact mul_lt_mul_of_pos_left (coord_lt _ _ hi) (coord_pos i)
  rw [←Finset.sum_mul] at hh
  have hm : 0 < mass k := by rw [mass_eq _ hp]; positivity
  rw [←lead_eq hp,div_mul_eq_mul_div,lt_div_iff₀ hm,one_mul]
  exact hh

theorem upper {k : ℕ} (hk : 2≤k) : leading k<2 := by
  let x := halfAngle k
  have he : x < π/2 := by
    have hK : (2:ℝ)≤k := by exact_mod_cast hk
    nlinarith [end_eq k,half_pos k,mul_pos (show (0:ℝ)<k by linarith) (half_pos k)]
  have hs := mul_lt_sin (half_pos k) he
  have hM : 0 < (2*(k:ℝ)+1) := by positivity
  have hex : 2/π*x=1/(2*(k:ℝ)+1) := by dsimp [x,halfAngle]; field_simp
  rw [hex] at hs
  have H : 1 < (2*(k:ℝ)+1)*sin x := by
    change 1/(2*(k:ℝ)+1)<sin x at hs
    simpa [mul_comm] using (div_lt_iff₀ hM).mp hs
  have sinp : 0<sin x := sin_angle k
  change (4*(2*sin x)⁻¹-((2*sin x)⁻¹)⁻¹)/(2*(k:ℝ)+1)<2
  rw [inv_inv,div_lt_iff₀ hM]
  have hh : 4*(2*sin x)⁻¹ < 2*(2*(k:ℝ)+1) := by
    rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem rate_formula (k : ℕ) : rate k = (1/2)/cos (k*π/(2*(k:ℝ)+1)) := by
  have he : k*π/(2*(k:ℝ)+1) = π/2-halfAngle k := by unfold halfAngle; field_simp; ring
  rw [he,cos_pi_div_two_sub]
  unfold rate
  field_simp [(sin_angle k).ne']

theorem limit_formula (k : ℕ) (hk : 2≤k) :
    Tendsto (fun n : ℕ => (glass k n:ℝ)/(rate k)^n) atTop (𝓝 (leading k)) := by
  rw [←lead_eq (show 0<k by omega)]
  exact numeric_convergence k (by omega)

end OMA.S_oeis_a030112.Glass

namespace OMA.S_oeis_a030112.Glass
open Real

theorem isolate_neg (k : ℕ) (u : ℝ) (hu : u < -(1/2 : ℝ)) :
    (4*u-u⁻¹)/(2*(k:ℝ)+1) < 0 := by
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hp : 0 < -u := by linarith
  have h1 : 1 < 4*(-u)*(-u) := by nlinarith [mul_pos (show 0< -u-1/2 by linarith) (show 0< -u+1/2 by linarith)]
  have h2 : 1/(-u)<4*(-u) := (div_lt_iff₀ hp).mpr h1
  rw [one_div,inv_neg] at h2
  linarith

theorem isolate_pos (k : ℕ) (hk : 2≤k) (u : ℝ) (hu : 0<u)
    (h : 2*sin (3*halfAngle k) ≤ u⁻¹) : (4*u-u⁻¹)/(2*(k:ℝ)+1) < 2/3 := by
  have hz := half_pos k
  have hM : 0<2*(k:ℝ)+1 := by positivity
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  have h3 : 3*halfAngle k < π/2 := by
    rw [←end_eq k]; apply mul_lt_mul_of_pos_right _ hz; linarith
  have hm := mul_lt_sin (show 0<3*halfAngle k by positivity) h3
  have he : 2/π*(3*halfAngle k)=3/(2*(k:ℝ)+1) := by unfold halfAngle; field_simp
  rw [he] at hm
  have hi : 6/(2*(k:ℝ)+1) < 1/u := by
    rw [one_div,show (6:ℝ)/(2*k+1) = 2*(3/(2*k+1)) by ring]
    linarith
  have hq := (div_lt_div_iff₀ hM hu).mp hi
  rw [div_lt_iff₀ hM]
  nlinarith [inv_pos.mpr hu]

private lemma half_grid (k a : ℕ) (hk : 2≤k) (ha : 2*a ≤ 2*k+1) :
    |cos (2*π*a/(2*(k:ℝ)+1))| = sin (halfAngle k) ∨
      sin (3*halfAngle k) ≤ |cos (2*π*a/(2*(k:ℝ)+1))| := by
  let N := 2*k+1
  let x := halfAngle k
  have hx : 0 < x := half_pos k
  have endx : (N:ℝ)*x=π/2 := by simpa [N,x] using end_eq k
  have hθ : 2*π*a/(2*(k:ℝ)+1)=(4*a:ℝ)*x := by dsimp [x,halfAngle]; field_simp; ring
  rw [hθ]
  have margin (b : ℕ) (hb : b≤N) (ho : b=1 ∨ 3≤b) (hc : |cos ((4*a:ℝ)*x)| = sin ((b:ℝ)*x)) :
      |cos ((4*a:ℝ)*x)|=sin x ∨ sin (3*x)≤|cos ((4*a:ℝ)*x)| := by
    rw [hc]
    rcases ho with rfl|hb3
    · simp
    · right
      apply sin_le_sin_of_le_of_le_pi_div_two
      · linarith [pi_pos]
      · rw [←endx]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hx.le
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb3) hx.le
  have posSin (b : ℕ) (hb : b≤N) : 0 ≤ sin ((b:ℝ)*x) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have h := mul_le_mul_of_nonneg_right (show (b:ℝ)≤N by exact_mod_cast hb) hx.le
    linarith [pi_pos]
  by_cases h : 4*a≤N
  · let b := N-4*a
    have hb : b≤N := by dsimp [b]; omega
    have ho : b=1 ∨ 3≤b := by dsimp [b,N] at *; omega
    apply margin b hb ho
    have hz : (b:ℝ)=(N:ℝ)-4*a := by dsimp [b]; rw [Nat.cast_sub h]; push_cast; rfl
    have he : (4*a:ℝ)*x=π/2-b*x := by rw [hz,←endx]; ring
    rw [he,cos_pi_div_two_sub,abs_of_nonneg (posSin b hb)]
  · let b := 4*a-N
    have hb : b≤N := by dsimp [b,N] at *; omega
    have ho : b=1 ∨ 3≤b := by dsimp [b,N] at *; omega
    apply margin b hb ho
    have hz : (b:ℝ)=4*a-(N:ℝ) := by
      dsimp [b]; rw [Nat.cast_sub (by omega : N≤4*a)]; push_cast; rfl
    have he : (4*a:ℝ)*x=π/2-(-(b*x)) := by rw [hz,←endx]; ring
    rw [he,cos_pi_div_two_sub,sin_neg,abs_neg,abs_of_nonneg (posSin b hb)]

theorem grid_gap (k a : ℕ) (hk : 2≤k) (ha : a<2*k+1) :
    |cos (2*π*a/(2*(k:ℝ)+1))| = sin (halfAngle k) ∨
      sin (3*halfAngle k) ≤ |cos (2*π*a/(2*(k:ℝ)+1))| := by
  by_cases h : 2*a≤2*k+1
  · exact half_grid k a hk h
  · let b := 2*k+1-a
    have hc := half_grid k b hk (by dsimp [b]; omega)
    have hb : (b:ℝ)=(2*(k:ℝ)+1)-a := by
      dsimp [b]; rw [Nat.cast_sub ha.le]; push_cast; rfl
    have he : 2*π*(b:ℝ)/(2*(k:ℝ)+1) = 2*π - 2*π*a/(2*(k:ℝ)+1) := by
      rw [hb]; field_simp
    rw [he,cos_two_pi_sub] at hc
    exact hc

end OMA.S_oeis_a030112.Glass

open Polynomial IntermediateField
open scoped IntermediateField ComplexConjugate

namespace CloitreDegree

private theorem trace_branches {u v q : ℂ} (hu : u≠0) (hv : v≠0)
    (hb : ‖u+u⁻¹‖<2) (hvnorm : ‖v‖=1)
    (h₁ : (u+u⁻¹)^2+q*(u+u⁻¹)=4)
    (h₂ : (v+v⁻¹)^2+q*(v+v⁻¹)=4) : v=u ∨ v=u⁻¹ := by
  let a := u+u⁻¹
  let b := v+v⁻¹
  have hprod : (b-a)*(b*a+4)=0 := by
    dsimp [a,b]
    linear_combination (u+u⁻¹)*h₂-(v+v⁻¹)*h₁
  have hb' : ‖b‖ ≤ 2 := by
    calc ‖b‖ ≤ ‖v‖+‖v⁻¹‖ := norm_add_le _ _
         _ = 2 := by rw [norm_inv,hvnorm]; norm_num
  have hsame : b=a := by
    rcases mul_eq_zero.mp hprod with h|h
    · exact sub_eq_zero.mp h
    · have he : b*a=(-4:ℂ) := by linear_combination h
      have hn := congrArg norm he
      rw [norm_mul] at hn
      norm_num at hn
      have := mul_le_mul_of_nonneg_right hb' (norm_nonneg a)
      change ‖a‖ < 2 at hb
      nlinarith
  change v+v⁻¹=u+u⁻¹ at hsame
  have hz : (v-u)*(v-u⁻¹)=0 := by
    field_simp [hu,hv] at hsame ⊢
    linear_combination hsame
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Rational scalar multiples of a real generator preserve the real-cyclotomic
degree for the specific quadratic relation defining Cloitre's coefficient. -/
theorem algebraic_degree {N : ℕ} (hN : 2<N) {u : ℂ} (hp : IsPrimitiveRoot u N)
    {z : ℝ} {c : ℚ} (hc : c≠0) (hb : ‖u+u⁻¹‖<2)
    (hrel : (u+u⁻¹)^2+(c:ℂ)*(z:ℂ)*(u+u⁻¹)=4) :
    IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree=N.totient/2 := by
  classical
  let E := ℚ⟮u⟯
  let t : E := ⟨u,mem_adjoin_simple_self ℚ u⟩
  have ht : IsIntegral ℚ u := by
    have hh : IsIntegral ℚ (u^N) := by rw [hp.pow_eq_one]; exact isIntegral_one
    exact hh.of_pow (by omega : 0<N)
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional ht
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have htrace : u+u⁻¹ ≠ 0 := by intro h; rw [h] at hrel; norm_num at hrel
  have hu : u≠0 := hp.ne_zero (by omega)
  let y : E := (4-(t+t⁻¹)^2)/((c:E)*(t+t⁻¹))
  have hy : (y:ℂ) = (z:ℂ) := by
    change (4-(u+u⁻¹)^2)/((c:ℂ)*(u+u⁻¹))=(z:ℂ)
    apply (div_eq_iff (mul_ne_zero hcC htrace)).2
    linear_combination -hrel
  let K := ℚ⟮y⟯
  letI : Algebra K ℂ := (E.val.toRingHom.comp K.val.toRingHom).toAlgebra
  letI : FiniteDimensional K E := FiniteDimensional.right ℚ K E
  have fixes (f : E →ₐ[K] ℂ) : f y = (z:ℂ) := by
    let y₀ : K := ⟨y,mem_adjoin_simple_self ℚ y⟩
    exact (f.commutes y₀).trans hy
  have relE : (t+t⁻¹)^2+(c:E)*y*(t+t⁻¹)=4 := by
    apply E.val.injective
    simp only [map_add,map_pow,map_inv₀,map_mul,map_ofNat,map_ratCast]
    change (u+u⁻¹)^2+(c:ℂ)*(y:ℂ)*(u+u⁻¹)=4
    rwa [hy]
  have alternatives (f : E →ₐ[K] ℂ) : f t=u ∨ f t=u⁻¹ := by
    have hpow : (f t)^N=1 := by
      rw [←map_pow, ←map_one f]; congr 1; exact Subtype.ext hp.pow_eq_one
    have hpn : 0<N := by omega
    have hvnorm := Complex.norm_eq_one_of_pow_eq_one hpow hpn.ne'
    apply trace_branches hu (by intro h; rw [h,norm_zero] at hvnorm; norm_num at hvnorm) hb hvnorm hrel
    simpa only [map_add,map_pow,map_inv₀,map_mul,map_ofNat,map_ratCast,fixes] using congrArg f relE
  have unique_hom {f g : E →ₐ[K] ℂ} (hfg : f t=g t) : f=g := by
    have hh : f.toRingHom.toRatAlgHom=g.toRingHom.toRatAlgHom := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro x hx
      obtain rfl : x=u := Set.mem_singleton_iff.mp hx
      exact hfg
    ext v
    exact DFunLike.congr_fun hh v
  have upper : Module.finrank K E ≤ 2 := by
    rw [←AlgHom.card K E ℂ]
    let fn (f : E →ₐ[K] ℂ) : Bool := decide (f t=u)
    have hinj : Function.Injective fn := by
      intro f g h
      apply unique_hom
      change decide (f t=u)=decide (g t=u) at h
      have iff := decide_eq_decide.mp h
      by_cases hf : f t=u
      · exact hf.trans (iff.mp hf).symm
      · exact ((alternatives f).resolve_left hf).trans ((alternatives g).resolve_left (fun h => hf (iff.mpr h))).symm
    exact (Fintype.card_le_of_injective fn hinj).trans_eq Fintype.card_bool
  have realK (b : K) : conj ((b:E):ℂ)=((b:E):ℂ) := by
    obtain ⟨b,hbK⟩ := b
    induction hbK using IntermediateField.adjoin_induction with
    | mem a ha => obtain rfl : a=y := Set.mem_singleton_iff.mp ha; simp [hy]
    | algebraMap a => simp
    | add a b ha hb ia ib => simpa using congrArg₂ (·+·) ia ib
    | mul a b ha hb ia ib => simpa using congrArg₂ (·*·) ia ib
    | inv a ha ia => simpa using congrArg Inv.inv ia
  have notOne : Module.finrank K E ≠ 1 := by
    intro hh
    obtain ⟨b,hb'⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hh).surjective t
    have hr := realK b
    change (b:E)=t at hb'
    rw [hb'] at hr
    change conj u=u at hr
    have hinv : u⁻¹=u := (Complex.inv_eq_conj (hp.norm'_eq_one (by omega))).trans hr
    have h2 : u^2=1 := by calc
      u^2 = u*u⁻¹ := by rw [pow_two,hinv]
      _ = 1 := mul_inv_cancel₀ hu
    have hd := hp.dvd_of_pow_eq_one 2 h2
    exact (by omega : ¬ N≤2) (Nat.le_of_dvd (by decide) hd)
  have deg2 : Module.finrank K E=2 := by have := Module.finrank_pos (R:=K) (M:=E); omega
  have hpos : 0<N := by omega
  letI : NeZero (N:ℚ) := ⟨by exact_mod_cast hpos.ne'⟩
  have hE : Module.finrank ℚ E=N.totient := by
    rw [IntermediateField.adjoin.finrank ht,←hp.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat hpos),natDegree_cyclotomic]
  have hE' := Module.finrank_mul_finrank ℚ K E
  rw [deg2,hE] at hE'
  have hi := IsIntegral.of_finite ℚ y
  have hmin : minpoly ℚ z=minpoly ℚ y := by
    let ι := IsScalarTower.toAlgHom ℚ ℝ ℂ
    calc minpoly ℚ z = minpoly ℚ (ι z) := (minpoly.algHom_eq ι ι.injective z).symm
         _ = minpoly ℚ (E.val y) := congrArg (minpoly ℚ) hy.symm
         _ = minpoly ℚ y := minpoly.algHom_eq E.val E.val.injective y
  have hzI : IsIntegral ℚ z := minpoly.ne_zero_iff.mp (hmin ▸ minpoly.ne_zero hi)
  refine ⟨hzI.isAlgebraic,?_⟩
  rw [hmin,←IntermediateField.adjoin.finrank hi]
  change Module.finrank ℚ K = N.totient/2
  omega

end CloitreDegree

open OMA.S_oeis_a030112
open scoped ComplexConjugate
namespace CloitreDegree

theorem datum (k : ℕ) (hk : 2≤k) : ∃ u : ℂ, IsPrimitiveRoot u (2*k+1) ∧
    u+u⁻¹=((2*((-1:ℝ)^k*Real.sin (halfAngle k)):ℝ):ℂ) := by
  let N := 2*k+1
  let a : ℝ := k*Real.pi/(2*(k:ℝ)+1)+(k:ℝ)*Real.pi
  let u := Complex.exp ((a:ℂ)*Complex.I)
  have hN : 2<N := by dsimp [N]; omega
  have hK : IsCoprime ((k:ℤ)*(k+1)) (N:ℤ) := by
    refine ⟨-4,(N:ℤ),?_⟩
    dsimp [N]; push_cast; ring
  have hp : IsPrimitiveRoot u N := by
    have hh := Complex.isPrimitiveRoot_exp_of_isCoprime ((k:ℤ)*(k+1)) N (by omega) hK
    have harg : (a:ℂ)*Complex.I=2*Real.pi*Complex.I*((((k:ℤ)*(k+1):ℤ):ℂ)/(N:ℂ)) := by
      have hr : a=(2*Real.pi)*((k:ℝ)*(k+1)/(2*k+1)) := by
        dsimp [a]
        field_simp [show (2*(k:ℝ)+1) ≠ 0 by positivity]
        <;> ring
      rw [hr]
      dsimp [N]
      push_cast
      ring
    change IsPrimitiveRoot (Complex.exp ((a:ℂ)*Complex.I)) N
    rwa [harg]
  have hang : k*Real.pi/(2*(k:ℝ)+1)=Real.pi/2-halfAngle k := by
    unfold halfAngle
    field_simp; ring
  have htrace : u+u⁻¹ = ((2*((-1:ℝ)^k*Real.sin (halfAngle k)):ℝ):ℂ) := by
    rw [Complex.inv_eq_conj (hp.norm'_eq_one (by omega)),Complex.add_conj]
    simp only [u,Complex.exp_ofReal_mul_I_re,a,Real.cos_add_nat_mul_pi,hang,Real.cos_pi_div_two_sub]
  exact ⟨u,hp,htrace⟩

theorem degree (k : ℕ) (hk : 2≤k) :
    IsAlgebraic ℚ (leading k) ∧ (minpoly ℚ (leading k)).natDegree=(2*k+1).totient/2 := by
  obtain ⟨u,hp,htrace⟩ := datum k hk
  let c := ((2*(k:ℚ)+1)*(-1)^k : ℚ)
  have hc : c≠0 := by dsimp [c]; apply mul_ne_zero (by positivity); exact pow_ne_zero _ (by norm_num)
  have hN : 2<2*k+1 := by omega
  have hpos := Glass.half_pos k
  have hsmall : halfAngle k < Real.pi/2 := by
    have hh := Glass.end_eq k
    have hk' : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
    nlinarith [mul_pos hk' hpos]
  have hsin : 0<Real.sin (halfAngle k) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  have hs1 : Real.sin (halfAngle k)<1 := by
    calc Real.sin (halfAngle k) < Real.sin (Real.pi/2) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hsmall
         _ = 1 := Real.sin_pi_div_two
  apply algebraic_degree hN hp hc
  · rw [htrace,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg_one_pow,abs_of_pos hsin]
    norm_num; linarith
  · rw [htrace]
    norm_cast
    dsimp [c,leading,rate]
    push_cast
    rcases neg_one_pow_eq_or ℝ k with hs|hs <;> rw [hs] <;> field_simp [ne_of_gt hsin] <;> ring
end CloitreDegree
open Polynomial IntermediateField
open scoped IntermediateField ComplexConjugate

namespace OMA.S_oeis_a030112.Glass

private theorem conjugate_trace (k : ℕ) (hk : 2≤k) (u : ℂ) (hp : IsPrimitiveRoot u (2*k+1))
    (ht : u+u⁻¹=((2*((-1:ℝ)^k*Real.sin (halfAngle k)):ℝ):ℂ))
    (z : ℝ) (hz : aeval z (minpoly ℚ (leading k))=0) :
    ∃ a : ℕ, a<2*k+1 ∧
      let r := 2*Real.cos (2*Real.pi*a/(2*(k:ℝ)+1))
      r^2+((2*(k:ℝ)+1)*(-1)^k)*z*r=4 := by
  classical
  let N := 2*k+1
  have hN : 0<N := by dsimp [N]; omega
  let E := ℚ⟮u⟯
  let t : E := ⟨u,mem_adjoin_simple_self ℚ u⟩
  let c := ((2*(k:ℚ)+1)*(-1)^k : ℚ)
  let y : E := (4-(t+t⁻¹)^2)/((c:E)*(t+t⁻¹))
  have hsin : 0 < Real.sin (halfAngle k) := by
    apply Real.sin_pos_of_pos_of_lt_pi (half_pos k)
    nlinarith [half_pos k,end_eq k,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (half_pos k).le,Real.pi_pos]
  have hcR : (c:ℂ)=(((2*(k:ℝ)+1)*(-1)^k:ℝ):ℂ) := by dsimp [c]; push_cast; rfl
  have hy : (y:ℂ)=((leading k:ℝ):ℂ) := by
    change (4-(u+u⁻¹)^2)/((c:ℂ)*(u+u⁻¹))=_
    rw [ht,hcR]
    have hyR : (4-(2*((-1:ℝ)^k*Real.sin (halfAngle k)))^2)/
        (((2*(k:ℝ)+1)*(-1)^k)*(2*((-1)^k*Real.sin (halfAngle k)))) = leading k := by
      unfold leading rate
      rcases neg_one_pow_eq_or ℝ k with h|h <;> rw [h] <;> field_simp [hsin.ne'] <;> ring
    exact_mod_cast hyR
  have hmin : minpoly ℚ y = minpoly ℚ (leading k) := by
    let ι := IsScalarTower.toAlgHom ℚ ℝ ℂ
    calc minpoly ℚ y = minpoly ℚ (E.val y) := (minpoly.algHom_eq E.val E.val.injective y).symm
         _ = minpoly ℚ (ι (leading k)) := congrArg (minpoly ℚ) hy
         _ = minpoly ℚ (leading k) := minpoly.algHom_eq ι ι.injective _
  have hroot : aeval (z:ℂ) (minpoly ℚ y) = 0 := by
    rw [hmin]
    let ι := IsScalarTower.toAlgHom ℚ ℝ ℂ
    change aeval (ι z) _ = 0
    rw [aeval_algHom_apply, hz, map_zero]
  have hint : IsIntegral ℚ u := by
    have hh : IsIntegral ℚ (u^N) := by rw [hp.pow_eq_one]; exact isIntegral_one
    exact hh.of_pow hN
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨f,hf⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x : E => ⟨IsIntegral.of_finite ℚ x,IsAlgClosed.splits _⟩) hroot
  let w := f t
  have hw : w^N=1 := by
    change (f t)^N=1
    rw [←map_pow,←map_one f]; congr 1; exact Subtype.ext hp.pow_eq_one
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a,ha,hw'⟩ := (Complex.isPrimitiveRoot_exp N hN.ne').eq_pow_of_pow_eq_one hw
  let A := 2*Real.pi*a/(2*(k:ℝ)+1)
  have htr : w+w⁻¹ = ((2*Real.cos A : ℝ):ℂ) := by
    rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hw hN.ne'),Complex.add_conj]
    rw [←hw',←Complex.exp_nat_mul]
    have hex : (a:ℂ)*(2*Real.pi*Complex.I/(N:ℂ))=(A:ℂ)*Complex.I := by
      dsimp [N,A]; push_cast; ring
    rw [hex,Complex.exp_ofReal_mul_I_re]
  have hE : (t+t⁻¹)^2+(c:E)*y*(t+t⁻¹)=4 := by
    have hc : (c:E)≠0 := by
      have hq : c≠0 := mul_ne_zero (by dsimp; positivity) (pow_ne_zero _ (by norm_num))
      exact_mod_cast hq
    have ht' : t+t⁻¹≠0 := by
      intro h
      have h' : u+u⁻¹=0 := congrArg E.val h
      rw [ht] at h'
      exact (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin.ne'))) h'
    let d := t+t⁻¹
    change d^2+(c:E)*((4-d^2)/((c:E)*d))*d=4
    calc
      _ = d^2+((4-d^2)/((c:E)*d))*((c:E)*d) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (mul_ne_zero hc ht')]; ring
  have hrel := congrArg f hE
  simp only [map_add,map_pow,map_inv₀,map_mul,map_ofNat,map_ratCast,hf] at hrel
  change (w+w⁻¹)^2+(c:ℂ)*(z:ℂ)*(w+w⁻¹)=4 at hrel
  rw [htr,hcR] at hrel
  refine ⟨a,ha,?_⟩
  change (2*Real.cos A)^2+((2*(k:ℝ)+1)*(-1)^k)*z*(2*Real.cos A)=4
  exact_mod_cast hrel

theorem unique_of_data (k : ℕ) (hk : 2≤k) (u : ℂ) (hp : IsPrimitiveRoot u (2*k+1))
    (ht : u+u⁻¹=((2*((-1:ℝ)^k*Real.sin (halfAngle k)):ℝ):ℂ))
    (z : ℝ) (hz : aeval z (minpoly ℚ (leading k))=0) (h1 : 1<z) : z=leading k := by
  obtain ⟨a,ha,hr⟩ := conjugate_trace k hk u hp ht z hz
  let x := halfAngle k
  let A := 2*Real.pi*a/(2*(k:ℝ)+1)
  let q := (-1:ℝ)^k*(2*Real.cos A)
  let m := 2*(k:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hrel : q^2 + m*z*q=4 := by
    change (2*Real.cos A)^2 + (m*(-1)^k)*z*(2*Real.cos A)=4 at hr
    dsimp only [q]; rcases neg_one_pow_eq_or ℝ k with hs|hs <;> simp only [hs] at hr ⊢ <;> linear_combination hr
  have hq : q≠0 := by intro h; simp [h] at hrel
  have hza : z=(4*q⁻¹-q)/m := by field_simp [hq,hm.ne']; linear_combination hrel
  have hab : |q|=2*|Real.cos A| := by dsimp [q]; rw [abs_mul,abs_neg_one_pow,one_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hq2 : |q| ≤ 2 := by rw [hab]; nlinarith [Real.abs_cos_le_one A]
  have hqpos : 0<q := by
    by_contra h
    have hs : q<0 := lt_of_le_of_ne (not_lt.mp h) hq
    have hu : m*z*q<0 := mul_neg_of_pos_of_neg (mul_pos hm (by linarith)) hs
    have hlow := (abs_le.mp hq2).1
    nlinarith [mul_nonneg (show 0 ≤ q+2 by linarith) (show 0 ≤ 2-q by linarith)]
  have hpq : q=2*|Real.cos A| := (abs_of_pos hqpos).symm.trans hab
  rcases grid_gap k a hk ha with he|he
  · change |Real.cos A|=Real.sin x at he
    rw [he] at hpq
    rw [hza,hpq]; change _ = (4*(2*Real.sin x)⁻¹-((2*Real.sin x)⁻¹)⁻¹)/m
    rw [inv_inv]
  · change Real.sin (3*x) ≤ |Real.cos A| at he
    have hbound : 2*Real.sin (3*x) ≤ (q⁻¹)⁻¹ := by rw [inv_inv,hpq]; linarith
    have hsmall := isolate_pos k hk q⁻¹ (inv_pos.mpr hqpos) hbound
    rw [inv_inv] at hsmall
    change (4*q⁻¹-q)/m < 2/3 at hsmall
    linarith

end OMA.S_oeis_a030112.Glass

theorem OMA.solution : type_of% @OMA.S_oeis_a030112.main := by
  intro k hk
  obtain ⟨u,hp,ht⟩ := CloitreDegree.datum k hk
  obtain ⟨ha,hd⟩ := CloitreDegree.degree k hk
  exact ⟨OMA.S_oeis_a030112.Glass.limit_formula k hk, OMA.S_oeis_a030112.Glass.rate_formula k,
    OMA.S_oeis_a030112.Glass.lower hk, OMA.S_oeis_a030112.Glass.upper hk, ha, hd,
    fun z hz hr => OMA.S_oeis_a030112.Glass.unique_of_data k hk u hp ht z hr hz⟩
