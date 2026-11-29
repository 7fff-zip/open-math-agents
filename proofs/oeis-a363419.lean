import OMAStatements.S_oeis_a363419

-- Problem: oeis-a363419
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a363419.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A363419

open PowerSeries Finset

def H (M u : ℕ) : ℕ := (M - 1 + u).choose u

private noncomputable def rowSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  expand 2 (by decide) (PowerSeries.mk 1) * PowerSeries.mk 1

private theorem rowSeries_eq :
    (((1 : ℚ⟦X⟧) - X) * (1 - X ^ 2))⁻¹ = rowSeries ℚ := by
  apply (inv_eq_iff_mul_eq_one (by simp)).2
  have h := mk_one_mul_one_sub_eq_one ℚ
  have h₂ := congrArg (expand 2 (by decide) (R := ℚ)) h
  simp only [map_mul, map_sub, map_one, expand_X] at h₂
  calc
    _ = (expand 2 (by decide) (PowerSeries.mk 1 : ℚ⟦X⟧) * (1 - X ^ 2)) *
        (PowerSeries.mk 1 * (1 - X)) := by unfold rowSeries; ring
    _ = 1 := by rw [h, h₂, one_mul]

private theorem rowSeries_map :
    map (Int.castRingHom ℚ) (rowSeries ℤ) = rowSeries ℚ := by
  have h : map (Int.castRingHom ℚ) (PowerSeries.mk 1) = (PowerSeries.mk 1 : ℚ⟦X⟧) := by
    ext i
    simp [coeff_map]
  simp only [rowSeries, map_mul, map_expand, h]

private theorem mk_one_pow_coeff (M u : ℕ) (hM : 0 < M) :
    coeff u ((PowerSeries.mk 1 : ℚ⟦X⟧) ^ M) = H M u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [mk_one_pow_eq_mk_choose_add, coeff_mk]
  simp only [H]
  exact_mod_cast Nat.choose_symm_add

theorem row_convolution (n K : ℕ) (hn : 0 < n) (hK : 0 < K) :
    (n : ℚ) * OMA.S_oeis_a363419.T n K =
      ((∑ j ∈ range (K / 2 + 1), H (n*K) j * H (n*K) (K-2*j) : ℕ) : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM := Nat.mul_pos hn hK
  rw [OMA.S_oeis_a363419.T, rowSeries_eq, ← mul_assoc, mul_one_div_cancel hn', one_mul]
  rw [rowSeries, mul_pow, ← map_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, mk_one_pow_coeff _ _ hM, ite_mul, zero_mul,
    Nat.cast_sum, Nat.cast_mul, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => 2*j)
  · intro j hj
    simp only [mem_filter, mem_range, Nat.succ_eq_add_one] at *
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro j hj k hk h
    omega
  · intro k hk
    obtain ⟨hk', j, rfl⟩ := mem_filter.mp hk
    exact ⟨j, mem_range.mpr (by have := mem_range.mp hk'; omega), rfl⟩
  · intro j hj
    simp

theorem row_integral (n K : ℕ) (hn : 0 < n) (hK : 0 < K) :
    ∃ z : ℤ, OMA.S_oeis_a363419.T n K = (z : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  let A := rowSeries ℤ
  let z := coeff k (A ^ (n*(k+1)-1) * derivative ℤ A)
  have hp := congrArg (coeff k) (derivative_pow A (n * (k+1)))
  rw [coeff_derivative, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hp
  change coeff (k+1) (A^(n*(k+1))) * ((k:ℤ)+1) = ((n*(k+1):ℕ):ℤ) * z at hp
  have h : coeff (k+1) (A^(n*(k+1))) = (n:ℤ)*z := by
    apply mul_right_cancel₀ (show (k:ℤ)+1 ≠ 0 by positivity)
    push_cast at hp
    linear_combination hp
  have hcast : coeff (k+1) (rowSeries ℚ ^ (n*(k+1))) = (n:ℚ)*(z:ℚ) := by
    rw [← rowSeries_map, ← map_pow, coeff_map]
    change ((coeff (k+1) (A^(n*(k+1))) : ℤ) : ℚ) = _
    exact_mod_cast h
  refine ⟨z, ?_⟩
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [OMA.S_oeis_a363419.T, rowSeries_eq, hcast]
  field_simp

end A363419

namespace A363419

open Finset

def scGood (p e : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ ((p : ℚ)⁻¹)^e

def scF (p i : ℕ) : ℚ := if p ∣ i then 0 else ((i : ℚ)⁻¹)^2

def scH (p L : ℕ) : ℚ := ∑ i ∈ range L, scF p (i+1)

def scQ (p : ℕ) (X : ℚ) (L : ℕ) : ℚ :=
  ∏ i ∈ range L, if p ∣ i+1 then 1 else (1 + X / ((i+1 : ℕ) : ℚ))

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem scZero (e : ℕ) : scGood p e 0 := by
  unfold scGood
  rw [padicNorm.zero]
  positivity

theorem scAdd {e : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p e b) :
    scGood p e (a+b) := padicNorm.nonarchimedean.trans (max_le ha hb)

theorem scSub {e : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p e b) :
    scGood p e (a-b) := padicNorm.sub.trans (max_le ha hb)

theorem scMul {e f : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p f b) :
    scGood p (e+f) (a*b) := by
  unfold scGood at *
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

theorem scMulInt {e : ℕ} {a : ℚ} (ha : scGood p e a) (b : ℤ) :
    scGood p e ((b : ℚ)*a) := by
  have hb : scGood p 0 b := by simpa [scGood] using (padicNorm.of_int (p := p) b)
  simpa using scMul hb ha

theorem scOfInt {e : ℕ} {z : ℤ} : scGood p e z ↔ (p : ℤ)^e ∣ z := by
  simpa [scGood, zpow_neg, inv_pow] using (padicNorm.dvd_iff_norm_le (p := p) (n := e) (z := z)).symm

theorem scNat {e i : ℕ} (h : p^e ∣ i) : scGood p e i := by
  apply (scOfInt (z := (i : ℤ))).mpr
  exact_mod_cast h

theorem scWeak {e f : ℕ} {x : ℚ} (h : scGood p e x) (hf : f ≤ e) : scGood p f x := by
  apply le_trans h
  apply pow_le_pow_of_le_one (by positivity) _ hf
  rw [inv_le_one₀ (by exact_mod_cast hp.out.pos)]
  exact_mod_cast hp.out.one_le

theorem scSum {α : Type*} {s : Finset α} {u : α → ℚ} {e : ℕ}
    (h : ∀ i ∈ s, scGood p e (u i)) : scGood p e (∑ i ∈ s, u i) :=
  padicNorm.sum_le' h (by positivity)

theorem scF_zeroGood (i : ℕ) : scGood p 0 (scF p i) := by
  by_cases hi : p ∣ i
  · simpa [scF, hi] using (scZero 0 (p := p))
  · have h := (padicNorm.nat_eq_one_iff (p := p) i).mpr hi
    simp only [scGood, scF, if_neg hi, inv_eq_one_div, pow_two, padicNorm.div,
      padicNorm.mul, padicNorm.one, h, div_one, one_mul, pow_zero, le_refl]

theorem scF_congr {e a b : ℕ} (he : 0<e) (h : a ≡ b [MOD p^e]) :
    scGood p e (scF p a - scF p b) := by
  have hd := h.dvd_iff (dvd_pow_self p he.ne')
  by_cases ha : p ∣ a
  · simpa [scF, ha, hd.mp ha] using (scZero e (p := p))
  have hb := mt hd.mpr ha
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (fun hz : a=0 => ha (by simp [hz]))
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun hz : b=0 => hb (by simp [hz]))
  have hj : scGood p e (((b:ℤ)-(a:ℤ) : ℤ) : ℚ) := by
    apply scOfInt.mpr
    simpa using h.dvd
  push_cast at hj
  have hsum : scGood p 0 ((b:ℚ)+a) := by
    simpa [scGood] using (padicNorm.of_nat (p := p) (b+a))
  have hnum : scGood p e (((b:ℚ)-a)*(b+a)) := by simpa using scMul hj hsum
  have da := (padicNorm.nat_eq_one_iff (p := p) a).mpr ha
  have db := (padicNorm.nat_eq_one_iff (p := p) b).mpr hb
  rw [scF, scF, if_neg ha, if_neg hb]
  rw [show ((a : ℚ)⁻¹)^2 - ((b : ℚ)⁻¹)^2 =
    (((b:ℚ)-a)*(b+a)) / ((a:ℚ)*a*b*b) by field_simp; ring]
  simpa only [scGood, padicNorm.div, padicNorm.mul, da, db, mul_one, div_one] using hnum

theorem scF_double (h5 : 5≤p) (i : ℕ) : 4 * scF p (2*i) = scF p i := by
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  by_cases h : p ∣ i
  · simp [scF, h, dvd_mul_of_dvd_right h 2]
  · have hh : ¬p ∣ 2*i := fun hd => (hp.out.dvd_mul.mp hd).elim h2 h
    simp only [scF, if_neg h, if_neg hh, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
    ring_nf

/-- Multiplication by two permutes residue classes and scales inverse squares by one fourth. -/
theorem scH_block {e : ℕ} (h5 : 5 ≤ p) (he : 0<e) :
    scGood p e (∑ i ∈ range (p^e), scF p i) := by
  let q := p^e
  let : NeZero q := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f := fun x : ZMod q => scF p x.val
  have h2 : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp.out he).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let u := h2.unit
  have hu : (u : ZMod q) = 2 := h2.unit_spec
  have hpair (x : ZMod q) : scGood p e (4*f (u.mulLeft x)-f x) := by
    have hc : (u.mulLeft x).val ≡ 2*x.val [MOD p^e] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val]
      change (u : ZMod q)*x = _
      rw [hu, Nat.cast_ofNat]
    have h := scMulInt (scF_congr he hc) 4
    change scGood p e (4 * (scF p (u.mulLeft x).val - scF p (2*x.val))) at h
    simpa only [mul_sub, scF_double h5] using h
  have hall := scSum (s := univ) (fun i _ => hpair i)
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp] at hall
  rw [show (4:ℚ)*(∑ x, f x)-(∑ x, f x) = 3*(∑ x, f x) by ring] at hall
  have h3 : padicNorm p 3 = 1 :=
    (padicNorm.nat_eq_one_iff (p := p) 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hh : scGood p e (∑ x, f x) := by simpa only [scGood, padicNorm.mul, h3, one_mul] using hall
  let v : Fin q ≃ ZMod q :=
    { toFun := fun i => (i.val : ZMod q)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  change scGood p e (∑ i ∈ range q, scF p i)
  rw [← Fin.sum_univ_eq_sum_range, ← v.sum_comp f] at *
  simpa [v, f, Nat.mod_eq_of_lt, Fin.isLt] using hh

theorem scH_good {e L : ℕ} (h5 : 5 ≤ p) (hd : p^e ∣ L) :
    scGood p e (scH p L) := by
  rcases eq_or_ne e 0 with rfl | he
  · exact scSum fun i _ => scF_zeroGood (i+1)
  have he' : 0 < e := Nat.pos_of_ne_zero he
  obtain ⟨m,rfl⟩ := hd
  have base := scH_block h5 he'
  have full (m : ℕ) : scGood p e (∑ i ∈ range (p^e*m), scF p i) := by
    induction m with
    | zero => simpa using scZero e (p := p)
    | succ m hm =>
      rw [Nat.mul_succ, sum_range_add]
      apply scAdd hm
      have hsum := scSum (s := range (p^e)) (fun i _ => scF_congr (p := p) he'
        (show p^e*m+i ≡ i [MOD p^e] by simp [Nat.ModEq]))
      rw [sum_sub_distrib] at hsum
      convert scAdd hsum base using 1
      all_goals ring
  have hpL : p ∣ p^e*m := dvd_mul_of_dvd_left (dvd_pow_self p he) m
  have shift := sum_range_succ' (scF p) (p^e*m)
  rw [sum_range_succ] at shift
  simp only [show scF p (p^e*m) = 0 by simp [scF, hpL],
    show scF p 0 = 0 by simp [scF], add_zero] at shift
  unfold scH
  rw [← shift]
  exact full m


def scU (p i : ℕ) : ℚ := if p ∣ i then 0 else (i : ℚ)⁻¹

theorem scU_zeroGood (i : ℕ) : scGood p 0 (scU p i) := by
  by_cases hi : p ∣ i
  · simpa [scU, hi] using scZero 0 (p := p)
  · have h := (padicNorm.nat_eq_one_iff (p := p) i).mpr hi
    simp only [scGood, scU, if_neg hi, inv_eq_one_div, padicNorm.div, padicNorm.one, h,
      div_one, pow_zero, le_refl]

omit hp in
theorem scU_sq (i : ℕ) : (scU p i)^2 = scF p i := by
  by_cases h : p ∣ i <;> simp [scU, scF, h]

omit hp in
theorem scQ_expand (X : ℚ) (L : ℕ) :
    scQ p X L = ∏ i ∈ range L, (1+X*scU p (i+1)) := by
  apply prod_congr rfl
  intro i hi
  by_cases h : p ∣ i+1 <;> simp [scU, h, div_eq_mul_inv]

theorem scProdFst {A : ℚ} {d m : ℕ} (hA : scGood p d A)
    (f : ℕ → ℚ) (hf : ∀ i < m, scGood p 0 (f i)) :
    scGood p d ((∏ i ∈ range m, (1+A*f i))-1) := by
  induction m with
  | zero => simpa using scZero d (p := p)
  | succ m ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    let P := ∏ i ∈ range m, (1+A*f i)
    change scGood p d (P-1) at hprev
    have hone : scGood p 0 1 := by simp only [scGood, padicNorm.one, pow_zero, le_refl]
    have hP0 := scAdd (scWeak hprev (Nat.zero_le _)) hone
    rw [sub_add_cancel] at hP0
    have hAf : scGood p d (A*f m) := by simpa using scMul hA (hf m (by omega))
    have ht : scGood p d ((A*f m)*P) := by simpa using scMul hAf hP0
    rw [prod_range_succ]
    change scGood p d (P*(1+A*f m)-1)
    convert scAdd hprev ht using 1
    all_goals ring

theorem scProdSnd {A : ℚ} {d m : ℕ} (hA : scGood p d A)
    (f : ℕ → ℚ) (hf : ∀ i < m, scGood p 0 (f i)) :
    scGood p (d+d) (((∏ i ∈ range m, (1+A*f i))-1) - A*(∑ i ∈ range m, f i)) := by
  induction m with
  | zero => simpa using scZero (d+d) (p := p)
  | succ m ih =>
    have hprefix := fun i (hi : i < m) => hf i (by omega)
    have herr := ih hprefix
    have hprev := scProdFst hA f hprefix
    have hAf : scGood p d (A*f m) := by simpa using scMul hA (hf m (by omega))
    have htot := scAdd herr (scMul hprev hAf)
    rw [prod_range_succ, sum_range_succ]
    convert htot using 1
    all_goals ring

omit hp in
theorem scU_pair {L i : ℕ} (hL : p ∣ L) (hi : i ≤ L) :
    scU p i + scU p (L-i) = (L:ℚ)*scU p i*scU p (L-i) := by
  have hd : p ∣ L-i ↔ p ∣ i := by
    constructor
    · intro h
      have ht := Nat.dvd_sub hL h
      rwa [Nat.sub_sub_self hi] at ht
    · exact Nat.dvd_sub hL
  by_cases h : p ∣ i
  · simp [scU, h, hd.mpr h]
  have h' := mt hd.mp h
  have ha : (i:ℚ) ≠ 0 := by exact_mod_cast (fun hz : i=0 => h (by simp [hz]))
  have hb : ((L-i : ℕ):ℚ) ≠ 0 := by exact_mod_cast (fun hz : L-i=0 => h' (by simp [hz]))
  simp only [scU, if_neg h, if_neg h']
  field_simp
  push_cast [Nat.cast_sub hi]
  ring

omit hp in
/-- Reflect unit indices in the endpoint before expanding the product. -/
theorem scReflection {L : ℕ} (hL : p ∣ L) (X : ℚ) :
    (scQ p X L)^2 = ∏ i ∈ range L,
      (1+X*((L:ℚ)+X)*(scU p (i+1)*scU p (L-(i+1)))) := by
  cases L with
  | zero => simp [scQ]
  | succ l =>
    rw [scQ_expand, prod_range_succ, prod_range_succ]
    simp only [show scU p (l+1) = 0 by simp [scU, hL], mul_zero, add_zero,
      zero_mul, mul_one]
    let f := fun i : ℕ => 1+X*scU p (i+1)
    have hrev : (∏ i ∈ range l, f i) = ∏ i ∈ range l, f (l-1-i) :=
      (prod_range_reflect f l).symm
    change (∏ i ∈ range l, f i)^2 = _
    rw [pow_two]
    conv_lhs => rhs; rw [hrev]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hidx : l-1-i+1 = l+1-(i+1) := by omega
    dsimp only [f]
    rw [hidx]
    have hpair := scU_pair (p := p) hL (i := i+1) (by omega)
    linear_combination X*hpair

theorem scUnitStrip {y : ℚ} {e : ℕ} (h5 : 5≤p) (h1 : scGood p 1 (y-1))
    (hs : scGood p e (y^2-1)) : scGood p e (y-1) := by
  have hn2 : padicNorm p 2 = 1 :=
    (padicNorm.nat_eq_one_iff (p := p) 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hlt : padicNorm p (y-1) < 1 := by
    apply lt_of_le_of_lt h1
    rw [pow_one, inv_lt_one₀ (by exact_mod_cast hp.out.pos)]
    exact_mod_cast hp.out.one_lt
  have hunit : padicNorm p (y+1)=1 := by
    rw [show y+1=(y-1)+2 by ring, padicNorm.add_eq_max_of_ne (by rw [hn2]; exact ne_of_lt hlt),
      hn2, max_eq_right hlt.le]
  rw [show y^2-1=(y-1)*(y+1) by ring, scGood, padicNorm.mul, hunit, mul_one] at hs
  exact hs

theorem scQ_good {r t L : ℕ} (h5 : 5 ≤ p) (ht : 0 < t) (htr : t ≤ r)
    (hd : p^t ∣ L) (X : ℚ) (hX : scGood p r X) :
    scGood p (r+2*t) (scQ p X L - 1) := by
  let A := X*((L:ℚ)+X)
  let f := fun i : ℕ => scU p (i+1)*scU p (L-(i+1))
  have hL := scNat hd
  have hLp : p ∣ L := (dvd_pow_self p ht.ne').trans hd
  have hA : scGood p (r+t) A := scMul hX (scAdd hL (scWeak hX htr))
  have hf (i : ℕ) : scGood p 0 (f i) := by
    exact scMul (scU_zeroGood (i+1)) (scU_zeroGood (L-(i+1)))
  have hpair (i : ℕ) (hi : i ∈ range L) : scGood p t (f i + scF p (i+1)) := by
    have hi' := mem_range.mp hi
    have hh := scU_pair (p := p) hLp (i := i+1) (by omega)
    have hm : scGood p t (((L:ℚ)*(f i))*scU p (i+1)) := by
      simpa using scMul (scMul hL (hf i)) (scU_zeroGood (i+1))
    rw [← scU_sq]
    have heq : f i + (scU p (i+1))^2 = ((L:ℚ)*(f i))*scU p (i+1) := by
      dsimp [f]
      linear_combination scU p (i+1)*hh
    rwa [heq]
  have hfs := scSum hpair
  rw [sum_add_distrib] at hfs
  have hsum : scGood p t (∑ i ∈ range L, f i) := by
    have hs := scSub hfs (scH_good h5 hd)
    simpa only [scH, add_sub_cancel_right] using hs
  have he1 := scProdSnd (m := L) hA f (fun i _ => hf i)
  have he2 := scMul hA hsum
  have hQ : scGood p (r+2*t) ((scQ p X L)^2-1) := by
    rw [scReflection hLp X]
    have hz := scAdd (scWeak he1 (show r+2*t ≤ (r+t)+(r+t) by omega))
      (scWeak he2 (show r+2*t ≤ (r+t)+t by omega))
    simpa only [sub_add_cancel] using hz
  apply scUnitStrip h5 _ hQ
  rw [scQ_expand]
  exact scWeak (scProdFst hX _ (fun i _ => scU_zeroGood (i+1))) (by omega)

def fullProduct (x : ℚ) (l : ℕ) : ℚ := ∏ i ∈ range l, (1+x/(i:ℚ))

theorem positiveProduct (n l : ℕ) :
    fullProduct n (l+1) = ((n+l).choose l : ℚ) := by
  induction l with
  | zero => simp [fullProduct]
  | succ l ih =>
    rw [fullProduct, prod_range_succ]
    change fullProduct n (l+1) * _ = _
    rw [ih, ← Nat.add_assoc]
    have he : (((n+l+1).choose (l+1) : ℕ) : ℚ)*((l:ℚ)+1) =
        ((n:ℚ)+l+1)*((n+l).choose l : ℚ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (n+l) l).symm
    push_cast
    field_simp
    linear_combination -he

theorem multipleProd {R : Type*} [CommMonoid R] (p m : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∏ i ∈ range (p*m), (if p ∣ i then f i else 1)) = ∏ j ∈ range m, f (p*j) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let p := q+1
  change (∏ i ∈ range (p*m), (if p ∣ i then f i else 1)) = ∏ j ∈ range m, f (p*j)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, prod_range_add, ih]
    conv_rhs => rw [prod_range_succ]
    congr 1
    rw [show p=q+1 by rfl, prod_range_succ']
    have e : (∏ i ∈ range q, (if p ∣ p*m+(i+1) then f (p*m+(i+1)) else 1)) = 1 := by
      apply prod_eq_one
      intro i hi
      have hi' := mem_range.mp hi
      have hnd : ¬ p ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by dsimp [p]; omega)
      simp only [Nat.dvd_add_right (dvd_mul_right p m), if_neg hnd]
    change (∏ i ∈ range q, (if p ∣ p*m+(i+1) then f (p*m+(i+1)) else 1)) * _ = f (p*m)
    rw [e,one_mul]
    simp [p]

theorem scaleProduct {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    fullProduct ((p:ℚ)*x) (p*j) = fullProduct x j * scQ p ((p:ℚ)*x) (p*j) := by
  let f (i : ℕ) := 1+(p:ℚ)*x/i
  have a := multipleProd p j hp f
  have split : fullProduct ((p:ℚ)*x) (p*j) =
      (∏ i ∈ range (p*j), (if p ∣ i then f i else 1)) *
      (∏ i ∈ range (p*j), (if p ∣ i then 1 else f i)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : p ∣ i <;> simp [h,f]
  rw [split,a]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [f, mul_div_mul_left, (by positivity : (p:ℚ) ≠ 0)]
  · let g (i : ℕ) := if p ∣ i then (1:ℚ) else f i
    have e := prod_range_succ' g (p*j)
    rw [prod_range_succ] at e
    have hz : g 0 = 1 := by simp [g]
    have hm : g (p*j) = 1 := by simp [g]
    rw [hz,hm,mul_one,mul_one] at e
    simpa [g,f,scQ] using e

theorem vb_int (z : ℤ) : scGood p 0 z := by simpa [scGood] using padicNorm.of_int (p := p) z

theorem vb_mul0 {a : ℕ} {x y : ℚ} (h : scGood p a x) (g : scGood p 0 y) :
    scGood p a (x*y) := by simpa using scMul h g

omit hp in
theorem vb_neg {a : ℕ} {x : ℚ} (h : scGood p a x) : scGood p a (-x) := by simpa [scGood] using h

omit hp in
theorem normIndex {k : ℕ} (hk : 0 < k) :
    padicNorm p (k:ℚ) = (p:ℚ)⁻¹^(padicValNat p k) := by
  rw [padicNorm.eq_zpow_of_nonzero (by positivity : (k:ℚ) ≠ 0)]
  simp [padicValRat.of_nat,zpow_neg,inv_pow]

theorem alignPair {x y : ℚ} {d : ℕ} (hx : scGood p d (x-1)) (hy : scGood p d (y-1)) :
    scGood p d (x*y-1) := by
  have h1 : scGood p 0 1 := by simp only [scGood, padicNorm.one, pow_zero, le_refl]
  have hy0 := scAdd (scWeak hy (Nat.zero_le _)) h1
  rw [sub_add_cancel] at hy0
  have hterm : scGood p d ((x-1)*y) := by simpa using scMul hx hy0
  convert scAdd hterm hy using 1
  all_goals ring


def binWeight (M u : ℕ) : ℚ := ((M+u).choose u : ℕ)
def hCoeff (M u : ℕ) : ℚ := ((M-1+u).choose u : ℕ)

theorem natGood (a : ℕ) : scGood p 0 a := scNat (by simp)
theorem weightGood (M u : ℕ) : scGood p 0 (binWeight M u) := natGood _
theorem coeffGood (M u : ℕ) : scGood p 0 (hCoeff M u) := natGood _

theorem weightStep (M u : ℕ) :
    binWeight M (u+1) - binWeight M u = ((M:ℚ)/(u+1))*binWeight M u := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (M+u) u)
  push_cast at h
  unfold binWeight
  rw [← Nat.add_assoc]
  field_simp
  linear_combination -h

theorem coeffProd {M u : ℕ} (hM : 0 < M) (hu : 0 < u) :
    hCoeff M u = ((M:ℚ)/u)*fullProduct M u := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [positiveProduct, hCoeff, show M-1+(i+1)=M+i by omega]
  have h := Nat.choose_succ_right_eq (M+i) i
  rw [show M+i-i = M by omega] at h
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h' ⊢
  field_simp
  linear_combination h'

theorem coeffDen {M : ℕ} (hM : 0 < M) (u : ℕ) :
    hCoeff M u * ((M:ℚ)+u) = M * binWeight M u := by
  cases u with
  | zero => simp [hCoeff, binWeight]
  | succ i =>
    rw [coeffProd hM (by omega), positiveProduct]
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (M+i) i)
    push_cast at h ⊢
    unfold binWeight
    rw [← Nat.add_assoc]
    field_simp
    linear_combination h

theorem scaleCoeff {M : ℕ} (hM : 0 < M) (u : ℕ) :
    hCoeff (p*M) (p*u) = hCoeff M u * scQ p ((p*M:ℕ):ℚ) (p*u) := by
  rcases u with _ | i
  · simp [hCoeff, scQ]
  · have hpu := Nat.mul_pos hp.out.pos (Nat.zero_lt_succ i)
    rw [coeffProd (Nat.mul_pos hp.out.pos hM) hpu, coeffProd hM (Nat.zero_lt_succ i)]
    push_cast
    rw [scaleProduct hp.out.pos, mul_div_mul_left _ _ (by exact_mod_cast hp.out.ne_zero : (p:ℚ) ≠ 0)]
    ring

theorem ratioGood {M i R : ℕ} (hv : scGood p R M) (hi : 0 < i)
    (hle : padicValNat p i ≤ R) : scGood p (R-padicValNat p i) ((M:ℚ)/i) := by
  unfold scGood
  rw [padicNorm.div, normIndex hi, div_le_iff₀ (by have := hp.out.pos; positivity),
    ← pow_add, Nat.sub_add_cancel hle]
  exact hv

theorem coeffGain {M i R d : ℕ} (hM : 0 < M) (hi : 0 < i) (hv : scGood p R M)
    (hd : padicValNat p i = d) (hle : d ≤ R) : scGood p (R-d) (hCoeff M i) := by
  rw [coeffProd hM hi]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [positiveProduct, ← hd]
  exact vb_mul0 (ratioGood hv (by omega) (hd.trans_le hle)) (natGood _)

theorem reflectGood {L i e : ℕ} (he : 0 < e) (hd : p^e ∣ L) (hi : i ≤ L) :
    scGood p e (scF p (L-i) - scF p i) := by
  have hs := scU_pair (p := p) ((dvd_pow_self p he.ne').trans hd) hi
  have h := vb_mul0 (vb_mul0 (scNat hd) (scU_zeroGood (p:=p) i)) (scU_zeroGood (p:=p) (L-i))
  rw [←hs] at h
  have hz := vb_mul0 h (scSub (scU_zeroGood (p:=p) (L-i)) (scU_zeroGood (p:=p) i))
  rw [← scU_sq, ← scU_sq]
  convert hz using 1
  all_goals ring

theorem halfPrefix {j e : ℕ} (h5 : 5 ≤ p) (hd : p^e ∣ 2*j+1) : scGood p e (scH p j) := by
  rcases eq_or_ne e 0 with rfl | hne
  · exact scH_good h5 (by simp)
  have he := Nat.pos_of_ne_zero hne
  have hd1 := (dvd_pow_self p hne).trans hd
  have hh := scH_good h5 hd
  unfold scH at hh
  rw [sum_range_succ, show scF p (2*j+1) = 0 by simp [scF,hd1], add_zero,
    two_mul, sum_range_add] at hh
  let f := fun i => scF p (j+i+1)
  have hrev := sum_range_reflect f j
  change scGood p e (scH p j + ∑ i ∈ range j, f i) at hh
  rw [← hrev] at hh
  have hdiff : scGood p e (∑ i ∈ range j, (f (j-1-i)-scF p (i+1))) := by
    apply scSum
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [f]
    rw [show j+(j-1-i)+1=2*j+1-(i+1) by omega]
    exact reflectGood he hd (by omega)
  rw [sum_sub_distrib] at hdiff
  change scGood p e ((∑ i ∈ range j, f (j-1-i))-scH p j) at hdiff
  have h := scSub hh hdiff
  rw [show scH p j + (∑ i ∈ range j, f (j-1-i))-((∑ i ∈ range j, f (j-1-i))-scH p j) =
      2*scH p j by ring] at h
  have h2 : padicNorm p 2 = 1 := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simpa only [scGood, padicNorm.mul, h2, one_mul] using h



theorem coprimeTwo (h5 : 5 ≤ p) (e : ℕ) : (p^e).Coprime 2 :=
  (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow_left _

theorem prefixEven {j e : ℕ} (h5 : 5 ≤ p) (hd : p^e ∣ 2*j) : scGood p e (scH p j) :=
  scH_good h5 ((coprimeTwo h5 e).dvd_of_dvd_mul_left hd)

theorem prefixNext {j e : ℕ} (h5 : 5 ≤ p) (hd : p^e ∣ j+1) : scGood p e (scH p j) := by
  rcases eq_or_ne e 0 with rfl | he
  · exact scH_good h5 (by simp)
  have hd1 := (dvd_pow_self p he).trans hd
  have h := scH_good h5 hd
  simpa only [scH, sum_range_succ, scF, if_pos hd1, add_zero] using h

theorem lastPrefix {K r : ℕ} (h5 : 5 ≤ p) (hd : p^r ∣ K) : scGood p r (scH p (K/2)) := by
  by_cases h : K=2*(K/2)
  · exact prefixEven h5 (by rwa [← h])
  · exact halfPrefix h5 (show p^r ∣ 2*(K/2)+1 from (by rwa [show 2*(K/2)+1=K by omega]))

theorem weightedStep {M r j u : ℕ} (hv : scGood p r M)
    (hh : ∀ e ≤ r, p^e ∣ u+1 → scGood p e (scH p j)) :
    scGood p r (scH p j * (binWeight M (u+1) - binWeight M u)) := by
  let v := padicValNat p (u+1)
  have hd : p^(min r v) ∣ u+1 := (padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _)
  have h := hh _ (min_le_left _ _) hd
  by_cases hvr : v ≤ r
  · rw [min_eq_right hvr] at h
    have hg := vb_mul0 (ratioGood hv (by omega : 0<u+1) hvr) (weightGood M u)
    rw [weightStep]
    convert scMul h hg using 1
    dsimp [v] at *
    omega
    all_goals simp
  · rw [min_eq_left (by omega)] at h
    exact vb_mul0 h (scSub (weightGood _ _) (weightGood _ _))

def windowWeight (M K j : ℕ) : ℚ := binWeight M j * binWeight M (K-2*j)

theorem windowGood (M K j : ℕ) : scGood p 0 (windowWeight M K j) :=
  scMul (weightGood _ _) (weightGood _ _)

omit hp in
theorem abelWeight (M K l : ℕ) :
    (∑ i ∈ range l, scF p (i+1)*windowWeight M K (i+1)) =
    scH p l*windowWeight M K (l+1) + ∑ i ∈ range l,
      scH p (i+1)*(windowWeight M K (i+1)-windowWeight M K (i+2)) := by
  induction l with
  | zero => simp [scH]
  | succ l ih =>
    have hh : scH p (l+1) = scH p l + scF p (l+1) := sum_range_succ _ _
    rw [sum_range_succ,ih]
    conv_rhs => rhs; rw [sum_range_succ]
    simp only [hh]
    ring

theorem weightedSum {M K r : ℕ} (h5 : 5 ≤ p) (hd : p^r ∣ K) (hv : scGood p r M) :
    scGood p r (∑ i ∈ range (K/2), scF p (i+1)*windowWeight M K (i+1)) := by
  rw [abelWeight]
  apply scAdd (vb_mul0 (lastPrefix h5 hd) (windowGood _ _ _))
  apply scSum
  intro i hi
  let j := i+1
  change scGood p r (scH p j*(windowWeight M K j-windowWeight M K (j+1)))
  have hj : j ≤ K/2 := by have := mem_range.mp hi; dsimp [j]; omega
  rcases eq_or_lt_of_le hj with he | hj'
  · rw [he]
    exact vb_mul0 (lastPrefix h5 hd) (scSub (windowGood _ _ _) (windowGood _ _ _))
  let t := K-2*(j+1)
  have ht : K-2*j=t+2 := by dsimp [t]; omega
  have h1 := weightedStep (j:=j) (u:=j) hv (fun _ _ hu => prefixNext h5 hu)
  have h2 := weightedStep (j:=j) (u:=t) hv (by
    intro e he hu
    have hdK := (pow_dvd_pow p he).trans hd
    have hu' := Nat.dvd_sub hdK hu
    exact halfPrefix h5 (by rwa [show K-(t+1)=2*j+1 by dsimp [t]; omega] at hu'))
  have h3 := weightedStep (j:=j) (u:=t+1) hv (by
    intro e he hu
    have hdK := (pow_dvd_pow p he).trans hd
    have hu' := Nat.dvd_sub hdK hu
    exact prefixEven h5 (by rwa [show K-(t+1+1)=2*j by dsimp [t]; omega] at hu'))
  have hh := scSub (vb_mul0 (scAdd h2 h3) (weightGood M j)) (vb_mul0 h1 (weightGood M t))
  change scGood p r (scH p j*(binWeight M j * binWeight M (K-2*j) -
      binWeight M (j+1) * binWeight M t))
  rw [ht]
  convert hh using 1
  ring



theorem alignedTerm {r s M K j t : ℕ} (h5 : 5 ≤ p) (hM : 0<M)
    (hv : p^(r+s) ∣ M) (hk : p^r ∣ K) (ht : 2*j+t=K) :
    scGood p (3*(r+1)+s) (hCoeff (p*M) (p*j)*hCoeff (p*M) (p*t)-hCoeff M j*hCoeff M t) := by
  have hdM : p^(r+s+1) ∣ p*M := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hv
  have divEquiv (e : ℕ) (he : e ≤ r) : p^e ∣ j ↔ p^e ∣ t := by
    have hk' : p^e ∣ 2*j+t := by rw [ht]; exact (pow_dvd_pow p he).trans hk
    constructor
    · intro h
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)).mp hk'
    · intro h
      exact (coprimeTwo h5 e).dvd_of_dvd_mul_left ((Nat.dvd_add_left h).mp hk')
  have common (e : ℕ) (he : e ≤ r) (hj : p^e ∣ j) :
      scGood p (r+s+1 + 2*(e+1)) (scQ p ((p*M:ℕ):ℚ) (p*j)*scQ p ((p*M:ℕ):ℚ) (p*t)-1) := by
    apply alignPair
    · apply scQ_good h5 (by omega) (by omega : e+1 ≤ r+s+1) _ _ (scNat hdM)
      rw [pow_succ']; exact Nat.mul_dvd_mul_left p hj
    · apply scQ_good h5 (by omega) (by omega : e+1 ≤ r+s+1) _ _ (scNat hdM)
      rw [pow_succ']; exact Nat.mul_dvd_mul_left p ((divEquiv e he).mp hj)
  rw [scaleCoeff hM j, scaleCoeff hM t, show
    hCoeff M j * scQ p ((p*M:ℕ):ℚ) (p*j) * (hCoeff M t * scQ p ((p*M:ℕ):ℚ) (p*t)) -
      hCoeff M j*hCoeff M t =
    (scQ p ((p*M:ℕ):ℚ) (p*j)*scQ p ((p*M:ℕ):ℚ) (p*t)-1)*(hCoeff M j*hCoeff M t) by ring]
  by_cases hj : p^r ∣ j
  · exact scWeak (vb_mul0 (common r le_rfl hj) (scMul (coeffGood _ _) (coeffGood _ _))) (by omega)
  have ht' : ¬p^r ∣ t := mt (divEquiv r le_rfl).mpr hj
  have hj0 : j ≠ 0 := fun h => hj (by simp [h])
  have ht0 : t ≠ 0 := fun h => ht' (by simp [h])
  let e := padicValNat p j
  have he : e < r := by
    change padicValNat p j < r
    exact lt_of_not_ge (mt (padicValNat_dvd_iff_le hj0).mpr hj)
  have hdj : p^e ∣ j := (padicValNat_dvd_iff_le hj0).mpr le_rfl
  have het : padicValNat p t = e := by
    apply Nat.le_antisymm
    · by_contra! hh
      have hh' := (divEquiv (e+1) (by omega)).mpr ((padicValNat_dvd_iff_le ht0).mpr hh)
      have hf := (padicValNat_dvd_iff_le hj0).mp hh'
      change e+1 ≤ e at hf
      omega
    · exact (padicValNat_dvd_iff_le ht0).mp ((divEquiv e he.le).mp hdj)
  have g1 := coeffGain hM (Nat.pos_of_ne_zero hj0) (scNat hv) (show padicValNat p j=e from rfl) (by omega)
  have g2 := coeffGain hM (Nat.pos_of_ne_zero ht0) (scNat hv) het (by omega)
  exact scWeak (scMul (common e he.le hdj) (scMul g1 g2)) (by omega)

theorem unitApprox {M K j r N : ℕ} (h5 : 5 ≤ p) (hM : 0<M) (hr : 0<r) (hrN : r ≤ N)
    (hv : p^N ∣ M) (hk : p^r ∣ K) (hj : ¬p ∣ j) (hle : 2*j ≤ K) :
    scGood p (2*N+r) (hCoeff M j*hCoeff M (K-2*j) -
      (-(M:ℚ)^2/2)*(scF p j*windowWeight M K j)) := by
  let t := K-2*j
  have ht : 2*j+t=K := by dsimp [t]; omega
  have hpm := (dvd_pow_self p (by omega : N ≠ 0)).trans hv
  have hpk := (dvd_pow_self p hr.ne').trans hk
  have hpt : ¬ p ∣ t := by
    intro h
    have hsum : p ∣ 2*j+t := by rwa [ht]
    have h2 := (Nat.dvd_add_left h).mp hsum
    exact (hp.out.dvd_mul.mp h2).elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hj
  have nh (a : ℕ) (h : ¬p ∣ a) : padicNorm p (a:ℚ)=1 := (padicNorm.nat_eq_one_iff a).mpr h
  have n1 := nh (M+j) (mt (Nat.dvd_add_right hpm).mp hj)
  have n2 := nh (M+t) (mt (Nat.dvd_add_right hpm).mp hpt)
  have n3 := nh 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  push_cast at n1 n2 n3
  have hnum : scGood p r (((M:ℚ)+j)*(M+t)+2*j^2) := by
    have e := congrArg (Nat.cast : ℕ → ℚ) ht
    push_cast at e
    have hn := scWeak (scNat hv) hrN
    have hpos := vb_mul0 (scAdd hn (scNat hk)) (natGood (p:=p) (M+j))
    have hneg := vb_mul0 hn (natGood (p:=p) (2*j))
    have h := scSub hpos hneg
    push_cast at h
    convert h using 1
    linear_combination ((M:ℚ)+j)*e
  have z1 : (M:ℚ)+j ≠ 0 := by positivity
  have z2 : (M:ℚ)+t ≠ 0 := by positivity
  have zj : (j:ℚ) ≠ 0 := by exact_mod_cast (fun hz : j=0 => hj (by simp [hz]))
  have d1 := coeffDen hM j
  have d2 := coeffDen hM t
  rw [← eq_div_iff z1] at d1
  rw [← eq_div_iff z2] at d2
  change scGood p (2*N+r) (hCoeff M j * hCoeff M t - _)
  rw [d1, d2, scF, if_neg hj]
  change scGood p (2*N+r) (_ - (-(M:ℚ)^2/2)*(((j:ℚ)⁻¹)^2*(binWeight M j*binWeight M t)))
  have heq : (M:ℚ)*binWeight M j/(M+j)*(M*binWeight M t/(M+t)) -
        (-(M:ℚ)^2/2)*(((j:ℚ)⁻¹)^2*(binWeight M j*binWeight M t)) =
      (M*M*(((M:ℚ)+j)*(M+t)+2*j^2)*(binWeight M j*binWeight M t))/
        (2*j*j*((M:ℚ)+j)*(M+t)) := by field_simp; ring
  rw [heq]
  have h := vb_mul0 (scMul (scMul (scNat hv) (scNat hv)) hnum) (scMul (weightGood M j) (weightGood M t))
  rw [scGood, padicNorm.div]
  rw [show 2*N=N+N by omega]
  simpa only [padicNorm.mul, n1, n2, n3, nh j hj, one_mul, mul_one, div_one, scGood] using h

theorem unitContribution {M K r N : ℕ} (h5 : 5 ≤ p) (hM : 0<M) (hr : 0<r) (hle : r≤N)
    (hv : p^N ∣ M) (hk : p^r ∣ K) :
    scGood p (2*N+r) (∑ i ∈ range (K/2), if p ∣ i+1 then 0 else hCoeff M (i+1)*hCoeff M (K-2*(i+1))) := by
  have herr : scGood p (2*N+r) (∑ i ∈ range (K/2),
      ((if p ∣ i+1 then 0 else hCoeff M (i+1)*hCoeff M (K-2*(i+1))) -
      (-(M:ℚ)^2/2)*(scF p (i+1)*windowWeight M K (i+1)))) := by
    apply scSum
    intro i hi
    by_cases h : p ∣ i+1
    · simpa [h,scF] using scZero (p:=p) (2*N+r)
    · rw [if_neg h]
      exact unitApprox h5 hM hr hle hv hk h (by have := mem_range.mp hi; omega)
  rw [sum_sub_distrib, ← mul_sum] at herr
  have h2 : padicNorm p 2=1 := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hcoef : scGood p (2*N) (-(M:ℚ)^2/2) := by
    have h := vb_neg (scMul (scNat hv) (scNat hv))
    simpa only [scGood, padicNorm.div, h2, div_one, pow_two, two_mul] using h
  have h := scAdd herr (scMul hcoef (weightedSum h5 hk (scWeak (scNat hv) hle)))
  rwa [sub_add_cancel] at h

end A363419

namespace A363419

open Finset
open OMA.S_oeis_a363419 (T)

private theorem scaled_range_split {p : ℕ} (hp : 0 < p) (K : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ range (p*K/2+1), f j =
      (∑ i ∈ range (p*K/2), if p ∣ i+1 then 0 else f (i+1)) +
      ∑ j ∈ range (K/2+1), f (p*j) := by
  have hbound (j : ℕ) : p*j < p*K/2+1 ↔ j < K/2+1 := by
    have h : 2*(p*j) ≤ p*K ↔ 2*j ≤ K := by
      rw [show 2*(p*j) = p*(2*j) by ring]
      exact Nat.mul_le_mul_left_iff hp
    omega
  have hmult : (∑ j ∈ range (K/2+1), f (p*j)) =
      ∑ j ∈ (range (p*K/2+1)).filter (p ∣ ·), f j := by
    apply sum_bij (fun i _ => p*i)
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr ((hbound j).mpr (mem_range.mp hj)), dvd_mul_right _ _⟩
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro j hj
      obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
      exact ⟨i, mem_range.mpr ((hbound i).mp (mem_range.mp hj)), rfl⟩
    · intro i hi
      rfl
  rw [hmult, sum_filter]
  have shift : (∑ j ∈ range (p*K/2+1), if p ∣ j then 0 else f j) =
      ∑ i ∈ range (p*K/2), if p ∣ i+1 then 0 else f (i+1) := by
    rw [sum_range_succ']
    simp
  rw [← shift, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : p ∣ j <;> simp [h]

private theorem row_sum_eq {n K : ℕ} (hn : 0 < n) (hK : 0 < K) :
    (n:ℚ)*T n K = ∑ j ∈ range (K/2+1), hCoeff (n*K) j * hCoeff (n*K) (K-2*j) := by
  simpa [hCoeff,H] using row_convolution n K hn hK

theorem row_from_terms {n p m l : ℕ} [hp : Fact p.Prime]
    (hn : 0 < n) (h5 : 5 ≤ p) (hm : 0 < m) (hl : 0 < l)
    (ha : ∀ {r s M K j t : ℕ}, 5 ≤ p → 0 < M → p^(r+s) ∣ M → p^r ∣ K → 2*j+t=K →
      scGood p (3*(r+1)+s)
        (hCoeff (p*M) (p*j)*hCoeff (p*M) (p*t)-hCoeff M j*hCoeff M t))
    (hu : ∀ {M K r N : ℕ}, 5 ≤ p → 0 < M → 0 < r → r ≤ N → p^N ∣ M → p^r ∣ K →
      scGood p (2*N+r) (∑ i ∈ range (K/2),
        if p ∣ i+1 then 0 else hCoeff M (i+1)*hCoeff M (K-2*(i+1)))) :
    ∃ z : ℤ, T n (m*p^l) - T n (m*p^(l-1)) = (p:ℚ)^(3*l)*z := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let s := padicValNat p n
  let K := m*p^r
  let M := n*K
  have hK : 0 < K := Nat.mul_pos hm (pow_pos hp.out.pos _)
  have hM : 0 < M := Nat.mul_pos hn hK
  have hvK : p^r ∣ K := dvd_mul_left _ _
  have hvn : p^s ∣ n := pow_padicValNat_dvd
  have hvM : p^(r+s) ∣ M := by
    rw [add_comm, pow_add]
    exact Nat.mul_dvd_mul hvn hvK
  have bigK : p^(r+1) ∣ p*K := by simpa only [pow_succ'] using Nat.mul_dvd_mul_left p hvK
  have bigM : p^((r+1)+s) ∣ p*M := by
    rw [show r+1+s = (r+s)+1 by omega, pow_succ']
    exact Nat.mul_dvd_mul_left _ hvM
  let e := 3*(r+1)+s
  let f := fun j => hCoeff (p*M) j * hCoeff (p*M) (p*K-2*j)
  let g := fun j => hCoeff M j * hCoeff M (K-2*j)
  have hunit : scGood p e (∑ i ∈ range (p*K/2), if p ∣ i+1 then 0 else f (i+1)) :=
    scWeak (hu h5 (Nat.mul_pos hp.out.pos hM) (Nat.succ_pos r)
      (Nat.le_add_right (r+1) s) bigM bigK) (by dsimp [e]; omega)
  have halign : scGood p e (∑ j ∈ range (K/2+1), (f (p*j)-g j)) := by
    apply scSum
    intro j hj
    have hj' := mem_range.mp hj
    have hsub : p*K - 2*(p*j) = p*(K-2*j) := by rw [Nat.mul_sub]; congr 1 <;> ring
    simpa only [f, g, hsub] using
      (ha (j:=j) (t:=K-2*j) h5 hM hvM hvK (by omega))
  have hcombined : scGood p e ((n:ℚ)*(T n (p*K)-T n K)) := by
    rw [mul_sub, row_sum_eq hn (Nat.mul_pos hp.out.pos hK), row_sum_eq hn hK,
      show n*(p*K)=p*M by dsimp [M]; ring]
    change scGood p e ((∑ j ∈ range (p*K/2+1), f j) - ∑ j ∈ range (K/2+1), g j)
    rw [scaled_range_split hp.out.pos, add_sub_assoc, ← sum_sub_distrib]
    exact scAdd hunit halign
  have hdiff : scGood p (3*(r+1)) (T n (p*K)-T n K) := by
    unfold scGood at hcombined ⊢
    rw [padicNorm.mul, normIndex hn] at hcombined
    change _ * _ ≤ (p:ℚ)⁻¹^(3*(r+1)+s) at hcombined
    rw [pow_add,mul_comm] at hcombined
    exact le_of_mul_le_mul_right hcombined (by have := hp.out.pos; positivity)
  obtain ⟨a,ha'⟩ := row_integral n (p*K) hn (Nat.mul_pos hp.out.pos hK)
  obtain ⟨b,hb'⟩ := row_integral n K hn hK
  rw [ha',hb',← Int.cast_sub] at hdiff
  obtain ⟨z,hz⟩ := scOfInt.mp hdiff
  refine ⟨z, ?_⟩
  have hrewrite : m*p^(r+1)=p*K := by dsimp [K]; rw [pow_succ]; ring
  rw [hrewrite, show r.succ-1=r by omega, show m*p^r=K from rfl, ha', hb']
  exact_mod_cast hz

end A363419

theorem OMA.solution : type_of% @OMA.S_oeis_a363419.main := by
  intro n hn p hp h5 m hm r hr
  letI : Fact p.Prime := ⟨hp⟩
  exact A363419.row_from_terms hn h5 hm hr
    (fun h₁ h₂ h₃ h₄ h₅ => A363419.alignedTerm h₁ h₂ h₃ h₄ h₅)
    (fun h₁ h₂ h₃ h₄ h₅ h₆ => A363419.unitContribution h₁ h₂ h₃ h₄ h₅ h₆)
