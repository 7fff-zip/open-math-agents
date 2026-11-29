import OMAStatements.S_mo_478827

namespace Proof_S_mo_478827

open Finset
open OMA.S_mo_478827 (binPMF f)

private theorem mass_pos (n j : ℕ) (hj : j ≤ n) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    0 < binPMF n p j := by
  unfold binPMF
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hj) (pow_pos hp _))
    (pow_pos (sub_pos.mpr hq) _)

private theorem mass_up (n j : ℕ) (_hj : j ≤ n) (p : ℝ) :
    (j + 1 : ℕ) * binPMF (n+1) p (j+1) = (n + 1 : ℕ) * p * binPMF n p j := by
  have h : (n+1).choose (j+1) * (j+1) = n.choose j * (n+1) := by
    exact (Nat.add_one_mul_choose_eq n j).symm.trans (Nat.mul_comm _ _)
  have hc : ((n+1).choose (j+1) : ℝ) * ((j : ℝ)+1) =
      (n.choose j : ℝ) * ((n : ℝ)+1) := by exact_mod_cast h
  simp [binPMF, pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination (p ^ j * p * (1-p) ^ (n-j)) * hc

private theorem mass_down (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    (n+1-j : ℕ) * binPMF (n+1) p j = (n + 1 : ℕ) * (1-p) * binPMF n p j := by
  have h := Nat.choose_mul_succ_eq n j
  have hc : (n.choose j : ℝ) * ((n : ℝ)+1) =
      ((n+1).choose j : ℝ) * (n+1-j : ℕ) := by exact_mod_cast h
  unfold binPMF
  rw [show n+1-j = n-j+1 by omega, pow_succ]
  have he : ((n-j+1 : ℕ) : ℝ) = (n+1-j : ℕ) := by congr 1; omega
  rw [he]
  push_cast
  linear_combination -(p ^ j * (1-p) ^ (n-j) * (1-p)) * hc

private theorem mass_adj (k j : ℕ) (hj : j < k) (p : ℝ) :
    ((j : ℝ)+1) * (1-p) * binPMF k p (j+1) =
      ((k : ℝ)-j) * p * binPMF k p j := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have hu := mass_up n j (by omega) p
  have hd := mass_down n j (by omega) p
  push_cast [Nat.cast_sub (show j ≤ n+1 by omega)] at hu hd ⊢
  linear_combination (1-p)*hu - p*hd

private theorem mass_eval (n j : ℕ) (p : ℝ) :
    (bernsteinPolynomial ℝ n j).eval p = binPMF n p j := by
  simp [bernsteinPolynomial, binPMF]

private theorem bin_deriv_zero (n : ℕ) (p : ℝ) :
    HasDerivAt (fun t => binPMF (n+1) t 0) (-((n:ℝ)+1)*binPMF n p 0) p := by
  simpa only [mass_eval, bernsteinPolynomial.derivative_zero, Polynomial.eval_mul,
    Polynomial.eval_neg, Polynomial.eval_natCast, Polynomial.eval_add, Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    using (bernsteinPolynomial ℝ (n+1) 0).hasDerivAt p

private theorem bin_deriv_succ (n j : ℕ) (p : ℝ) :
    HasDerivAt (fun t => binPMF (n+1) t (j+1))
      (((n:ℝ)+1)*(binPMF n p j - binPMF n p (j+1))) p := by
  simpa only [mass_eval, bernsteinPolynomial.derivative_succ, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_add, Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    mul_sub] using (bernsteinPolynomial ℝ (n+1) (j+1)).hasDerivAt p

private theorem expect_deriv (n : ℕ) (h : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (fun t => ∑ j ∈ range (n+2), binPMF (n+1) t j * h j)
      (((n:ℝ)+1) * ∑ j ∈ range (n+1), binPMF n p j * (h (j+1) - h j)) p := by
  simp only [Finset.sum_range_succ' (n := n+1)]
  have hd := (HasDerivAt.fun_sum (u := range (n+1)) (fun i hi => (bin_deriv_succ n i p).mul_const (h (i+1)))).add
    ((bin_deriv_zero n p).mul_const (h 0))
  apply hd.congr_deriv
  rw [mul_sum]
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← mul_assoc]
  rw [Finset.sum_range_succ' (n := n) (f := fun j => ((n:ℝ)+1) * binPMF n p j * h j)]
  rw [Finset.sum_range_succ (n := n) (f := fun j => ((n:ℝ)+1) * binPMF n p (j+1) * h (j+1))]
  simp [binPMF]
  ring

private noncomputable def indicator (a l c : ℝ) (x y : ℕ) : ℝ :=
  if a*x < c+l*y then 1 else 0

private noncomputable def expectation (k : ℕ) (a l c p : ℝ) : ℝ :=
  ∑ x ∈ range (k+1), ∑ y ∈ range (k+1),
    binPMF k p x * (binPMF k p y * indicator a l c x y)

private theorem original_eq (k : ℕ) (g l p : ℝ) :
    f k g l p = expectation k (1+g) l (g*k) p := by
  unfold f expectation
  rw [← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro x hx
  have hxk : x ≤ k := by simpa using (mem_range.mp hx)
  apply sum_congr rfl
  intro y hy
  have hb : binPMF k (1-p) (k-x) = binPMF k p x := by
    simp only [binPMF, Nat.choose_symm hxk,
      show k-(k-x)=x by omega]
    ring
  rw [Nat.add_sub_cancel, hb]
  have hh : (k:ℝ) < (1+g)*((k-x : ℕ) : ℝ)+l*y ↔ (1+g)*x < g*k+l*y := by
    rw [Nat.cast_sub hxk]
    constructor <;> intro hh <;> linarith only [hh]
  by_cases e : (1+g)*x < g*k+l*y <;> simp [indicator, e, hh]

private theorem donor_initial (n x b : ℕ) (hx : 0 < x) (hx' : x ≤ n) (hb : b ≤ n)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    ((b:ℝ)+1)*((n:ℝ)+1-b) *
        (binPMF n p (x-1) * binPMF (n+1) p b *
          (binPMF n p x * binPMF (n+1) p (b+1))) =
      (x:ℝ)*((n:ℝ)+1-x) * (binPMF (n+1) p x * binPMF n p b)^2 := by
  have h₁ := mass_up n (x-1) (by omega) p
  rw [show x-1+1=x by omega] at h₁
  have h₂ := mass_down n x hx' p
  have h₃ := mass_down n b hb p
  have h₄ := mass_up n b hb p
  push_cast [Nat.cast_sub (show x ≤ n+1 by omega), Nat.cast_sub (show b ≤ n+1 by omega)]
    at h₁ h₂ h₃ h₄
  apply mul_left_cancel₀ (a := ((n:ℝ)+1)^2*p*(1-p)) (by positivity)
  calc
    _ = (((n:ℝ)+1)*p*binPMF n p (x-1)) *
        (((n:ℝ)+1)*(1-p)*binPMF n p x) *
        (((n:ℝ)+1-b)*binPMF (n+1) p b) *
        (((b:ℝ)+1)*binPMF (n+1) p (b+1)) := by ring
    _ = _ := by rw [← h₁, ← h₂, h₃, h₄]; ring

private noncomputable def pairedMass (k b : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  binPMF k p (b-r) * binPMF k p (b+1+r)

private theorem paired_step (k b r : ℕ) (hr : r < b) (hb : b+1+r < k)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    ((b:ℝ)+1+(r+1))*((k:ℝ)-b+(r+1))*pairedMass k b p (r+1) =
      ((b:ℝ)+1-(r+1))*((k:ℝ)-b-(r+1))*pairedMass k b p r := by
  have h₁ := mass_adj k (b-(r+1)) (by omega) p
  rw [show b-(r+1)+1 = b-r by omega, Nat.cast_sub (show r+1 ≤ b by omega)] at h₁
  have h₂ := mass_adj k (b+1+r) hb p
  push_cast at h₁ h₂ ⊢
  unfold pairedMass
  rw [show b + 1 + (r + 1) = (b + 1 + r) + 1 by omega]
  apply mul_left_cancel₀ (a := p*(1-p)) (by positivity)
  calc
    _ = (((k:ℝ)-(b-((r:ℝ)+1)))*p*binPMF k p (b-(r+1))) *
          (((b:ℝ)+1+r+1)*(1-p)*binPMF k p (b+1+r+1)) := by ring
    _ = _ := by rw [← h₁, h₂]; ring

/-- The lower bound on the square root of the relative mass of a symmetric pair
of binomial counts. The probabilities cancel in the ratio for each step. -/
private noncomputable def overlap (m r : ℕ) : ℝ := 1 - (r:ℝ)*((r:ℝ)+1)/m

private theorem overlap_nonneg (m d r : ℕ) (hd : d^2 ≤ m) (hr : r < d) :
    0 ≤ overlap m r := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith)
  have hd' : (d:ℝ)^2 ≤ m := by exact_mod_cast hd
  have hr' : (r:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hr
  unfold overlap
  rw [sub_nonneg, div_le_iff₀ hm]
  nlinarith [mul_nonneg (show 0 ≤ (r:ℝ) by positivity) (show 0 ≤ (d:ℝ)-(r+1) by linarith),
    mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (show 0 ≤ (d:ℝ)-r by linarith)]

private theorem paired_lower (k b m d : ℕ) (hu : m ≤ b+1) (hv : m+b ≤ k) (hd : d^2 ≤ m)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) (r : ℕ) (hr : r < d) :
    pairedMass k b p 0 * overlap m r ^ 2 ≤ pairedMass k b p r := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith)
  have hd' : (d:ℝ)^2 ≤ m := by exact_mod_cast hd
  have hu' : (m:ℝ) ≤ b+1 := by exact_mod_cast hu
  have hv' : (m:ℝ) ≤ (k:ℝ)-b := by
    have h : (m:ℝ)+b ≤ k := by exact_mod_cast hv
    linarith
  have hmnat : 0 < m := by exact_mod_cast hm
  have hdle : d ≤ m := le_trans (Nat.le_mul_self d) (by simpa [pow_two] using hd)
  have hbase : 0 ≤ pairedMass k b p 0 := by
    unfold pairedMass
    exact (mul_pos (mass_pos k _ (by omega) hp hq) (mass_pos k _ (by omega) hp hq)).le
  induction r with
  | zero => simp [overlap]
  | succ r ih =>
      have hr' : (r:ℝ)+2 ≤ d := by exact_mod_cast (show r+2 ≤ d by omega)
      have hs : (2:ℝ)*((r:ℝ)+1) ≤ m := by nlinarith [sq_nonneg ((d:ℝ)-1)]
      have hrs : 2*(r+1) ≤ m := by exact_mod_cast hs
      have ih' := ih (by omega)
      have hstep := paired_step k b r (by omega) (by omega) hp hq
      let q : ℝ := 1-2*((r:ℝ)+1)/m
      have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hm).2 (by linarith))
      have hleft : q * ((b:ℝ)+1+(r+1)) ≤ (b:ℝ)+1-(r+1) := by
        have he : (m:ℝ)*q = m-2*((r:ℝ)+1) := by
          dsimp [q]
          field_simp
        apply (mul_le_mul_iff_right₀ hm).mp
        rw [← mul_assoc, he]
        nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity)
          (show 0 ≤ (b:ℝ)+1+(r+1)-m by linarith)]
      have hright : q * ((k:ℝ)-b+(r+1)) ≤ (k:ℝ)-b-(r+1) := by
        have he : (m:ℝ)*q = m-2*((r:ℝ)+1) := by
          dsimp [q]
          field_simp
        apply (mul_le_mul_iff_right₀ hm).mp
        rw [← mul_assoc, he]
        nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity)
          (show 0 ≤ (k:ℝ)-b+(r+1)-m by linarith)]
      have ho := overlap_nonneg m d r hd (by omega)
      have ho' := overlap_nonneg m d (r+1) hd hr
      have hqf : overlap m (r+1) ≤ q * overlap m r := by
        have hp' : 0 ≤ (2*((r:ℝ)+1)/m) * ((r:ℝ)*((r:ℝ)+1)/m) := by positivity
        linarith only [hp', show overlap m (r+1) - q * overlap m r =
          -((2*((r:ℝ)+1)/m) * ((r:ℝ)*((r:ℝ)+1)/m)) by
            dsimp [overlap,q]; push_cast; ring]
      have hsq : overlap m (r+1)^2 ≤ (q*overlap m r)^2 :=
        (sq_le_sq₀ ho' (mul_nonneg hq0 ho)).2 hqf
      have hpr : 0 ≤ pairedMass k b p r := by
        exact mul_nonneg (mass_pos k _ (by omega) hp hq).le (mass_pos k _ (by omega) hp hq).le
      let D : ℝ := ((b:ℝ)+1+(r+1))*((k:ℝ)-b+(r+1))
      have hD : 0 < D := by dsimp [D]; apply mul_pos <;> linarith
      apply (mul_le_mul_iff_right₀ hD).mp
      calc
        _ ≤ D * (pairedMass k b p 0 * (q*overlap m r)^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hbase) hD.le
        _ = (q*((b:ℝ)+1+(r+1)))*(q*((k:ℝ)-b+(r+1))) *
            (pairedMass k b p 0 * overlap m r ^ 2) := by dsimp [D]; ring
        _ ≤ ((b:ℝ)+1-(r+1))*((k:ℝ)-b-(r+1))*pairedMass k b p r := by
          gcongr <;> first | positivity | linarith | exact mul_nonneg hq0 (by linarith) | exact mul_nonneg (by linarith) (by linarith)
        _ = _ := hstep.symm

private theorem overlap_sum (m d : ℕ) (hm : m ≠ 0) :
    (∑ r ∈ range d, overlap m r) = (d:ℝ) - (d:ℝ)*((d:ℝ)^2-1)/(3*m) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  induction d with
  | zero => simp
  | succ d ih =>
      rw [sum_range_succ, ih]
      simp only [overlap, Nat.cast_succ]
      field_simp
      ring

private theorem two_mul_lt_add {z u v : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : z^2 < u*v) : 2*z < u+v := by
  apply (sq_lt_sq₀ (by positivity : 0 ≤ 2*z) (add_nonneg hu hv)).1
  nlinarith [sq_nonneg (u-v)]

private noncomputable def leftMass (n x b : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  binPMF n p (x-1) * binPMF (n+1) p (b-r)

private noncomputable def rightMass (n x b : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  binPMF n p x * binPMF (n+1) p (b+1+r)

private noncomputable def gainMass (n x b : ℕ) (p : ℝ) : ℝ :=
  binPMF (n+1) p x * binPMF n p b

/- At a gain indexed by `(x,b)`, use loss cells immediately below and above the
crossing. The central pair suffices when its product is large enough. Otherwise
the small value of `x` allows a wider window, with radius given by an integer
square root. The bound on the window width will ensure disjoint assignments. -/
set_option maxHeartbeats 700000 in
private theorem local_comparison (n x b : ℕ) (hx : 0 < x) (hxn : x ≤ n) (hb : b ≤ n)
    (hfar : (n:ℝ)+1-b ≤ 2*((n:ℝ)+1-x))
    {p a l : ℝ} (hp : 0 < p) (hq : p < 1) (hl : 0 < l)
    (ha : 2*l < a) (hax : l*((n:ℝ)+1+b) ≤ a*x) :
    ∃ d : ℕ, 0 < d ∧ d ≤ b+1 ∧ d ≤ n+1-b ∧ 2*l*d ≤ a ∧
      gainMass n x b p < ∑ r ∈ range d, (leftMass n x b p r + rightMass n x b p r) := by
  let m := min (b+1) (n+1-b)
  let u : ℝ := (b:ℝ)+1
  let v : ℝ := (n:ℝ)+1-b
  let k : ℝ := (n:ℝ)+1
  let W := gainMass n x b p
  let L := leftMass n x b p
  let R := rightMass n x b p
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by
    dsimp [v]
    have h : (b:ℝ) ≤ n := by exact_mod_cast hb
    linarith
  have hmn : m ≤ b+1 := min_le_left _ _
  have hmv : m ≤ n+1-b := min_le_right _ _
  have hmpos : 0 < m := lt_min_iff.mpr ⟨by omega, by omega⟩
  have hm : (0:ℝ) < m := by exact_mod_cast hmpos
  have hmu : (m:ℝ) ≤ u := by dsimp [u]; exact_mod_cast hmn
  have hmv' : (m:ℝ) ≤ v := by
    dsimp [v]
    have h : m+b ≤ n+1 := by omega
    have hh : (m:ℝ)+b ≤ (n:ℝ)+1 := by exact_mod_cast h
    linarith
  have hprod : u*v = (m:ℝ)*(k+1-m) := by
    by_cases h : b+1 ≤ n+1-b
    · simp only [m, min_eq_left h, Nat.cast_add, Nat.cast_one]
      dsimp [u,v,k]
      ring
    · rw [show m = n+1-b from min_eq_right (by omega)]
      push_cast [Nat.cast_sub (show b ≤ n+1 by omega)]
      dsimp [u,v,k]
      ring
  have hW : 0 < W :=
    mul_pos (mass_pos _ _ (by omega) hp hq) (mass_pos _ _ hb hp hq)
  have hrpos (r : ℕ) (hr : r < m) : 0 < L r ∧ 0 < R r :=
    ⟨mul_pos (mass_pos _ _ (by omega) hp hq) (mass_pos _ _ (by omega) hp hq),
      mul_pos (mass_pos _ _ hxn hp hq) (mass_pos _ _ (by omega) hp hq)⟩
  have hstart : u*v*(L 0*R 0) = (x:ℝ)*(k-x)*W^2 := by
    simpa [u,v,k,W,L,R,leftMass,rightMass,gainMass] using donor_initial n x b hx hxn hb hp hq
  have hxR : (0:ℝ) < x := by exact_mod_cast hx
  have hxk : (x:ℝ) < k := by
    dsimp [k]
    have h : (x:ℝ) ≤ n := by exact_mod_cast hxn
    linarith
  have hk : 0 < k := lt_trans hxR hxk
  have hsmall (h : u*v < 4*(x:ℝ)*(k-x)) :
      ∃ d : ℕ, 0 < d ∧ d ≤ b+1 ∧ d ≤ n+1-b ∧ 2*l*d ≤ a ∧
        W < ∑ r ∈ range d, (L r + R r) := by
    refine ⟨1, by omega, by omega, by omega, by simpa using ha.le, ?_⟩
    simp only [sum_range_one]
    have hh : (W/2)^2 < L 0*R 0 := by
      apply (mul_lt_mul_iff_right₀ (mul_pos hu hv)).mp
      rw [hstart]
      nlinarith [mul_pos (sub_pos.mpr h) (pow_pos hW 2)]
    have he := two_mul_lt_add (show 0 ≤ W/2 by positivity)
      (hrpos 0 hmpos).1.le (hrpos 0 hmpos).2.le hh
    linarith only [he]
  by_cases hbig : k < 2*(x:ℝ)
  · apply hsmall
    have huk : u ≤ k := by dsimp [u,k]; exact_mod_cast Nat.succ_le_succ hb
    change v ≤ 2*(k-x) at hfar
    nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_lt huk hbig) hv,
      mul_nonneg (show 0 ≤ 2*(x:ℝ) by positivity) (sub_nonneg.mpr hfar)]
  have hhalf : 2*(x:ℝ) ≤ k := le_of_not_gt hbig
  by_cases hmx : m ≤ 4*x
  · apply hsmall
    by_cases hxm : m ≤ x
    · have hh : (m:ℝ) ≤ x := by exact_mod_cast hxm
      have hkk : k+1-m ≤ k := by
        have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hmpos
        linarith
      rw [hprod]
      nlinarith [mul_le_mul_of_nonneg_left hkk hm.le,
        mul_le_mul_of_nonneg_right hh hk.le, mul_pos (show 0 < (x:ℝ) by positivity) hk,
        mul_nonneg hxR.le (show 0 ≤ k-2*(x:ℝ) by linarith)]
    · have hd : k+1-m ≤ k-x := by
        have he : (x:ℝ)+1 ≤ m := by exact_mod_cast (show x+1 ≤ m by omega)
        linarith
      rw [hprod]
      by_cases hlt : m < 4*x
      · have hh : (m:ℝ) < 4*x := by exact_mod_cast hlt
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd hm.le)
          (mul_lt_mul_of_pos_right hh (sub_pos.mpr hxk))
      · have he : (x:ℝ)+1 < m := by exact_mod_cast (show x+1 < m by omega)
        have hh : (m:ℝ) ≤ 4*x := by exact_mod_cast hmx
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith : k+1-m < k-x) hm)
          (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxk.le))
  have hmx' : 4*x < m := by omega
  let d := Nat.sqrt (m/x)
  have hd1 : 2 ≤ d := by
    apply Nat.le_sqrt'.2
    exact (Nat.le_div_iff_mul_le hx).2 (by omega)
  have hd2 : d^2*x ≤ m := (Nat.le_div_iff_mul_le hx).1 (Nat.sqrt_le' _)
  have hd3 : m < (d+1)^2*x := (Nat.div_lt_iff_lt_mul hx).1 (Nat.lt_succ_sqrt' _)
  have hdm : d^2 ≤ m := by
    exact le_trans (by simpa using Nat.mul_le_mul_left (d^2) hx) hd2
  have hdle : d ≤ m := le_trans (Nat.le_mul_self d) (by simpa [pow_two] using hdm)
  have hdwidth : 2*d*x ≤ m := by
    apply le_trans (Nat.mul_le_mul_right x (show 2*d ≤ d^2 by nlinarith)) hd2
  have hrl : 2*l*(d:ℝ) ≤ a := by
    apply (mul_le_mul_iff_left₀ hxR).mp
    have hh : 2*(d:ℝ)*x ≤ m := by exact_mod_cast hdwidth
    have hb' : (0:ℝ) ≤ b := by positivity
    have hh' : l*(2*(d:ℝ)*x) ≤ l*(k+b) :=
      mul_le_mul_of_nonneg_left (by dsimp [u,k] at hmu ⊢; linarith) hl.le
    linarith only [hh', hax]
  refine ⟨d, by omega, hdle.trans hmn, hdle.trans hmv, hrl, ?_⟩
  change W < ∑ r ∈ range d, (L r+R r)
  let s := Real.sqrt ((x:ℝ)/m)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (x:ℝ)/m := Real.sq_sqrt (by positivity)
  have hsm : 1 < ((d:ℝ)+1)*s := by
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) (by positivity)).mp
    rw [mul_pow, hs2]
    have hh : (m:ℝ) < ((d:ℝ)+1)^2*x := by exact_mod_cast hd3
    rw [← mul_div_assoc, lt_div_iff₀ hm]
    simpa using hh
  have hstart' : W^2*s^2 ≤ L 0*R 0 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hu hv)).mp
    rw [hstart, hs2, hprod]
    have hfac : (k+1-m)*(x:ℝ) ≤ (k-x)*x := by
      apply mul_le_mul_of_nonneg_right _ hxR.le
      have hh : (x:ℝ)+1 ≤ m := by exact_mod_cast (show x+1 ≤ m by omega)
      linarith
    calc
      _ = W^2*((k+1-m)*(x:ℝ)) := by field_simp
      _ ≤ W^2*((k-x)*(x:ℝ)) := mul_le_mul_of_nonneg_left hfac (sq_nonneg W)
      _ = _ := by ring
  have hpair (r : ℕ) (hr : r < d) :
      2*W*s*overlap m r ≤ L r+R r := by
    have hn := overlap_nonneg m d r hdm hr
    have hh : (W*s*overlap m r)^2 ≤ L r*R r := calc
      _ = (W^2*s^2) * overlap m r^2 := by ring
      _ ≤ (L 0*R 0)*overlap m r^2 := mul_le_mul_of_nonneg_right hstart' (sq_nonneg _)
      _ = (binPMF n p (x-1)*binPMF n p x) * (pairedMass (n+1) b p 0*overlap m r^2) := by
        dsimp [L,R,leftMass,rightMass,pairedMass]
        ring
      _ ≤ (binPMF n p (x-1)*binPMF n p x) * pairedMass (n+1) b p r :=
        mul_le_mul_of_nonneg_left (paired_lower _ _ _ _ hmn (by omega) hdm hp hq r hr)
          (mul_pos (mass_pos _ _ (by omega) hp hq) (mass_pos _ _ hxn hp hq)).le
      _ = _ := by dsimp [L,R,leftMass,rightMass,pairedMass]; ring
    apply (sq_le_sq₀ (by positivity) (add_nonneg (hrpos r (hr.trans_le hdle)).1.le
      (hrpos r (hr.trans_le hdle)).2.le)).mp
    nlinarith [sq_nonneg (L r-R r)]
  have hsum : ((d:ℝ)+1)/2 ≤ ∑ r ∈ range d, overlap m r := by
    rw [overlap_sum _ _ hmpos.ne']
    have hdR : (d:ℝ)^2 ≤ m := by exact_mod_cast hdm
    have hdR' : (2:ℝ) ≤ d := by exact_mod_cast hd1
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 3*(m:ℝ))).mp
    have hh : ((d:ℝ)*((d:ℝ)^2-1)/(3*m))*(3*m) = (d:ℝ)*((d:ℝ)^2-1) :=
      div_mul_cancel₀ _ (by positivity)
    rw [sub_mul, hh]
    by_cases he : d = 2
    · have hm5 : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
      rw [he]
      push_cast
      linarith
    · have hd3' : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      nlinarith [mul_nonneg (show 0 ≤ (d:ℝ)-3 by linarith) hm.le,
        mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (sub_nonneg.mpr hdR)]
  calc
    W < W*(((d:ℝ)+1)*s) := by simpa using mul_lt_mul_of_pos_left hsm hW
    _ = 2*W*s*(((d:ℝ)+1)/2) := by ring
    _ ≤ 2*W*s*(∑ r ∈ range d, overlap m r) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun r hr => hpair r (mem_range.mp hr)

private noncomputable def gains (n : ℕ) (a l c : ℝ) : Finset (ℕ × ℕ) :=
  ((range (n+2)) ×ˢ (range (n+1))).filter
    (fun z => c+l*z.2 ≤ a*z.1 ∧ a*z.1 < c+l*((z.2:ℝ)+1))

private noncomputable def losses (n : ℕ) (a l c : ℝ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+2))).filter
    (fun z => a*z.1 < c+l*z.2 ∧ c+l*z.2 ≤ a*((z.1:ℝ)+1))

private noncomputable def lossMass (n : ℕ) (p : ℝ) (z : ℕ × ℕ) : ℝ :=
  binPMF n p z.1 * binPMF (n+1) p z.2

private theorem mem_gains {n : ℕ} {a l c : ℝ} {x b : ℕ} :
    (x,b) ∈ gains n a l c ↔
      (x ≤ n+1 ∧ b ≤ n) ∧ c+l*b ≤ a*x ∧ a*x < c+l*((b:ℝ)+1) := by
  simp [gains, Nat.lt_succ_iff]

private theorem mem_losses {n : ℕ} {a l c : ℝ} {x y : ℕ} :
    (x,y) ∈ losses n a l c ↔
      (x ≤ n ∧ y ≤ n+1) ∧ a*x < c+l*y ∧ c+l*y ≤ a*((x:ℝ)+1) := by
  simp [losses, Nat.lt_succ_iff]

private theorem gain_row_unique {a l c : ℝ} (hl : 0 < l) {x b b' : ℕ}
    (hb : c+l*b ≤ a*x ∧ a*x < c+l*((b:ℝ)+1))
    (hb' : c+l*b' ≤ a*x ∧ a*x < c+l*((b':ℝ)+1)) :
    b = b' := by
  have ht (j j' : ℕ) (hh : j < j') : c+l*((j:ℝ)+1) ≤ c+l*j' := by
    have hc : (j:ℝ)+1 ≤ j' := by exact_mod_cast Nat.succ_le_of_lt hh
    linarith only [mul_le_mul_of_nonneg_left hc hl.le]
  rcases lt_trichotomy b b' with h | h | h
  · linarith only [ht b b' h, hb.2, hb'.1]
  · exact h
  · linarith only [ht b' b h, hb'.2, hb.1]

private theorem loss_left {n x b d r : ℕ} {a l c : ℝ}
    (hx : 0 < x) (hxn : x ≤ n) (hb : b ≤ n) (hd : d ≤ b+1)
    (hr : r < d) (hl : 0 < l) (ha : 0 < a) (hdw : 2*l*d ≤ a)
    (he : c+l*b ≤ a*x ∧ a*x < c+l*((b:ℝ)+1)) :
    (x-1,b-r) ∈ losses n a l c ∧
      a*(2*((x-1 : ℕ):ℝ)+1) < 2*(c+l*((b-r : ℕ):ℝ)) := by
  have hrb : r ≤ b := by omega
  have hrd : (r:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hr
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hrd' := mul_le_mul_of_nonneg_left hrd hl.le
  have hh : a*(2*((x:ℝ)-1)+1) < 2*(c+l*((b:ℝ)-r)) := by
    linarith only [hrd', hdw, he.2]
  rw [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one, Nat.cast_sub hrb]
  refine ⟨mem_losses.mpr ⟨⟨by omega, by omega⟩, ?_, ?_⟩, hh⟩
  · rw [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one, Nat.cast_sub hrb]
    linarith only [hh, ha]
  · rw [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one, Nat.cast_sub hrb]
    linarith only [he.1, mul_nonneg hl.le hr0]

private theorem loss_right {n x b d r : ℕ} {a l c : ℝ}
    (hxn : x ≤ n) (hb : b ≤ n) (hd : d ≤ n+1-b)
    (hr : r < d) (hl : 0 < l) (ha : 0 < a) (hdw : 2*l*d ≤ a)
    (he : c+l*b ≤ a*x ∧ a*x < c+l*((b:ℝ)+1)) :
    (x,b+1+r) ∈ losses n a l c ∧
      2*(c+l*((b+1+r : ℕ):ℝ)) ≤ a*(2*(x:ℝ)+1) := by
  have hrd : (r:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hr
  have hrd' := mul_le_mul_of_nonneg_left hrd hl.le
  have hh : 2*(c+l*((b:ℝ)+1+r)) ≤ a*(2*(x:ℝ)+1) := by
    linarith only [hrd', hdw, he.1]
  push_cast
  refine ⟨mem_losses.mpr ⟨⟨hxn, by omega⟩, ?_, ?_⟩, hh⟩
  · push_cast
    linarith only [he.2, mul_nonneg hl.le (show 0 ≤ (r:ℝ) by positivity)]
  · push_cast
    linarith only [hh, ha]

private theorem loss_nonempty (n : ℕ) {g l : ℝ} (hg : 0 < g) :
    (losses n (1+g) l (g*((n:ℝ)+1))).Nonempty := by
  let c := g*((n:ℝ)+1)
  let a := 1+g
  have ha : 0 < a := by dsimp [a]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have he : ∃ x : ℕ, c ≤ a*x := by
    refine ⟨n+1, ?_⟩
    push_cast
    dsimp [a,c]
    linarith only [show 0 ≤ (n:ℝ) by positivity]
  have hspec := Nat.find_spec he
  have hx : 0 < Nat.find he := by
    by_contra! h
    rw [show Nat.find he = 0 by omega, Nat.cast_zero, mul_zero] at hspec
    linarith
  let x := Nat.find he - 1
  have hx' : x+1 = Nat.find he := by dsimp [x]; omega
  have hmin := Nat.find_min he (show x < Nat.find he by omega)
  have hxle : Nat.find he ≤ n+1 := Nat.find_min' he (by
    push_cast
    dsimp [a,c]
    linarith only [show 0 ≤ (n:ℝ) by positivity])
  refine ⟨(x,0), mem_losses.mpr ⟨⟨by omega, by omega⟩, ?_, ?_⟩⟩
  · simpa using lt_of_not_ge hmin
  · have hh := congrArg (fun j : ℕ => (j:ℝ)) hx'
    push_cast at hh
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [hh]
    exact hspec

private theorem gains_lt_losses (n : ℕ) {g l p : ℝ}
    (hg : 0 < g) (hg' : g < 1) (hl : 0 < l) (hl' : l < 1) (hlg : l ≤ g)
    (hp : 0 < p) (hp' : p < 1) :
    (∑ z ∈ gains n (1+g) l (g*((n:ℝ)+1)), gainMass n z.1 z.2 p) <
      ∑ z ∈ losses n (1+g) l (g*((n:ℝ)+1)), lossMass n p z := by
  classical
  let a := 1+g
  let c := g*((n:ℝ)+1)
  let P := gains n a l c
  let N := losses n a l c
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : 2*l < a := by dsimp [a]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hN (z : ℕ×ℕ) (hz : z ∈ N) : 0 < lossMass n p z := by
    obtain ⟨x,y⟩ := z
    obtain ⟨⟨hx,hy⟩,_⟩ := mem_losses.mp hz
    exact mul_pos (mass_pos _ _ hx hp hp') (mass_pos _ _ hy hp hp')
  have hP (z : ℕ×ℕ) (hz : z ∈ P) :
      0 < z.1 ∧ z.1 ≤ n ∧ z.2 ≤ n ∧
        (c+l*z.2 ≤ a*z.1 ∧ a*z.1 < c+l*((z.2:ℝ)+1)) := by
    obtain ⟨x,b⟩ := z
    obtain ⟨⟨hx,hb⟩,he⟩ := mem_gains.mp hz
    have hx0 : 0 < x := by
      by_contra! h
      have hxz : x = 0 := by omega
      rw [hxz, Nat.cast_zero, mul_zero] at he
      linarith only [he.1,hc,mul_nonneg hl.le (show 0 ≤ (b:ℝ) by positivity)]
    have hx' : x ≤ n := by
      by_contra! h
      have hxe : x = n+1 := by omega
      have hb' : (b:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hb
      rw [hxe, Nat.cast_add, Nat.cast_one] at he
      dsimp [a,c] at he
      linarith only [he.2, mul_le_mul_of_nonneg_left hb' hl.le,
        mul_lt_mul_of_pos_right hl' hn]
    exact ⟨hx0,hx',hb,he⟩
  have hex (z : ℕ×ℕ) (hz : z ∈ P) : ∃ d : ℕ,
      0 < d ∧ d ≤ z.2+1 ∧ d ≤ n+1-z.2 ∧ 2*l*d ≤ a ∧
        gainMass n z.1 z.2 p < ∑ r ∈ range d,
          (leftMass n z.1 z.2 p r + rightMass n z.1 z.2 p r) := by
    obtain ⟨x,b⟩ := z
    obtain ⟨hx,hxn,hb,he⟩ := hP (x,b) hz
    have hxk : (x:ℝ) ≤ n := by exact_mod_cast hxn
    have hfar : (n:ℝ)+1-b ≤ 2*((n:ℝ)+1-x) := by
      have hh : (n:ℝ)-b < 2*((n:ℝ)+1-x) := by
        have hh' := mul_lt_mul_of_pos_right hl' (show 0 < (b:ℝ)+1 by positivity)
        have ha2 : a < 2 := by dsimp [a]; linarith
        have he' := mul_lt_mul_of_pos_right ha2 (show 0 < (n:ℝ)+1-x by linarith)
        dsimp [a,c] at he he'
        linarith only [he.2, hh',he']
      have hh' : n-b < 2*(n+1-x) := by
        have hb' : b ≤ n+1 := by omega
        apply (Nat.cast_lt (α := ℝ)).1
        push_cast [Nat.cast_sub hb, Nat.cast_sub (show x ≤ n+1 by omega)]
        linarith
      have hh'' : n+1-b ≤ 2*(n+1-x) := by omega
      have hcast : ((n+1-b : ℕ):ℝ) ≤ ((2*(n+1-x) : ℕ):ℝ) := by exact_mod_cast hh''
      push_cast [Nat.cast_sub (show b ≤ n+1 by omega), Nat.cast_sub (show x ≤ n+1 by omega)] at hcast
      exact hcast
    exact local_comparison n x b hx hxn hb hfar hp hp' hl ha'
      (by dsimp [c] at he; linarith only [he.1,mul_le_mul_of_nonneg_right hlg hn.le])
  let d (z : ℕ×ℕ) := if hz : z ∈ P then Classical.choose (hex z hz) else 0
  have hd (z : ℕ×ℕ) (hz : z ∈ P) :
      0 < d z ∧ d z ≤ z.2+1 ∧ d z ≤ n+1-z.2 ∧ 2*l*d z ≤ a ∧
        gainMass n z.1 z.2 p < ∑ r ∈ range (d z),
          (leftMass n z.1 z.2 p r + rightMass n z.1 z.2 p r) := by
    simpa [d,hz] using Classical.choose_spec (hex z hz)
  let I := P.sigma (fun z => range (d z))
  let L (i : Σ _ : ℕ×ℕ, ℕ) : ℕ×ℕ := (i.1.1-1,i.1.2-i.2)
  let R (i : Σ _ : ℕ×ℕ, ℕ) : ℕ×ℕ := (i.1.1,i.1.2+1+i.2)
  have hmem (i : Σ _ : ℕ×ℕ, ℕ) (hi : i ∈ I) : i.1 ∈ P ∧ i.2 < d i.1 := by
    simpa [I] using hi
  have hgeom (i : Σ _ : ℕ×ℕ, ℕ) (hi : i ∈ I) :
      (L i ∈ N ∧ a*(2*((L i).1:ℝ)+1) < 2*(c+l*(L i).2)) ∧
      (R i ∈ N ∧ 2*(c+l*(R i).2) ≤ a*(2*((R i).1:ℝ)+1)) := by
    obtain ⟨⟨x,b⟩,r⟩ := i
    obtain ⟨hz,hr⟩ := hmem _ hi
    obtain ⟨hx,hxn,hb,he⟩ := hP _ hz
    obtain ⟨_,hdb,hdn,hdw,_⟩ := hd _ hz
    exact ⟨loss_left hx hxn hb hdb hr hl ha hdw he, loss_right hxn hb hdn hr hl ha hdw he⟩
  have hrow (i j : Σ _ : ℕ×ℕ, ℕ) (hi : i ∈ I) (hj : j ∈ I)
      (h : i.1.1 = j.1.1) : i.1.2 = j.1.2 := by
    have hi' := (hP _ (hmem i hi).1).2.2.2
    rw [h] at hi'
    exact gain_row_unique hl hi' (hP _ (hmem j hj).1).2.2.2
  have hL : Set.InjOn L ↑I := by
    rintro ⟨⟨x,b⟩,r⟩ hi ⟨⟨x',b'⟩,r'⟩ hj he
    have hi' := hmem _ hi
    have hj' := hmem _ hj
    have hx : 0 < x := (hP _ hi'.1).1
    have hx' : 0 < x' := (hP _ hj'.1).1
    have hr : r ≤ b := lt_of_lt_of_le hi'.2 (hd _ hi'.1).2.1 |> Nat.le_of_lt_succ
    have hr' : r' ≤ b' := lt_of_lt_of_le hj'.2 (hd _ hj'.1).2.1 |> Nat.le_of_lt_succ
    change (x-1,b-r) = (x'-1,b'-r') at he
    have hxe : x = x' := by have hh := (Prod.mk.inj he).1; omega
    have hbe : b = b' := hrow _ _ hi hj hxe
    subst x'
    subst b'
    have hre : r = r' := by have hh := (Prod.mk.inj he).2; omega
    simp [hre]
  have hR : Set.InjOn R ↑I := by
    rintro ⟨⟨x,b⟩,r⟩ hi ⟨⟨x',b'⟩,r'⟩ hj he
    change (x,b+1+r) = (x',b'+1+r') at he
    have hxe := (Prod.mk.inj he).1
    have hbe : b = b' := hrow _ _ hi hj hxe
    subst x'
    subst b'
    have hre : r = r' := by have hh := (Prod.mk.inj he).2; omega
    simp [hre]
  -- The two images lie on opposite sides of the midpoint of each loss strip.
  have hdis : Disjoint (I.image L) (I.image R) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hz
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hz'
    have hi'' := (hgeom i hi).1.2
    have hj'' := (hgeom j hj).2.2
    rw [hi'] at hi''
    rw [hj'] at hj''
    exact (not_lt_of_ge hj'') hi''
  have hsub : I.image L ∪ I.image R ⊆ N := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hgeom i hi).1.1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hgeom i hi).2.1
  change (∑ z ∈ P, _) < ∑ z ∈ N, _
  by_cases hne : P.Nonempty
  · calc
      _ < ∑ z ∈ P, ∑ r ∈ range (d z), (leftMass n z.1 z.2 p r+rightMass n z.1 z.2 p r) := by
        obtain ⟨z,hz⟩ := hne
        exact sum_lt_sum (fun z hz => (hd z hz).2.2.2.2.le) ⟨z,hz,(hd z hz).2.2.2.2⟩
      _ = ∑ i ∈ I, (lossMass n p (L i)+lossMass n p (R i)) := by
        rw [sum_sigma]
        rfl
      _ = ∑ z ∈ I.image L ∪ I.image R, lossMass n p z := by
        rw [sum_add_distrib, sum_union hdis, sum_image hL, sum_image hR]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => (hN z hz).le)
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    exact sum_pos (fun z hz => hN z hz) (loss_nonempty n hg)

private noncomputable def massDerivative (n : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => -((n:ℝ)+1)*binPMF n p 0
  | j+1 => ((n:ℝ)+1)*(binPMF n p j-binPMF n p (j+1))

private theorem mass_hasDeriv (n j : ℕ) (p : ℝ) :
    HasDerivAt (fun t => binPMF (n+1) t j) (massDerivative n p j) p := by
  cases j
  · exact bin_deriv_zero n p
  · exact bin_deriv_succ n _ p

private theorem indicator_gain {a l c : ℝ} (hl : 0 ≤ l) (x b : ℕ) :
    indicator a l c x (b+1) - indicator a l c x b =
      if c+l*b ≤ a*x ∧ a*x < c+l*((b:ℝ)+1) then 1 else 0 := by
  unfold indicator
  push_cast
  by_cases h₁ : a*x < c+l*b <;> by_cases h₂ : a*x < c+l*((b:ℝ)+1)
  · simp [h₁,h₂,not_le.mpr h₁]
  · exfalso
    push Not at h₂
    linarith only [h₁,h₂,hl]
  · simp [h₁,h₂,le_of_not_gt h₁]
  · simp [h₁,h₂]

private theorem indicator_loss {a l c : ℝ} (ha : 0 ≤ a) (x y : ℕ) :
    indicator a l c (x+1) y - indicator a l c x y =
      -(if a*x < c+l*y ∧ c+l*y ≤ a*((x:ℝ)+1) then 1 else 0) := by
  unfold indicator
  push_cast
  by_cases h₁ : a*x < c+l*y <;> by_cases h₂ : a*((x:ℝ)+1) < c+l*y
  · simp [h₁,h₂,not_le.mpr h₂]
  · simp [h₁,h₂,le_of_not_gt h₂]
  · exfalso
    push Not at h₁
    linarith only [h₁,h₂,ha]
  · simp [h₁,h₂]

/-- The derivatives in the two binomial coordinates are sums of first differences.
For a threshold indicator these reduce to the masses of the gain and loss cells. -/
private theorem expectation_deriv (n : ℕ) (a l c p : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    HasDerivAt (expectation (n+1) a l c)
      (((n:ℝ)+1)*((∑ z ∈ gains n a l c, gainMass n z.1 z.2 p) -
        ∑ z ∈ losses n a l c, lossMass n p z)) p := by
  let E := indicator a l c
  let inner (t : ℝ) (x : ℕ) := ∑ y ∈ range (n+2), binPMF (n+1) t y * E x y
  let dy (x : ℕ) := ∑ b ∈ range (n+1), binPMF n p b * (E x (b+1)-E x b)
  have hY (x : ℕ) : HasDerivAt (fun t => inner t x) (((n:ℝ)+1)*dy x) p :=
    expect_deriv n (E x) p
  have hA := HasDerivAt.fun_sum (u := range (n+2)) fun x _ =>
    (mass_hasDeriv n x p).mul (hY x)
  have hfun : (fun t => ∑ x ∈ range (n+2), binPMF (n+1) t x * inner t x) =
      expectation (n+1) a l c := by
    ext t
    simp only [inner, E, expectation, mul_sum, Nat.add_assoc, Nat.reduceAdd]
  simp only [Pi.mul_apply] at hA
  rw [hfun] at hA
  apply hA.congr_deriv
  have hX := HasDerivAt.fun_sum (u := range (n+2)) fun x _ =>
    (mass_hasDeriv n x p).mul_const (inner p x)
  have hX' := expect_deriv n (inner p) p
  have hXeq := hX.unique hX'
  simp only [sum_add_distrib]
  rw [hXeq]
  have hgain : (∑ x ∈ range (n+2), binPMF (n+1) p x * (((n:ℝ)+1)*dy x)) =
      ((n:ℝ)+1)*(∑ z ∈ gains n a l c, gainMass n z.1 z.2 p) := by
    simp only [gains, sum_filter, sum_product, mul_sum]
    apply sum_congr rfl
    intro x hx
    simp only [dy, E, indicator_gain hl, mul_sum]
    apply sum_congr rfl
    intro b hb
    simp only [gainMass]
    split <;> simp_all
    ring
  have hloss : (∑ x ∈ range (n+1), binPMF n p x * (inner p (x+1)-inner p x)) =
      -(∑ z ∈ losses n a l c, lossMass n p z) := by
    simp only [losses, sum_filter, sum_product, ← sum_neg_distrib, inner,
      ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [← mul_sub]
    change binPMF n p x * (binPMF (n+1) p y *
      (indicator a l c (x+1) y - indicator a l c x y)) = _
    rw [indicator_loss ha]
    simp only [lossMass]
    split <;> simp_all
  rw [hgain, hloss]
  ring

end Proof_S_mo_478827

theorem OMA.solution : type_of% @OMA.S_mo_478827.main := by
  intro k hk g l hg hg' hl hl' hlg
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = n+1 := ⟨k-1, by omega⟩
  have eqf : OMA.S_mo_478827.f (n+1) g l =
      Proof_S_mo_478827.expectation (n+1) (1+g) l (g*((n:ℝ)+1)) := by
    funext p
    simpa using Proof_S_mo_478827.original_eq (n+1) g l p
  rw [eqf]
  have he (p : ℝ) := Proof_S_mo_478827.expectation_deriv n (1+g) l (g*((n:ℝ)+1)) p
    (by linarith) hl.le
  apply strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) 1)
  · exact (continuous_iff_continuousAt.mpr fun p => (he p).continuousAt).continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    rw [(he p).deriv]
    exact mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.mpr (Proof_S_mo_478827.gains_lt_losses n hg hg' hl hl' hlg hp.1 hp.2))
