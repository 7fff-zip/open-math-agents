import OMAStatements.S_oeis_a354246

/-!
# Hanna and Kotěšovec's secant sign changes
The two analytic estimates are the fixed-argument Fejér estimates at 2 for the
rescaled coefficients and their first differences, with Laguerre parameters 0
and −1. The other input is nonvanishing of the even derivatives of the source
function. The proof counts the unique sign change in each large phase interval.
-/


namespace Kotesovec
open Filter Topology
open scoped Classical

theorem single_increment {P : ℕ → Prop} {a b : ℕ} (h : ∃! t, a ≤ t ∧ t < b ∧ P t) :
    Nat.count P b = Nat.count P a + 1 := by
  obtain ⟨t, ⟨ha,hb,hp⟩, hu⟩ := h
  have f : (Finset.range (b-a)).filter (fun j => P (a+j)) = {t-a} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨hj,ht⟩
      have e := hu (a+j) ⟨by omega,by omega,ht⟩
      omega
    · rintro rfl
      exact ⟨by omega,by simpa [Nat.add_sub_of_le ha] using hp⟩
  conv_lhs => rw [show b=a+(b-a) by omega,Nat.count_add]
  rw [Nat.count_eq_card_filter_range (fun j => P (a+j)) (b-a),f,Finset.card_singleton]

theorem slice_location (P : ℕ → Prop) (B : ℕ → ℕ) (K : ℕ)
    (each : ∀ k, K ≤ k → ∃! t, B k ≤ t ∧ t < B (k+1) ∧ P t) :
    ∃ d : ℕ, ∀ j, B (K+j) ≤ Nat.nth P (j+d) ∧ Nat.nth P (j+d) < B (K+j+1) := by
  let d := Nat.count P (B K)
  have ct : ∀ j, Nat.count P (B (K+j)) = j+d := by
    intro j
    induction j with
    | zero => simp [d]
    | succ j ih =>
      have E := single_increment (each (K+j) (by omega))
      rw [ih] at E
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using E
  refine ⟨d, fun j => ?_⟩
  obtain ⟨t,ht,_⟩ := each (K+j) (by omega)
  constructor
  · rw [← ct j]
    exact Nat.le_nth_count' ⟨t,ht.2.2,ht.1⟩
  · apply Nat.nth_lt_of_lt_count
    have E := ct (j+1)
    simpa only [Nat.add_assoc] using (show j+d < Nat.count P (B (K+(j+1))) by omega)

theorem plus_ratio (a : ℕ) : Tendsto (fun n:ℕ => ((n+a:ℕ):ℝ)/n) atTop (𝓝 1) := by
  have H := ((tendsto_const_nhds (x := (a:ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_add 1
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [h]

theorem shifted_quadratic {B : ℕ → ℕ} {C : ℝ}
    (h : Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)^2) atTop (𝓝 C)) (k a : ℕ) :
    Tendsto (fun n : ℕ => (B (n+k) : ℝ)/((n+a:ℕ):ℝ)^2) atTop (𝓝 C) := by
  have ratio := (plus_ratio k).div (plus_ratio a) (by norm_num : (1:ℝ) ≠ 0)
  have H := (h.comp (tendsto_add_atTop_nat k)).mul (ratio.pow 2)
  norm_num at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  push_cast
  field_simp [hr.ne',show (n:ℝ)+k≠0 by positivity, show (n:ℝ)+a≠0 by positivity]

theorem quadratic_of_crossings (P : ℕ → Prop) (B : ℕ → ℕ) (C : ℝ)
    (hB : Tendsto (fun n : ℕ => (B n : ℝ)/(n:ℝ)^2) atTop (𝓝 C))
    (each : ∀ᶠ k : ℕ in atTop, ∃! t, B k ≤ t ∧ t < B (k+1) ∧ P t) :
    Tendsto (fun n:ℕ => (Nat.nth P (n-1):ℝ)/(n:ℝ)^2) atTop (𝓝 C) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp each
  obtain ⟨d,hd⟩ := slice_location P B K hK
  apply (tendsto_add_atTop_iff_nat (d+1)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted_quadratic hB K (d+1))
    (shifted_quadratic hB (K+1) (d+1))
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (show B (n+K) ≤ Nat.nth P (n+(d+1)-1) by simpa [Nat.add_comm,Nat.add_assoc] using (hd n).1)
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (show Nat.nth P (n+(d+1)-1) ≤ B (n+(K+1)) by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using (hd n).2.le)
end Kotesovec

namespace Kotesovec

theorem unique_switch (f : ℕ → ℝ) {L M N R : ℕ} (lm : L ≤ M) (mn : M ≤ N) (nr : N ≤ R)
    (start : ∀ i : ℕ, L ≤ i → i ≤ M → 0 < f i)
    (last : ∀ i : ℕ, N ≤ i → i ≤ R → f i < 0)
    (down : ∀ i : ℕ, M ≤ i → i < N → f (i+1) < f i)
    (nz : ∀ i : ℕ, L ≤ i → i ≤ R → f i ≠ 0) :
    ∃! i, L ≤ i ∧ i < R ∧ f i*f (i+1) < 0 := by
  classical
  have ex : ∃ i, M ≤ i ∧ f i < 0 := ⟨N,mn,last N le_rfl nr⟩
  let t := Nat.find ex
  have st : M ≤ t ∧ f t < 0 := Nat.find_spec ex
  have tn : t ≤ N := Nat.find_min' ex ⟨mn,last N le_rfl nr⟩
  have mt : M < t := lt_of_le_of_ne st.1 (by
    rintro h; exact (start M lm le_rfl).not_gt (h ▸ st.2))
  have pos (i) (li : L ≤ i) (it : i < t) : 0 < f i := by
    by_cases e : i ≤ M
    · exact start i li e
    · refine lt_of_le_of_ne (le_of_not_gt fun hi => ?_) (nz i li (by omega)).symm
      exact it.not_ge (Nat.find_min' ex ⟨by omega,hi⟩)
  have neg (i) (ti : t ≤ i) (ir : i ≤ R) : f i < 0 := by
    by_cases hi : N ≤ i
    · exact last i hi ir
    · induction i, ti using Nat.le_induction with
      | base => exact st.2
      | succ i ti ih => exact (down i (by omega) (by omega)).trans (ih (by omega) (by omega))
  refine ⟨t-1,⟨by omega,by omega,?_⟩,?_⟩
  · have h := mul_neg_of_pos_of_neg (pos (t-1) (by omega) (by omega)) st.2
    simpa [Nat.sub_add_cancel (show 1 ≤ t by omega)] using h
  · rintro i ⟨li,ir,hi⟩
    by_contra! ne
    rcases lt_or_gt_of_ne ne with lo|lo
    · exact hi.not_ge (mul_nonneg (pos i li (by omega)).le (pos (i+1) (by omega) (by omega)).le)
    · exact hi.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg i (by omega) (by omega)).le (neg (i+1) (by omega) (by omega)).le)
end Kotesovec
namespace OMA.R_oeis_a354246_R1
open OMA.S_oeis_a354246 Filter Topology Real

/-- Nonvanishing of all source even derivatives, which are odd integers. -/
def H1 : Prop := ∀ n, A n ≠ 0

/-- Leading fixed-argument Fejér estimates for coefficients and first differences. -/
def H2 : Prop :=
  let coeff (n : ℕ) : ℝ := A (n-1)*((π/2)^(2*(n-2))/((2*(n-2)).factorial:ℝ))
  let angle (n : ℕ) : ℝ := √(8*(n:ℝ))+π/4-π/2
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
  Tendsto (fun n:ℕ => (n:ℝ)^(1/4:ℝ)*coeff n-c*cos (angle n)) atTop (𝓝 0) ∧
  Tendsto (fun n:ℕ => (n:ℝ)^(3/4:ℝ)*(coeff n-coeff (n-1))+d*sin (angle n)) atTop (𝓝 0)

end OMA.R_oeis_a354246_R1

namespace OMA.R_oeis_a354246_R1
open OMA.S_oeis_a354246 Filter Topology Real
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354246.main := by
  classical

  let baseBoundary (k : ℕ) (s : ℝ) := ⌊(π^2/8)*((k:ℝ)+s)^2⌋₊
  let baseAngle (n : ℕ) := √(8*(n:ℝ)) + π/4
  let baseMargin := cos (7*π/16)
  have baseMarginPos : 0 < baseMargin := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

  have baseCosMargin {x : ℝ} (hl : -(7*π/16)  ≤  x) (hu : x  ≤  7*π/16) : baseMargin  ≤  cos x := by
    rw [←Real.cos_abs]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (abs_le.mpr ⟨hl,hu⟩)

  have baseBoundaryMono (k : ℕ) {a b:ℝ} (ha : 0  ≤  a) (hab : a  ≤  b) : baseBoundary k a  ≤  baseBoundary k b := by
    unfold baseBoundary
    gcongr

  have baseBoundaryNext (k : ℕ) : baseBoundary (k+1) 0 = baseBoundary k 1 := by
    simp [baseBoundary]

  have baseAngleHi {s : ℝ} {n k : ℕ} (hs : 0 ≤ s) (hn : n  ≤  baseBoundary k s) :
      baseAngle n - k*π  ≤  (s+1/4)*π := by
    have h := (show (n:ℝ)  ≤  baseBoundary k s by exact_mod_cast hn).trans (Nat.floor_le (by positivity))
    have q : √(8*(n:ℝ))  ≤  ((k:ℝ)+s)*π := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith only [h]⟩
    dsimp [baseAngle]; linarith

  have baseAngleLo {s : ℝ} {n k : ℕ} (hk : 100 ≤ k) (hs : 0 ≤ s) (hn : baseBoundary k s  ≤  n) :
      (s+1/4-1/32)*π  ≤  baseAngle n-k*π := by
    let a := (k:ℝ)+s
    have ha : 100 ≤ a := by dsimp [a]; exact (show (100:ℝ)  ≤  k by exact_mod_cast hk).trans (by linarith)
    have hn' : (baseBoundary k s : ℝ)  ≤  n := by exact_mod_cast hn
    have hh : (π^2/8)*a^2  <  (n:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le (add_le_add hn' le_rfl)
    have hp : 9  ≤  π^2 := by nlinarith [Real.pi_gt_three]
    have baseMargin' : 8  ≤  π^2*(2*a/32-1/1024) := calc
      8  ≤  9*(2*(100:ℝ)/32-1/1024) := by norm_num
      _  ≤  _ := by gcongr
    have q : (a-1/32)*π  ≤  √(8*(n:ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hh,baseMargin']
    dsimp [a,baseAngle] at q ⊢
    linarith

  have baseBoundaryAsym : Tendsto (fun n:ℕ => (baseBoundary n 0:ℝ)/(n:ℝ)^2) atTop (𝓝 (π^2/8)) := by
    have ht : Tendsto (fun n:ℕ => (n:ℝ)^2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have A := (tendsto_const_nhds (x:=π^2/8) (f:=atTop (α:=ℕ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
    rw [sub_zero] at A
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := Nat.lt_floor_add_one ((π^2/8)*(n:ℝ)^2)
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      simp only [baseBoundary,add_zero]
      apply (le_div_iff₀ (by positivity)).2
      field_simp [hp.ne'] at *
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      apply (div_le_iff₀ (by positivity)).2
      simpa [baseBoundary] using Nat.floor_le (by positivity : 0 ≤ (π^2/8)*(n:ℝ)^2)

  let boundary (k : ℕ) (s : ℝ) := baseBoundary k (s+1/2)
  let angle (n : ℕ) := baseAngle n-π/2
  let margin := baseMargin

  have boundary_mono (k : ℕ) {a b:ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : boundary k a ≤ boundary k b :=
    baseBoundaryMono k (by linarith) (by linarith)

  have boundary_next (k : ℕ) : boundary (k+1) 0 = boundary k 1 := by
    simp [boundary,baseBoundary,add_assoc]

  have angle_hi {s : ℝ} {n k : ℕ} (hs : 0 ≤ s) (hn : n ≤ boundary k s) :
      angle n - k*π ≤ (s+1/4)*π := by
    have a := baseAngleHi (s:=s+1/2) (by linarith) hn
    dsimp [angle]; linarith

  have angle_lo {s : ℝ} {n k : ℕ} (hk : 100 ≤ k) (hs : 0 ≤ s) (hn : boundary k s ≤ n) :
      (s+1/4-1/32)*π ≤ angle n-k*π := by
    have a := baseAngleLo (s:=s+1/2) hk (by linarith) hn
    dsimp [angle]; linarith

  have boundary_asym : Tendsto (fun n:ℕ => (boundary n 0:ℝ)/(n:ℝ)^2) atTop (𝓝 (π^2/8)) := by
    have h := baseBoundaryAsym
    have h' := Kotesovec.shifted_quadratic h 1 0
    simp only [Nat.add_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
    · filter_upwards with n
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast baseBoundaryMono n (a:=0) (b:=0+1/2) (by norm_num) (by norm_num)
    · filter_upwards with n
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [baseBoundaryNext]
      exact_mod_cast baseBoundaryMono n (a:=0+1/2) (b:=1) (by norm_num) (by norm_num)

  have cos_rot (k n : ℕ) : (-1:ℝ)^k * cos (angle n) = cos (angle n-k*π) := by
    conv_lhs => rw [show angle n = angle n-k*π + k*π by ring]
    rw [cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or (R:=ℝ) k with h|h  <;> rw [h]  <;> ring

  have sin_rot (k n : ℕ) : (-1:ℝ)^k * sin (angle n) = sin (angle n-k*π) := by
    conv_lhs => rw [show angle n = angle n-k*π + k*π by ring,sin_add_nat_mul_pi]
    rcases neg_one_pow_eq_or (R:=ℝ) k with h|h  <;> rw [h]  <;> ring

  have sector (f : ℕ → ℝ) (hnz : ∀ n, f n ≠ 0) (k : ℕ) (hk : 100  ≤  k)
      (pointwise : ∀ n, boundary k 0  ≤  n →
        (margin  ≤  (-1:ℝ)^k * cos (angle n) → 0  <  (-1:ℝ)^k*f n) ∧
        ((-1:ℝ)^k * cos (angle n)  ≤  -margin → (-1:ℝ)^k*f n  <  0) ∧
        (margin  ≤  (-1:ℝ)^k * sin (angle n) → (-1:ℝ)^k*(f n - f (n-1))  <  0)) :
      ∃! i, boundary k 0  ≤  i ∧ i  <  boundary (k+1) 0 ∧ f i*f (i+1) < 0 := by
    let L := boundary k 0
    let M := boundary k (1/8)
    let N := boundary k (3/8)
    let R := boundary (k+1) 0
    have lm : L ≤ M := boundary_mono k (by norm_num) (by norm_num)
    have mn : M ≤ N := boundary_mono k (by norm_num) (by norm_num)
    have nr : N ≤ R := by dsimp [N,R];rw [boundary_next];exact boundary_mono k (by norm_num) (by norm_num)
    let g n := (-1:ℝ)^k*f n
    have left (i) (li : L ≤ i) (im : i ≤ M) : 0 < g i := by
      apply (pointwise i li).1
      rw [cos_rot]
      have A := angle_lo (s:=0) hk (by norm_num) li
      have B := angle_hi (s:=1/8) (by norm_num) im
      exact baseCosMargin (by linarith [pi_pos]) (by linarith [pi_pos])
    have right (i) (ni : N ≤ i) (ir : i ≤ R) : g i < 0 := by
      apply (pointwise i (lm.trans (mn.trans ni))).2.1
      rw [cos_rot]
      have A := angle_lo (s:=3/8) hk (by norm_num) ni
      have B : angle i - k*π  ≤  (1+1/4)*π := by
        apply angle_hi (by norm_num)
        simpa [R,boundary_next] using ir
      have C := baseCosMargin (x:=angle i-k*π-π) (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [Real.cos_sub_pi] at C
      linarith only [C]
    have down (i) (mi : M ≤ i) (in' : i < N) : g (i+1) < g i := by
      have A := angle_lo (s:=1/8) hk (by norm_num) (show M ≤ i+1 by omega)
      have B := angle_hi (s:=3/8) (by norm_num) (show i+1 ≤ N by omega)
      have C := baseCosMargin (x:=π/2 - (angle (i+1)-k*π)) (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [Real.cos_pi_div_two_sub,←sin_rot] at C
      have G := (pointwise (i+1) (by omega)).2.2 C
      simp only [Nat.add_sub_cancel, mul_sub] at G
      exact sub_neg.mp G
    have ht := Kotesovec.unique_switch g lm mn nr left right down (fun i _ _ => mul_ne_zero (by simp) (hnz i))
    have eqp (i) : g i*g (i+1) = f i*f (i+1) := by
      dsimp [g]
      rcases neg_one_pow_eq_or (R:=ℝ) k with h|h  <;> rw [h]  <;> ring
    simpa only [eqp,L,R] using ht
  let scale (j : ℕ) : ℝ := (π/2)^(2*j)/((2*j).factorial:ℝ)
  let coeff (n : ℕ) : ℝ := A (n-1)*scale (n-2)

  have scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

  have source_switch {n : ℕ} (hn : 2 ≤ n) (h0 : A n ≠ 0) (h1 : A (n-1) ≠ 0) :
      P n ↔ coeff n*coeff (n+1)<0 := by
    simp only [P, show n≠1 by omega, false_or, hn, true_and]
    have eq : coeff n*coeff (n+1) = (A n*A (n-1))*(scale (n-2)*scale (n+1-2)) := by
      simp [coeff];ring
    rw [eq, ← zero_mul (scale (n-2)*scale (n+1-2)), mul_lt_mul_iff_left₀ (mul_pos (scale_pos _) (scale_pos _))]
    rcases lt_or_gt_of_ne h0 with a|a <;> rcases lt_or_gt_of_ne h1 with b|b
    · simp [sign_eq_neg_one_iff.mpr a,sign_eq_neg_one_iff.mpr b,not_lt_of_ge (mul_pos_of_neg_of_neg a b).le]
    · simp [sign_eq_neg_one_iff.mpr a,sign_eq_one_iff.mpr b,mul_neg_of_neg_of_pos a b]
    · simp [sign_eq_one_iff.mpr a,sign_eq_neg_one_iff.mpr b,mul_neg_of_pos_of_neg a b]
    · simp [sign_eq_one_iff.mpr a,sign_eq_one_iff.mpr b,not_lt_of_ge (mul_pos a b).le]

  have analytic_crossings (f : ℕ → ℝ) (hnz : ∀ n, f n ≠ 0)
      {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
      (first : Tendsto (fun n:ℕ => (n:ℝ)^(1/4:ℝ)*f n-c*cos (angle n)) atTop (𝓝 0))
      (second : Tendsto (fun n:ℕ => (n:ℝ)^(3/4:ℝ)*(f n-f (n-1))+d*sin (angle n)) atTop (𝓝 0)) :
      ∀ᶠ k:ℕ in atTop, ∃! i, boundary k 0 ≤ i ∧ i < boundary (k+1) 0 ∧ f i*f (i+1) < 0 := by
    have e1 := (tendsto_order.mp first).1 (-c*margin) (by nlinarith [mul_pos hc baseMarginPos])
    have e2 := (tendsto_order.mp first).2 (c*margin) (mul_pos hc baseMarginPos)
    have e3 := (tendsto_order.mp second).1 (-d*margin) (by nlinarith [mul_pos hd baseMarginPos])
    have e4 := (tendsto_order.mp second).2 (d*margin) (mul_pos hd baseMarginPos)
    obtain ⟨k0,hk0⟩ := eventually_atTop.mp (((e1.and e2).and e3).and e4)
    filter_upwards [eventually_ge_atTop (max 100 k0)] with k hk
    apply sector f hnz k (by omega)
    intro n hn
    have kk : k ≤ boundary k 0 := by
      suffices k ≤ baseBoundary k 0 from this.trans (baseBoundaryMono k (by norm_num) (by norm_num))
      unfold baseBoundary
      apply Nat.le_floor
      simp only [add_zero]
      have p : 8 ≤ π^2 := by nlinarith [pi_gt_three]
      have kp : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      calc (k:ℝ) ≤ 1*(k:ℝ)^2 := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ k) (sub_nonneg.mpr kp)]
           _ ≤ _ := by gcongr;linarith
    obtain ⟨⟨⟨a,b⟩,g⟩,h⟩ := hk0 n (by omega)
    have p3 : 0 < (n:ℝ)^(1/4:ℝ) := by
      have : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have p5 : 0 < (n:ℝ)^(3/4:ℝ) := by
      have : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    try dsimp at a b g h
    rcases neg_one_pow_eq_or (R:=ℝ) k with e|e
    · simp only [e,one_mul]
      refine ⟨fun l => pos_of_mul_pos_right ?_ p3.le,fun l => neg_of_mul_neg_right ?_ p3.le,fun l => neg_of_mul_neg_right ?_ p5.le⟩
      · nlinarith only [a,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [b,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [h,mul_le_mul_of_nonneg_left l hd.le]
    · simp only [e,neg_one_mul]
      refine ⟨fun l => neg_pos.mpr (neg_of_mul_neg_right ?_ p3.le),fun l => neg_lt_zero.mpr (pos_of_mul_pos_right ?_ p3.le),fun l => neg_lt_zero.mpr (pos_of_mul_pos_right ?_ p5.le)⟩
      · nlinarith only [b,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [a,mul_le_mul_of_nonneg_left l hc.le]
      · nlinarith only [g,mul_le_mul_of_nonneg_left l hd.le]
  intro hn
  rintro ⟨c,d,hc,hd,hf,hs⟩
  have nz (n) : coeff n ≠ 0 := mul_ne_zero (hn _) (scale_pos _).ne'
  apply Kotesovec.quadratic_of_crossings P (fun k=>boundary k 0) (π^2/8) boundary_asym
  filter_upwards [analytic_crossings coeff nz hc hd hf hs,eventually_ge_atTop 3] with k h hk
  have bound : 2 ≤ boundary k 0 := by
    unfold boundary baseBoundary
    apply Nat.le_floor
    have kp : 3 ≤ (k:ℝ) := by exact_mod_cast hk
    have pp : 1 ≤ π^2/8 := by nlinarith [pi_gt_three]
    calc (2:ℝ) ≤ 1*((k:ℝ)+(0+1/2))^2 := by nlinarith [sq_nonneg ((k:ℝ)-3)]
         _ ≤ _ := by gcongr
  apply (existsUnique_congr (p:=fun i => boundary k 0 ≤ i ∧ i < boundary (k+1) 0 ∧ coeff i*coeff (i+1)<0) ?_).mp h
  intro i
  by_cases hi : boundary k 0 ≤ i
  · simp only [hi,true_and,source_switch (bound.trans hi) (hn _) (hn _)]
  · simp [hi]
end OMA.R_oeis_a354246_R1
