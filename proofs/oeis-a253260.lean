import OMAStatements.S_oeis_a253260
import Mathlib

namespace OMA.A253260

open Finset

lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ e ∈ range n, (f (2 * e) + f (2 * e + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

def ZF (d : ℕ) (a c : ℤ) (s : ℕ) : ℤ := ∑ e ∈ range (s + 1),
  (Nat.choose (2 * s + 1) (2 * e) : ℤ) * a ^ (2 * s + 1 - 2 * e) * c ^ (2 * e) * ((d : ℤ) + 1) ^ (s - e) * (d : ℤ) ^ e

def YF (d : ℕ) (a c : ℤ) (s : ℕ) : ℤ := ∑ e ∈ range (s + 1),
  (Nat.choose (2 * s + 1) (2 * e + 1) : ℤ) * a ^ (2 * s - 2 * e) * c ^ (2 * e + 1) * ((d : ℤ) + 1) ^ (s - e) * (d : ℤ) ^ e

lemma bin (d : ℕ) (a c : ℤ) (s : ℕ) :
    ((a : ℝ) * Real.sqrt (d + 1) + c * Real.sqrt d) ^ (2 * s + 1)
      = (ZF d a c s : ℝ) * Real.sqrt (d + 1) + (YF d a c s : ℝ) * Real.sqrt d := by
  have h1 : Real.sqrt (d + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  rw [add_comm, add_pow, show 2 * s + 1 + 1 = 2 * (s + 1) by ring, sum_range_even_odd]
  unfold ZF YF
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have he' : e ≤ s := by simpa [Nat.lt_succ_iff] using he
  have e1 : 2 * s + 1 - 2 * e = 2 * (s - e) + 1 := by omega
  have e3 : 2 * s - 2 * e = 2 * (s - e) := by omega
  rw [e1, e3]
  have p1 : ((c : ℝ) * Real.sqrt d) ^ (2 * e) = (c : ℝ) ^ (2 * e) * (d : ℝ) ^ e := by
    rw [mul_pow, pow_mul, pow_mul, h2]
  have p2 : ((a : ℝ) * Real.sqrt (d + 1)) ^ (2 * (s - e) + 1)
      = (a : ℝ) ^ (2 * (s - e) + 1) * ((d : ℝ) + 1) ^ (s - e) * Real.sqrt (d + 1) := by
    rw [mul_pow, pow_succ (Real.sqrt _), pow_mul (Real.sqrt _), h1]; ring
  have p3 : ((c : ℝ) * Real.sqrt d) ^ (2 * e + 1)
      = (c : ℝ) ^ (2 * e + 1) * (d : ℝ) ^ e * Real.sqrt d := by
    rw [mul_pow, pow_succ (Real.sqrt _), pow_mul (Real.sqrt _), h2]; ring
  have p4 : ((a : ℝ) * Real.sqrt (d + 1)) ^ (2 * (s - e))
      = (a : ℝ) ^ (2 * (s - e)) * ((d : ℝ) + 1) ^ (s - e) := by
    rw [mul_pow, pow_mul, pow_mul, h1]
  rw [p1, p2, p3, p4]
  ring

lemma irr_sqrt (d : ℕ) (hd : 1 ≤ d) : Irrational (Real.sqrt ((d : ℝ) * (d + 1))) := by
  refine irrational_nrt_of_notint_nrt 2 ((d : ℤ) * (d + 1)) ?_ ?_ (by norm_num)
  · rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  · rintro ⟨z, hz⟩
    have hz0 : (0 : ℝ) ≤ z := hz ▸ Real.sqrt_nonneg _
    have hz2 : (z : ℝ) ^ 2 = (d : ℝ) * (d + 1) := by
      rw [← hz, Real.sq_sqrt (by positivity)]
    have hz3 : z ^ 2 = (d : ℤ) * (d + 1) := by exact_mod_cast hz2
    have hz0' : 0 ≤ z := by exact_mod_cast hz0
    have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
    by_cases h : z ≤ d
    · nlinarith
    · nlinarith

lemma li (d : ℕ) (hd : 1 ≤ d) (x y : ℤ)
    (h : (x : ℝ) * Real.sqrt (d + 1) + y * Real.sqrt d = 0) : x = 0 ∧ y = 0 := by
  have h1 : Real.sqrt (d + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hm : Real.sqrt ((d : ℝ) * (d + 1)) = Real.sqrt d * Real.sqrt (d + 1) :=
    Real.sqrt_mul (by positivity) _
  by_cases hy : y = 0
  · subst hy
    simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_zero] at h
    refine ⟨?_, rfl⟩
    rcases h with h | h
    · exact_mod_cast h
    · have : (0 : ℝ) < Real.sqrt (d + 1) := Real.sqrt_pos.2 (by positivity)
      linarith
  · exfalso
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    have key : Real.sqrt ((d : ℝ) * (d + 1)) = -((x : ℝ) * (d + 1)) / y := by
      rw [hm, eq_div_iff hy']
      have : (x : ℝ) * Real.sqrt (d + 1) * Real.sqrt (d + 1) + y * Real.sqrt d * Real.sqrt (d + 1) = 0 := by
        rw [← add_mul, h, zero_mul]
      have h3 : Real.sqrt (d + 1) * Real.sqrt (d + 1) = (d : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
      linear_combination this - (x : ℝ) * h3
    apply irr_sqrt d hd
    refine ⟨(-((x : ℚ) * (d + 1)) / y), ?_⟩
    rw [key]; push_cast; rfl


noncomputable def eps (d : ℕ) : ℝ := Real.sqrt (d + 1) + Real.sqrt d

lemma sq1 (d : ℕ) : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
lemma sq2 (d : ℕ) : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)

lemma eps_pos (d : ℕ) : 0 < eps d := by
  unfold eps
  have : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have := Real.sqrt_nonneg (d : ℝ)
  linarith

lemma eps_inv (d : ℕ) : (eps d)⁻¹ = Real.sqrt (d + 1) - Real.sqrt d := by
  apply inv_eq_of_mul_eq_one_right
  unfold eps
  nlinarith [sq1 d, sq2 d]

lemma conj_bin (d : ℕ) (s : ℕ) : ZF d 1 (-1) s = ZF d 1 1 s ∧ YF d 1 (-1) s = - YF d 1 1 s := by
  constructor
  · unfold ZF
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [pow_mul, neg_one_sq]; simp
  · unfold YF
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [pow_succ, pow_mul, neg_one_sq]; simp

lemma norm_ZY (d s : ℕ) :
    ((d : ℤ) + 1) * ZF d 1 1 s ^ 2 - d * YF d 1 1 s ^ 2 = 1 := by
  have h1 := bin d 1 1 s
  have h2 := bin d 1 (-1) s
  obtain ⟨c1, c2⟩ := conj_bin d s
  rw [c1, c2] at h2
  push_cast at h1 h2
  have h3 : ((Real.sqrt (d + 1) + Real.sqrt d) * (Real.sqrt (d + 1) - Real.sqrt d)) ^ (2 * s + 1) = 1 := by
    have : (Real.sqrt ((d : ℝ) + 1) + Real.sqrt d) * (Real.sqrt (d + 1) - Real.sqrt d) = 1 := by
      nlinarith [sq1 d, sq2 d]
    rw [this, one_pow]
  rw [mul_pow] at h3
  have h4 : (1 * Real.sqrt ((d : ℝ) + 1) + -1 * Real.sqrt d) = Real.sqrt (d + 1) - Real.sqrt d := by ring
  have h5 : (1 * Real.sqrt ((d : ℝ) + 1) + 1 * Real.sqrt d) = Real.sqrt (d + 1) + Real.sqrt d := by ring
  rw [h4] at h2; rw [h5] at h1
  rw [h1, h2] at h3
  have : (((d : ℤ) + 1) * ZF d 1 1 s ^ 2 - d * YF d 1 1 s ^ 2 : ℤ) = 1 := by
    have : (((d : ℝ) + 1) * (ZF d 1 1 s : ℝ) ^ 2 - d * (YF d 1 1 s : ℝ) ^ 2) = 1 := by
      nlinarith [sq1 d, sq2 d]
    exact_mod_cast this
  exact this


lemma eps_pow (d s : ℕ) : eps d ^ (2 * s + 1)
    = (ZF d 1 1 s : ℝ) * Real.sqrt (d + 1) + (YF d 1 1 s : ℝ) * Real.sqrt d := by
  have := bin d 1 1 s
  push_cast at this
  unfold eps
  rw [← this]; ring_nf

lemma step_id (d : ℕ) (Z Y Z' Y' : ℤ) (hZ : Z' = (2 * d + 1) * Z - 2 * d * Y)
    (hY : Y' = (2 * d + 1) * Y - 2 * (d + 1) * Z) :
    (Z : ℝ) * Real.sqrt (d + 1) + Y * Real.sqrt d
      = ((Z' : ℝ) * Real.sqrt (d + 1) + Y' * Real.sqrt d) * eps d ^ 2 := by
  have hu := sq1 d
  have hv := sq2 d
  have hZ' : (Z' : ℝ) = (2 * d + 1) * Z - 2 * d * Y := by rw [hZ]; push_cast; ring
  have hY' : (Y' : ℝ) = (2 * d + 1) * Y - 2 * (d + 1) * Z := by rw [hY]; push_cast; ring
  rw [hZ', hY']
  unfold eps
  generalize Real.sqrt ((d : ℝ) + 1) = u at *
  generalize Real.sqrt (d : ℝ) = v at *
  have e1 : (Z : ℝ) * u + Y * v = Z * u + Y * v := rfl
  linear_combination (-(((2 * d + 1) * Z - 2 * d * Y : ℝ)) * u - 2 * ((2 * d + 1) * Z - 2 * d * Y) * v - ((2 * d + 1) * Y - 2 * (d + 1) * Z) * v) * hu + (-(((2 * d + 1) * Z - 2 * d * Y : ℝ)) * u - 2 * ((2 * d + 1) * Y - 2 * (d + 1) * Z) * u - ((2 * d + 1) * Y - 2 * (d + 1) * Z) * v) * hv


lemma descent (d : ℕ) (hd : 1 ≤ d) : ∀ n : ℕ, ∀ Z Y : ℤ, 1 ≤ Z → Z ≤ n →
    ((d : ℤ) + 1) * Z ^ 2 - d * Y ^ 2 = 1 →
    ∃ i : ℤ, Odd i ∧ (Z : ℝ) * Real.sqrt (d + 1) + Y * Real.sqrt d = eps d ^ i := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hε := eps_pos d
  intro n
  induction n with
  | zero => intro Z Y h1 h2; omega
  | succ n ih =>
    have core : ∀ Z Y : ℤ, 1 ≤ Z → Z ≤ (n + 1 : ℕ) → ((d : ℤ) + 1) * Z ^ 2 - d * Y ^ 2 = 1 → 0 ≤ Y →
        ∃ i : ℤ, Odd i ∧ (Z : ℝ) * Real.sqrt (d + 1) + Y * Real.sqrt d = eps d ^ i := by
      intro Z Y h1 h2 h3 hY
      by_cases hZ1 : Z = 1
      · subst hZ1
        have hY2 : Y ^ 2 = 1 := by
          have : (d : ℤ) * (Y ^ 2 - 1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · omega
          · linarith
        have hY1 : Y = 1 := by
          have : Y = 0 ∨ 1 ≤ Y := by omega
          rcases this with h | h
          · subst h; simp at hY2
          · nlinarith
        subst hY1
        refine ⟨1, odd_one, ?_⟩
        simp [eps]
      · have hZ2 : 2 ≤ Z := by omega
        have hYZ : Z < Y := by
          by_contra hc
          have h4 : Y ^ 2 ≤ Z ^ 2 := by nlinarith
          have h5 : (d : ℤ) * Y ^ 2 ≤ d * Z ^ 2 := mul_le_mul_of_nonneg_left h4 (by omega)
          nlinarith
        set Z' := (2 * (d : ℤ) + 1) * Z - 2 * d * Y with hZ'
        set Y' := (2 * (d : ℤ) + 1) * Y - 2 * (d + 1) * Z with hY'
        have hpos : 0 < Z' := by
          have : 0 < (2 * (d : ℤ) + 1) ^ 2 * Z ^ 2 - (2 * d * Y) ^ 2 := by nlinarith
          nlinarith
        have hlt : Z' < Z := by nlinarith
        have heq : ((d : ℤ) + 1) * Z' ^ 2 - d * Y' ^ 2 = 1 := by
          rw [hZ', hY']; nlinarith
        obtain ⟨i, hi, hi2⟩ := ih Z' Y' (by omega) (by omega) heq
        refine ⟨i + 2, hi.add_even even_two, ?_⟩
        rw [step_id d Z Y Z' Y' rfl rfl, hi2, zpow_add₀ hε.ne']
        norm_num
    intro Z Y h1 h2 h3
    by_cases hY : 0 ≤ Y
    · exact core Z Y h1 h2 h3 hY
    · obtain ⟨i, hi, hi2⟩ := core Z (-Y) h1 h2 (by rw [neg_sq]; exact h3) (by omega)
      refine ⟨-i, hi.neg, ?_⟩
      rw [zpow_neg, ← hi2]
      symm
      apply inv_eq_of_mul_eq_one_right
      have h3' : (((d : ℝ) + 1) * (Z : ℝ) ^ 2 - d * (Y : ℝ) ^ 2) = 1 := by exact_mod_cast h3
      push_cast
      nlinarith [sq1 d, sq2 d]


lemma eps_gt_one (d : ℕ) (hd : 1 ≤ d) : 1 < eps d := by
  unfold eps
  have h1 : (1 : ℝ) < Real.sqrt ((d : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := Real.sqrt_nonneg (d : ℝ)
  linarith

lemma classify (d : ℕ) (hd : 1 ≤ d) (Z Y : ℕ) (hZ : 1 ≤ Z) (hY : 1 ≤ Y)
    (h : ((d : ℤ) + 1) * (Z : ℤ) ^ 2 - d * (Y : ℤ) ^ 2 = 1) :
    ∃ s : ℕ, (Z : ℤ) = ZF d 1 1 s ∧ (Y : ℤ) = YF d 1 1 s := by
  obtain ⟨i, hi, hi2⟩ := descent d hd Z (Z : ℤ) Y (by exact_mod_cast hZ) (by simp) h
  have hg := eps_gt_one d hd
  have hu : (1 : ℝ) < Real.sqrt ((d : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpos : (1 : ℝ) < (Z : ℝ) * Real.sqrt (d + 1) + (Y : ℝ) * Real.sqrt d := by
    have : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    have := Real.sqrt_nonneg (d : ℝ)
    nlinarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]
  have hi0 : 0 < i := by
    by_contra hc
    have : eps d ^ i < 1 := zpow_lt_one_of_neg₀ hg (by obtain ⟨k, hk⟩ := hi; omega)
    push_cast at hi2
    linarith
  obtain ⟨k, hk⟩ := hi
  have hk0 : 0 ≤ k := by omega
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = s := ⟨k.toNat, by omega⟩
  refine ⟨s, ?_⟩
  have e1 : (eps d) ^ i = eps d ^ (2 * s + 1) := by
    rw [hk]; rw [show (2 * (s : ℤ) + 1) = ((2 * s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e1, eps_pow] at hi2
  push_cast at hi2
  have := li d hd ((Z : ℤ) - ZF d 1 1 s) ((Y : ℤ) - YF d 1 1 s) (by push_cast; linarith)
  omega


lemma mul_index (d : ℕ) (hd : 1 ≤ d) (s t : ℕ) :
    ZF d 1 1 (2 * s * t + s + t) = ZF d (ZF d 1 1 s) (YF d 1 1 s) t ∧
    YF d 1 1 (2 * s * t + s + t) = YF d (ZF d 1 1 s) (YF d 1 1 s) t := by
  have h1 := eps_pow d (2 * s * t + s + t)
  have h2 : eps d ^ (2 * (2 * s * t + s + t) + 1) = (eps d ^ (2 * s + 1)) ^ (2 * t + 1) := by
    rw [← pow_mul]; congr 1; ring
  rw [h2, eps_pow d s] at h1
  have h3 := bin d (ZF d 1 1 s) (YF d 1 1 s) t
  rw [h3] at h1
  have := li d hd (ZF d (ZF d 1 1 s) (YF d 1 1 s) t - ZF d 1 1 (2 * s * t + s + t))
    (YF d (ZF d 1 1 s) (YF d 1 1 s) t - YF d 1 1 (2 * s * t + s + t)) (by push_cast; linarith)
  omega

def YQ (d : ℕ) (a c : ℤ) (t : ℕ) : ℤ := ∑ e ∈ range (t + 1),
  (Nat.choose (2 * t + 1) (2 * e + 1) : ℤ) * a ^ (2 * t - 2 * e) * c ^ (2 * e) * ((d : ℤ) + 1) ^ (t - e) * (d : ℤ) ^ e

lemma YF_eq (d : ℕ) (a c : ℤ) (t : ℕ) : YF d a c t = c * YQ d a c t := by
  unfold YF YQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [pow_succ]; ring

lemma YQ_ge (d : ℕ) (a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (t : ℕ) :
    (2 * t + 1 : ℤ) * a ^ (2 * t) * ((d : ℤ) + 1) ^ t ≤ YQ d a c t := by
  unfold YQ
  have hnn : ∀ e ∈ range (t + 1), 0 ≤ (Nat.choose (2 * t + 1) (2 * e + 1) : ℤ) * a ^ (2 * t - 2 * e) * c ^ (2 * e) * ((d : ℤ) + 1) ^ (t - e) * (d : ℤ) ^ e := by
    intro e _
    positivity
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.succ_pos t)))
  simp

lemma Y_gt_one (d : ℕ) (s : ℕ) (hs : 1 ≤ s) : 1 < YF d 1 1 s := by
  rw [YF_eq]
  have := YQ_ge d 1 1 (by norm_num) (by norm_num) s
  simp at this
  have h2 : (1 : ℤ) ≤ ((d : ℤ) + 1) ^ s := one_le_pow₀ (by omega)
  have h3 : (3 : ℤ) ≤ 2 * s + 1 := by omega
  nlinarith


def TT (d u e : ℕ) : ℤ := (Nat.choose (2 * u + 1) (2 * e) : ℤ) * ((d : ℤ) + 1) ^ (u - e) * (d : ℤ) ^ e

lemma ZF_split (d u : ℕ) : ZF d 1 1 u = (∑ e ∈ range u, TT d u e) + (2 * u + 1 : ℤ) * (d : ℤ) ^ u := by
  unfold ZF
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold TT; simp
  · have : (Nat.choose (2 * u + 1) (2 * u) : ℤ) = 2 * u + 1 := by
      rw [Nat.choose_succ_self_right]; push_cast; ring
    simp [this]

lemma dvd_TT (d u e : ℕ) (he : e < u) : ((d : ℤ) + 1) ∣ TT d u e := by
  unfold TT
  apply Dvd.dvd.mul_right
  apply Dvd.dvd.mul_left
  exact dvd_pow_self _ (by omega)

lemma dvd_TT2 (d u e : ℕ) (he : e < u) (hu : 2 ≤ u) (hp : (2 * u + 1).Prime) (hb : 2 * u + 1 = d + 1) :
    ((d : ℤ) + 1) ^ 2 ∣ TT d u e := by
  unfold TT
  by_cases h0 : e = 0
  · subst h0
    simpa using pow_dvd_pow ((d : ℤ) + 1) hu
  · have h1 : (2 * u + 1) ∣ Nat.choose (2 * u + 1) (2 * e) :=
      hp.dvd_choose_self (by omega) (by omega)
    have h2 : ((d : ℤ) + 1) ∣ (Nat.choose (2 * u + 1) (2 * e) : ℤ) := by
      have : ((d : ℤ) + 1) = ((2 * u + 1 : ℕ) : ℤ) := by rw [hb]; push_cast; ring
      rw [this]; exact_mod_cast h1
    have h3 : ((d : ℤ) + 1) ∣ ((d : ℤ) + 1) ^ (u - e) := dvd_pow_self _ (by omega)
    rw [pow_two, mul_assoc]
    exact (mul_dvd_mul h2 h3).mul_right _ |>.trans (by rw [mul_assoc])


lemma ZF_pos (d : ℕ) (hd : 1 ≤ d) (s : ℕ) : 0 < ZF d 1 1 s := by
  rw [ZF_split]
  have h1 : 0 ≤ ∑ e ∈ range s, TT d s e := Finset.sum_nonneg (fun e _ => by unfold TT; positivity)
  have h2 : (0 : ℤ) < (2 * s + 1 : ℤ) * (d : ℤ) ^ s := by
    have : (1 : ℤ) ≤ (d : ℤ) ^ s := one_le_pow₀ (by exact_mod_cast hd)
    positivity
  linarith

theorem key (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (hs : 2 ≤ s) (p : ℕ) (hp : p.Prime)
    (h : ((d : ℤ) + 1) * (((d : ℤ) + 1) ^ s) ^ 2 - d * (p : ℤ) ^ 2 = 1) : d + 1 = 3 ∧ s = 2 := by
  have hZ1 : 1 ≤ (d + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  obtain ⟨u, hu1, hu2⟩ := classify d hd ((d + 1) ^ s) p hZ1 hp.one_lt.le (by push_cast; exact h)
  push_cast at hu1 hu2
  have hu0 : 1 ≤ u := by
    by_contra hc
    have : u = 0 := by omega
    subst this
    simp [ZF] at hu1
    have : (2 : ℤ) ≤ ((d : ℤ) + 1) ^ s := by
      calc (2 : ℤ) ≤ (d : ℤ) + 1 := by omega
        _ = ((d : ℤ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((d : ℤ) + 1) ^ s := pow_le_pow_right₀ (by omega) (by omega)
    omega
  -- the index 2u+1 is prime
  have hprime : (2 * u + 1).Prime := by
    by_contra hnp
    obtain ⟨m, hm1, hm2, hm3⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    obtain ⟨k, hk⟩ := hm1
    have hmodd : Odd m := by
      have : Odd (m * k) := by rw [← hk]; exact ⟨u, rfl⟩
      exact (Nat.odd_mul.1 this).1
    have hkodd : Odd k := by
      have : Odd (m * k) := by rw [← hk]; exact ⟨u, rfl⟩
      exact (Nat.odd_mul.1 this).2
    obtain ⟨s0, hs0⟩ := hmodd
    obtain ⟨t, ht⟩ := hkodd
    have hs0' : 1 ≤ s0 := by omega
    have ht' : 1 ≤ t := by
      by_contra hc
      have : t = 0 := by omega
      subst this
      simp at ht; subst ht; simp at hk; omega
    have hu : u = 2 * s0 * t + s0 + t := by
      rw [hs0, ht] at hk; nlinarith
    subst hu
    obtain ⟨_, hY⟩ := mul_index d hd s0 t
    rw [hY, YF_eq] at hu2
    have hc := Y_gt_one d s0 hs0'
    have ha : 0 < ZF d 1 1 s0 := ZF_pos d hd s0
    have hq := YQ_ge d (ZF d 1 1 s0) (YF d 1 1 s0) ha.le (by omega) t
    have hq2 : 1 < YQ d (ZF d 1 1 s0) (YF d 1 1 s0) t := by
      have h1 : (1 : ℤ) ≤ (ZF d 1 1 s0) ^ (2 * t) := one_le_pow₀ (by omega)
      have h2 : (1 : ℤ) ≤ ((d : ℤ) + 1) ^ t := one_le_pow₀ (by omega)
      have h3 : (3 : ℤ) ≤ 2 * t + 1 := by omega
      have h4 : 1 ≤ (ZF d 1 1 s0) ^ (2 * t) * (((d : ℤ) + 1) ^ t) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ 2 * t + 1 by omega)]
    have hirr := (Nat.prime_iff_prime_int.mp hp).irreducible
    rcases hirr.isUnit_or_isUnit hu2 with h | h
    · rw [Int.isUnit_iff] at h; omega
    · rw [Int.isUnit_iff] at h; omega
  have hdvd1 : ((d : ℤ) + 1) ∣ (2 * u + 1 : ℤ) * (d : ℤ) ^ u := by
    have : (2 * u + 1 : ℤ) * (d : ℤ) ^ u = ((d : ℤ) + 1) ^ s - ∑ e ∈ range u, TT d u e := by
      rw [hu1, ZF_split]; ring
    rw [this]
    exact dvd_sub (dvd_pow_self _ (by omega))
      (Finset.dvd_sum fun e he => dvd_TT d u e (Finset.mem_range.1 he))
  have hcop : IsCoprime ((d : ℤ) + 1) ((d : ℤ) ^ u) := by
    apply IsCoprime.pow_right; exact ⟨1, -1, by ring⟩
  have hdvd2 : ((d : ℤ) + 1) ∣ (2 * u + 1 : ℤ) := hcop.dvd_of_dvd_mul_right hdvd1
  have hdvd3 : d + 1 ∣ 2 * u + 1 := by exact_mod_cast hdvd2
  have hb : 2 * u + 1 = d + 1 := ((Nat.dvd_prime hprime).1 hdvd3).resolve_left (by omega) |>.symm
  by_cases hu2' : u = 1
  · subst hu2'
    have hd2 : d = 2 := by omega
    subst hd2
    refine ⟨rfl, ?_⟩
    simp [ZF_split, TT, Finset.sum_range_succ] at hu1
    have h9 : (3 : ℕ) ^ s = 3 ^ 2 := by
      have : (3 : ℕ) ^ s = 9 := by exact_mod_cast hu1
      rw [this]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h9
  · exfalso
    have hu3 : 2 ≤ u := by omega
    have hdv : ((d : ℤ) + 1) ^ 2 ∣ ∑ e ∈ range u, TT d u e :=
      Finset.dvd_sum fun e he => dvd_TT2 d u e (Finset.mem_range.1 he) hu3 hprime hb
    have hdv2 : ((d : ℤ) + 1) ^ 2 ∣ ((d : ℤ) + 1) ^ s := pow_dvd_pow _ hs
    have hdv3 : ((d : ℤ) + 1) ^ 2 ∣ (2 * u + 1 : ℤ) * (d : ℤ) ^ u := by
      have : (2 * u + 1 : ℤ) * (d : ℤ) ^ u = ((d : ℤ) + 1) ^ s - ∑ e ∈ range u, TT d u e := by
        rw [hu1, ZF_split]; ring
      rw [this]; exact dvd_sub hdv2 hdv
    have hb' : (2 * u + 1 : ℤ) = (d : ℤ) + 1 := by exact_mod_cast hb
    rw [hb', pow_two] at hdv3
    have h4 : ((d : ℤ) + 1) ∣ (d : ℤ) ^ u := by
      have := (mul_dvd_mul_iff_left (show ((d : ℤ) + 1) ≠ 0 by omega)).1 hdv3
      exact this
    have h5 : IsUnit ((d : ℤ) + 1) := hcop.isUnit_of_dvd' (dvd_refl _) h4
    rw [Int.isUnit_iff] at h5
    omega


lemma sq_rep (p b k : ℕ) (hp : p.Prime) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hR : ∑ i ∈ range k, b ^ i = p ^ 2) (hlt : b + 1 < p ^ 2) : p = 11 := by
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · exfalso
    subst hj
    have hsplit : ∑ i ∈ range (2 * j), b ^ i = (∑ i ∈ range j, b ^ i) * (1 + b ^ j) := by
      rw [two_mul, Finset.sum_range_add]
      simp_rw [pow_add, ← Finset.mul_sum]
      ring
    rw [hsplit] at hR
    set A := ∑ i ∈ range j, b ^ i with hA
    have hj1 : 1 ≤ j := by omega
    by_cases hj2 : j = 1
    · subst hj2
      simp [hA] at hR
      omega
    · have hj3 : 2 ≤ j := by omega
      have hA2 : 1 + b ≤ A := by
        have : ∑ i ∈ range 2, b ^ i ≤ A :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hj3)
        simpa [Finset.sum_range_succ] using this
      have hAB : A < 1 + b ^ j := by
        have := Nat.geomSum_lt hb (s := range j) (n := j) (fun k hk => Finset.mem_range.1 hk)
        omega
      have hAd : A ∣ p ^ 2 := ⟨_, hR.symm⟩
      have hBd : (1 + b ^ j) ∣ p ^ 2 := ⟨A, by rw [← hR]; ring⟩
      obtain ⟨i1, hi1, hi1'⟩ := (Nat.dvd_prime_pow hp).1 hAd
      obtain ⟨i2, hi2, hi2'⟩ := (Nat.dvd_prime_pow hp).1 hBd
      have hprod : p ^ (i1 + i2) = p ^ 2 := by rw [pow_add, ← hi1', ← hi2', hR]
      have := Nat.pow_right_injective hp.two_le hprod
      have hi1pos : i1 ≠ 0 := by
        rintro rfl; simp at hi1'; omega
      have hi2pos : i2 ≠ 0 := by
        rintro rfl; simp at hi2'; have := Nat.one_le_pow j b (by omega); omega
      have : i1 = i2 := by omega
      subst this
      omega
  · have hs : 1 ≤ j := by omega
    subst hj
    by_cases hj2 : j = 1
    · exfalso
      subst hj2
      simp [Finset.sum_range_succ] at hR
      have h1 : b < p := by nlinarith
      have h2 : p < b + 1 := by nlinarith
      omega
    · have hj3 : 2 ≤ j := by omega
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      have hd : 1 ≤ d := by omega
      have h1 := geom_sum_mul ((d : ℤ) + 1) (2 * j + 1)
      have h2 : ∑ i ∈ range (2 * j + 1), ((d : ℤ) + 1) ^ i = (p : ℤ) ^ 2 := by exact_mod_cast hR
      rw [h2] at h1
      have h3 : ((d : ℤ) + 1) * (((d : ℤ) + 1) ^ j) ^ 2 - d * (p : ℤ) ^ 2 = 1 := by
        have : ((d : ℤ) + 1) ^ (2 * j + 1) = ((d : ℤ) + 1) * (((d : ℤ) + 1) ^ j) ^ 2 := by ring
        rw [this] at h1; linarith
      obtain ⟨hd3, hj5⟩ := key d hd j hj3 p hp h3
      have hd2 : d = 2 := by omega
      subst hd2; subst hj5
      have : p ^ 2 = 11 ^ 2 := by rw [← hR]; decide
      exact Nat.pow_left_injective (by norm_num) this


lemma ofDigits_rep (b d k : ℕ) : Nat.ofDigits b (List.replicate k d) = d * ∑ i ∈ range k, b ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, mul_add]
    simp
    ring

lemma braz_rep (n : ℕ) (h : OMA.S_oeis_a253260.Brazilian n) :
    ∃ b k d : ℕ, 2 ≤ b ∧ 2 ≤ k ∧ 1 ≤ d ∧ d < b ∧ b + 1 < n ∧ n = d * ∑ i ∈ range k, b ^ i := by
  obtain ⟨b, hb1, hb2, hd⟩ := h
  have hrep : Nat.digits b n = List.replicate (Nat.digits b n).length (n % b) := by
    rw [List.eq_replicate_iff]; exact ⟨rfl, hd⟩
  have hn : n = (n % b) * ∑ i ∈ range (Nat.digits b n).length, b ^ i := by
    conv_lhs => rw [← Nat.ofDigits_digits b n]
    rw [hrep, ofDigits_rep, ← hrep]
  have hlt : n % b < b := Nat.mod_lt _ (by omega)
  refine ⟨b, (Nat.digits b n).length, n % b, by omega, ?_, ?_, hlt, by omega, hn⟩
  · by_contra hc
    have : (Nat.digits b n).length = 0 ∨ (Nat.digits b n).length = 1 := by omega
    rcases this with h0 | h0
    · rw [h0] at hn; simp at hn; omega
    · rw [h0] at hn; simp at hn; omega
  · by_contra hc
    have : n % b = 0 := by omega
    rw [this] at hn; omega


lemma prime_sq_braz (p : ℕ) (hp : p.Prime) (h : OMA.S_oeis_a253260.Brazilian (p ^ 2)) : p = 11 := by
  obtain ⟨b, k, d, hb, hk, hd1, hdb, hbn, hn⟩ := braz_rep _ h
  have hR2 : 1 + b ≤ ∑ i ∈ range k, b ^ i := by
    have : ∑ i ∈ range 2, b ^ i ≤ ∑ i ∈ range k, b ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    simpa [Finset.sum_range_succ] using this
  have hdd : d ∣ p ^ 2 := ⟨_, hn⟩
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp).1 hdd
  interval_cases i
  · have hd : d = 1 := by simpa using hi'
    subst hd
    exact sq_rep p b k hp hb hk (by omega) hbn
  · exfalso
    have hdp : d = p := by simpa using hi'
    rw [hdp] at hn hdb
    have : p * ∑ i ∈ range k, b ^ i = p * p := by rw [← pow_two, hn]
    have := Nat.eq_of_mul_eq_mul_left hp.pos this
    omega
  · exfalso
    have hdp : d = p ^ 2 := by simpa using hi'
    rw [hdp] at hn
    have : p ^ 2 * ∑ i ∈ range k, b ^ i = p ^ 2 * 1 := by rw [← hn]; ring
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
    omega

lemma comp_braz (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime) : OMA.S_oeis_a253260.Brazilian (m * m) := by
  obtain ⟨x, hx, hx2, hx3⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
  obtain ⟨y, hy⟩ := hx
  have hy2 : 2 ≤ y := by
    by_contra hc
    have : y ≤ 1 := by omega
    interval_cases y <;> omega
  subst hy
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = x * y ^ 2 := ⟨x * y ^ 2 - 1, by
    have : 1 ≤ x * y ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega⟩
  have hB2 : 4 * x ≤ x * y ^ 2 := by nlinarith
  have hn : x * y * (x * y) = x + B * x := by nlinarith
  have hxB : x < B := by omega
  refine ⟨B, by omega, ?_, ?_⟩
  · have : 2 * B ≤ B * x := by nlinarith
    rw [hn]; omega
  · rw [hn, Nat.digits_add B (by omega) x x hxB (Or.inl (by omega)),
      Nat.digits_of_lt B x (by omega) hxB]
    have : (x + B * x) % B = x := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hxB
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [this]; rcases he with rfl | rfl <;> rfl

lemma braz_121 : OMA.S_oeis_a253260.Brazilian 121 := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  norm_num


def Mset (m : ℕ) : Prop := (2 ≤ m ∧ ¬ m.Prime) ∨ m = 11

def Pset (n : ℕ) : Prop := IsSquare n ∧ OMA.S_oeis_a253260.Brazilian n

lemma Pset_sq (m : ℕ) : Pset (m * m) ↔ Mset m := by
  constructor
  · rintro ⟨_, hB⟩
    obtain ⟨b, hb1, hb2, _⟩ := hB
    have hm : 2 ≤ m := by
      by_contra hc
      have : m ≤ 1 := by omega
      interval_cases m <;> omega
    by_cases hp : m.Prime
    · right
      exact prime_sq_braz m hp (by rw [pow_two]; exact ⟨b, hb1, hb2, ‹_›⟩)
    · left; exact ⟨hm, hp⟩
  · rintro (⟨hm, hp⟩ | rfl)
    · exact ⟨⟨m, rfl⟩, comp_braz m hm hp⟩
    · exact ⟨⟨11, rfl⟩, braz_121⟩

lemma Pset_iff (n : ℕ) : Pset n ↔ ∃ m, n = m * m ∧ Mset m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.1
    exact ⟨m, hm, (Pset_sq m).1 (hm ▸ h)⟩
  · rintro ⟨m, rfl, hm⟩
    exact (Pset_sq m).2 hm

lemma Mset_infinite : (Set.ofPred Mset).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 4)
  · intro a b h; simp at h; omega
  · intro k
    left
    refine ⟨by omega, ?_⟩
    intro hp
    have : (2 : ℕ) ∣ 2 * k + 4 := ⟨k + 2, by ring⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
    omega


lemma Pset_infinite : (Set.ofPred Pset).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (2 * k + 4) * (2 * k + 4))
  · intro a b h
    simp only at h
    have := Nat.mul_self_inj.1 h
    omega
  · intro k
    exact (Pset_sq _).2 (by
      left
      refine ⟨by omega, ?_⟩
      intro hp
      have : (2 : ℕ) ∣ 2 * k + 4 := ⟨k + 2, by ring⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
      omega)

lemma nthP (n : ℕ) : Nat.nth Pset n = Nat.nth Mset n * Nat.nth Mset n := by
  have hmono : StrictMono (fun m : ℕ => m * m) := fun a b h => Nat.mul_self_lt_mul_self h
  have := Nat.nth_comp_of_strictMono (p := Pset) (n := n) hmono
    (fun k hk => by obtain ⟨m, hm⟩ := hk.1; exact ⟨m, hm.symm⟩)
    (fun hf => absurd hf Pset_infinite)
  have e : (fun i => Pset (i * i)) = Mset := funext fun i => propext (Pset_sq i)
  simp only [e] at this
  exact this.symm

noncomputable def hh (m : ℕ) : ℝ := ((m : ℝ) * m - 1) / ((m : ℝ) * m + 1)

lemma prod_conv (N : ℕ) :
    ∏ n ∈ Icc 1 N, ((((OMA.S_oeis_a253260.a n : ℕ) : ℝ) - 1) / (((OMA.S_oeis_a253260.a n : ℕ) : ℝ) + 1))
      = ∏ j ∈ range N, hh (Nat.nth Mset j) := by
  have hI : Icc 1 N = Ico 1 (N + 1) := by ext x; simp
  rw [hI, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold OMA.S_oeis_a253260.a hh
  rw [show 1 + j - 1 = j by omega]
  change ((((Nat.nth Pset j : ℕ)) : ℝ) - 1) / ((((Nat.nth Pset j : ℕ)) : ℝ) + 1) = _
  rw [nthP]; push_cast; rfl


open Classical in
lemma prod_nth_filter (N : ℕ) :
    ∏ j ∈ range N, hh (Nat.nth Mset j) = ∏ m ∈ (range (Nat.nth Mset N)).filter Mset, hh m := by
  induction N with
  | zero =>
    simp only [range_zero, prod_empty]
    symm
    apply Finset.prod_eq_one
    intro m hm
    exfalso
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Nat.nth_zero] at hm
    exact absurd (Nat.sInf_le (show m ∈ Set.ofPred Mset from hm.2)) (by omega)
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, Nat.filter_range_nth_eq_insert_of_infinite Mset_infinite N,
      Finset.prod_insert (by simp), mul_comm]

open Classical in
lemma prod_nth_ite (N : ℕ) :
    ∏ j ∈ range N, hh (Nat.nth Mset j)
      = ∏ m ∈ range (Nat.nth Mset N), (if Mset m then hh m else 1) := by
  rw [prod_nth_filter, Finset.prod_filter]


open Filter Topology in
lemma sinh_prod : Tendsto (fun n : ℕ => ∏ j ∈ range n, (1 + 1 / ((j : ℝ) + 1) ^ 2)) atTop
    (𝓝 (Real.sinh Real.pi / Real.pi)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (Complex.tendsto_euler_sin_prod Complex.I).const_mul (-Complex.I / Real.pi)
  have h2 : (fun n : ℕ => -Complex.I / Real.pi * (Real.pi * Complex.I * ∏ j ∈ range n, (1 - Complex.I ^ 2 / ((j : ℂ) + 1) ^ 2)))
      = fun n : ℕ => (((∏ j ∈ range n, (1 + 1 / ((j : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
    funext n
    push_cast
    have : -Complex.I / Real.pi * (Real.pi * Complex.I) = 1 := by
      field_simp; rw [Complex.I_sq]; ring
    rw [← mul_assoc, this, one_mul]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Complex.I_sq]; ring
  have h3 : -Complex.I / Real.pi * Complex.sin (Real.pi * Complex.I)
      = ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) := by
    rw [Complex.sin_mul_I]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
  rw [h2, h3] at h
  have := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at this
  exact this


noncomputable def tt (m : ℕ) : ℝ := if 2 ≤ m then hh m else 1
noncomputable def aa (m : ℕ) : ℝ := if 2 ≤ m then 1 - 1 / (m : ℝ) ^ 2 else 1
noncomputable def bb (m : ℕ) : ℝ := if 2 ≤ m then 1 + 1 / (m : ℝ) ^ 2 else 1

lemma tt_eq (m : ℕ) : tt m = aa m / bb m := by
  unfold tt aa bb
  split_ifs with h
  · have : (m : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast h
    unfold hh
    field_simp
  · simp

lemma A_formula (X : ℕ) (hX : 2 ≤ X) :
    ∏ m ∈ range X, aa m = (X : ℝ) / (2 * ((X : ℝ) - 1)) := by
  induction X, hX using Nat.le_induction with
  | base => simp [Finset.prod_range_succ, aa]; norm_num
  | succ X hX ih =>
    rw [Finset.prod_range_succ, ih]
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hX0 : (X : ℝ) ≠ 0 := by positivity
    have hX1 : (X : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < X - 1).ne'
    unfold aa
    rw [if_pos hX]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

lemma B_formula (X : ℕ) (hX : 2 ≤ X) :
    2 * ∏ m ∈ range X, bb m = ∏ m ∈ range X, (1 + 1 / (m : ℝ) ^ 2) := by
  induction X, hX using Nat.le_induction with
  | base => simp [Finset.prod_range_succ, bb]; norm_num
  | succ X hX ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    unfold bb
    rw [if_pos hX]
    ring

open Filter Topology in
lemma T_tendsto : Tendsto (fun X : ℕ => ∏ m ∈ range X, tt m) atTop
    (𝓝 (Real.pi / Real.sinh Real.pi)) := by
  have hsinh : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.2 Real.pi_pos
  have hE : Tendsto (fun X : ℕ => ∏ m ∈ range X, (1 + 1 / (m : ℝ) ^ 2)) atTop
      (𝓝 (Real.sinh Real.pi / Real.pi)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine sinh_prod.congr (fun n => ?_)
    rw [Finset.prod_range_succ']
    simp
  have hA : Tendsto (fun X : ℕ => ∏ m ∈ range X, aa m) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun X : ℕ => (X : ℝ) + (-1)) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
    have h2 := (tendsto_inv_atTop_zero.comp h1)
    have h3 : Tendsto (fun X : ℕ => 1 / 2 + (1 / 2) * ((X : ℝ) + (-1))⁻¹) atTop (𝓝 (1 / 2 + 1 / 2 * 0)) :=
      tendsto_const_nhds.add (h2.const_mul _)
    rw [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX
    rw [A_formula X hX]
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hX1 : (X : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < X - 1).ne'
    have hX1' : (X : ℝ) + -1 ≠ 0 := (by linarith : (0 : ℝ) < X + -1).ne'
    have hX0 : (X : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hB : Tendsto (fun X : ℕ => ∏ m ∈ range X, bb m) atTop (𝓝 (Real.sinh Real.pi / Real.pi / 2)) := by
    refine (hE.div_const 2).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX
    rw [← B_formula X hX]; ring
  have := hA.div hB (by positivity)
  have e : (1 / 2) / (Real.sinh Real.pi / Real.pi / 2) = Real.pi / Real.sinh Real.pi := by
    have := Real.pi_pos
    field_simp
  rw [e] at this
  refine this.congr (fun X => ?_)
  simp only [Pi.div_apply]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun m _ => (tt_eq m).symm)


noncomputable def qq (m : ℕ) : ℝ := if m.Prime then hh m else 1

lemma hh_euler (x : ℝ) (hx : 2 ≤ x) :
    (x * x - 1) / (x * x + 1) = (1 - ((x ^ 2) ^ 2)⁻¹)⁻¹ / ((1 - (x ^ 2)⁻¹)⁻¹) ^ 2 := by
  have hu4 : 4 ≤ x ^ 2 := by nlinarith
  rw [show x * x = x ^ 2 by ring]
  generalize x ^ 2 = u at *
  have h1 : u - 1 ≠ 0 := by intro h; linarith
  have h2 : u + 1 ≠ 0 := by intro h; linarith
  have h3 : u ≠ 0 := by intro h; linarith
  have h4 : u ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h5 : 1 - u⁻¹ ≠ 0 := by
    intro h
    have : u⁻¹ = 1 := by linarith
    have := inv_eq_one.1 this
    linarith
  have h6 : 1 - (u ^ 2)⁻¹ ≠ 0 := by
    intro h
    have : (u ^ 2)⁻¹ = 1 := by linarith
    have := inv_eq_one.1 this
    nlinarith
  field_simp
  ring

lemma Q_cast (X : ℕ) :
    (((∏ m ∈ range X, qq m : ℝ)) : ℂ) =
      (∏ p ∈ Nat.primesBelow X, (1 - (p : ℂ) ^ (-(4 : ℂ)))⁻¹) /
        (∏ p ∈ Nat.primesBelow X, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) ^ 2 := by
  have : ∏ m ∈ range X, qq m = ∏ p ∈ Nat.primesBelow X, hh p := by
    unfold Nat.primesBelow qq
    rw [Finset.prod_filter]
  rw [this, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  push_cast
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp' : p.Prime := (Nat.mem_primesBelow.1 hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have := hh_euler p h2
  have e2 : (p : ℂ) ^ (-(2 : ℂ)) = (((p : ℝ) ^ 2)⁻¹ : ℝ) := by
    rw [Complex.cpow_neg, Complex.cpow_two]; push_cast; rfl
  have e4 : (p : ℂ) ^ (-(4 : ℂ)) = ((((p : ℝ) ^ 2) ^ 2)⁻¹ : ℝ) := by
    rw [Complex.cpow_neg, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; ring
  rw [e2, e4]
  unfold hh
  exact_mod_cast this


open Filter Topology in
lemma Q_tendsto : Tendsto (fun X : ℕ => ∏ m ∈ range X, qq m) atTop (𝓝 (2 / 5)) := by
  have h2 := riemannZeta_eulerProduct (s := 2) (by norm_num)
  have h4 := riemannZeta_eulerProduct (s := 4) (by norm_num)
  rw [riemannZeta_two] at h2
  rw [riemannZeta_four] at h4
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := h4.div (h2.pow 2) (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hπ) (by norm_num)))
  have e : ((Real.pi : ℂ) ^ 4 / 90) / (((Real.pi : ℂ) ^ 2 / 6) ^ 2) = (((2 / 5 : ℝ)) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e] at h
  have h' : Tendsto (fun X : ℕ => (((∏ m ∈ range X, qq m : ℝ)) : ℂ)) atTop (𝓝 (((2 / 5 : ℝ)) : ℂ)) := by
    refine h.congr (fun X => ?_)
    simp only [Pi.div_apply]
    exact (Q_cast X).symm
  have := (Complex.continuous_re.tendsto _).comp h'
  simp only [Function.comp_def, Complex.ofReal_re] at this
  exact this


open Classical in
noncomputable def uu (m : ℕ) : ℝ := if Mset m then hh m else 1

lemma uu_mul (m : ℕ) : uu m * qq m = tt m * (if m = 11 then hh 11 else 1) := by
  have p11 : Nat.Prime 11 := by norm_num
  by_cases h11 : m = 11
  · subst h11
    have : Mset 11 := Or.inr rfl
    simp [uu, qq, tt, this, p11]
  · by_cases hm2 : 2 ≤ m
    · by_cases hp : m.Prime
      · have : ¬ Mset m := by
          unfold Mset; rintro (⟨_, h⟩ | h)
          · exact h hp
          · exact h11 h
        simp [uu, qq, tt, this, hp, hm2, h11]
      · have : Mset m := Or.inl ⟨hm2, hp⟩
        simp [uu, qq, tt, this, hp, hm2, h11]
    · have : ¬ Mset m := by
        unfold Mset; rintro (⟨h, _⟩ | h)
        · exact hm2 h
        · exact h11 h
      have hp : ¬ m.Prime := fun hp => hm2 hp.two_le
      simp [uu, qq, tt, this, hp, hm2, h11]

open Filter Topology in
lemma P_tendsto : Tendsto (fun X : ℕ => ∏ m ∈ range X, uu m) atTop
    (𝓝 (150 * Real.pi / (61 * Real.sinh Real.pi))) := by
  have hsinh : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.2 Real.pi_pos
  have h := (T_tendsto.mul_const (hh 11)).div Q_tendsto (by norm_num)
  have e : Real.pi / Real.sinh Real.pi * hh 11 / (2 / 5) = 150 * Real.pi / (61 * Real.sinh Real.pi) := by
    unfold hh
    have := Real.pi_pos
    field_simp
    norm_num
  rw [e] at h
  refine h.congr' ?_
  have hQ := Q_tendsto.eventually_ne (show (2 / 5 : ℝ) ≠ 0 by norm_num)
  filter_upwards [eventually_ge_atTop 12, hQ] with X hX hQX
  simp only [Pi.div_apply]
  rw [eq_comm, eq_div_iff hQX]
  have hall : ∏ m ∈ range X, (uu m * qq m) = ∏ m ∈ range X, (tt m * (if m = 11 then hh 11 else 1)) :=
    Finset.prod_congr rfl (fun m _ => uu_mul m)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' (range X) 11 (fun _ => hh 11)] at hall
  rw [if_pos (Finset.mem_range.2 (by omega))] at hall
  exact hall

end OMA.A253260

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a253260.main := by
  have hP := OMA.A253260.P_tendsto.comp
    ((Nat.nth_strictMono OMA.A253260.Mset_infinite).tendsto_atTop)
  refine hP.congr (fun N => ?_)
  simp only [Function.comp]
  rw [OMA.A253260.prod_conv, OMA.A253260.prod_nth_ite]
  rfl
