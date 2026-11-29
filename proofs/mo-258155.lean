import OMAStatements.S_mo_258155
import Mathlib

-- Credit: @RoaringRagnar
-- Source: https://mathoverflow.net/questions/258155

namespace BeattyRatio
open OMA.S_mo_258155
private lemma floor_step {x r : ℝ} (h₁ : 1 ≤ r) (h₂ : r ≤ 2) :
    1 ≤ ⌊x+r⌋ - ⌊x⌋ ∧ ⌊x+r⌋ - ⌊x⌋ ≤ 2 := by
  have hlo : ⌊x⌋ + 1 ≤ ⌊x + r⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  have hhi : ⌊x+r⌋ < ⌊x⌋ + 3 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one x]
  omega

private theorem floor_second_difference (x r : ℝ) (h₁ : 1 ≤ r) (h₂ : r ≤ 2) :
    |⌊x+r+r⌋ - 2*⌊x+r⌋ + ⌊x⌋| ≤ 1 := by
  obtain ⟨a,b⟩ := floor_step (x := x) h₁ h₂
  obtain ⟨c,d⟩ := floor_step (x := x+r) h₁ h₂
  apply abs_le.mpr
  omega

private theorem floor_goldenRatio_nat (n : ℕ) :
    ⌊(n : ℝ) * Real.goldenRatio⌋ = ((n + (5*n^2).sqrt)/2 : ℕ) := by
  let a := (5*n^2).sqrt
  let k := (n+a)/2
  have ha : a ^ 2 ≤ 5 * n ^ 2 := Nat.sqrt_le' _
  have hb : 5 * n ^ 2 < (a + 1)^2 := Nat.lt_succ_sqrt' _
  have ha' : (a : ℝ)^2 ≤ 5 * (n : ℝ)^2 := by exact_mod_cast ha
  have hb' : 5 * (n : ℝ)^2 < ((a : ℝ)+1)^2 := by exact_mod_cast hb
  have hsq : ((n : ℝ) * Real.sqrt 5)^2 = 5 * (n : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
    ring
  have h0 : 0 ≤ (n : ℝ) * Real.sqrt 5 := by positivity
  have hal : (a : ℝ) ≤ (n : ℝ) * Real.sqrt 5 := by nlinarith
  have har : (n : ℝ) * Real.sqrt 5 < (a : ℝ)+1 := by nlinarith
  have hkl : 2*k ≤ n+a := by dsimp [k]; omega
  have hkr : n+a ≤ 2*k+1 := by dsimp [k]; omega
  have hkl' : 2*(k : ℝ) ≤ (n : ℝ)+a := by exact_mod_cast hkl
  have hkr' : (n : ℝ)+a ≤ 2*(k : ℝ)+1 := by exact_mod_cast hkr
  change ⌊(n : ℝ) * Real.goldenRatio⌋ = (k : ℤ)
  rw [Int.floor_eq_iff]
  push_cast
  unfold Real.goldenRatio
  constructor <;> linarith

def val (n : ℕ) : ℤ := ((n+1 + (5*(n+1)^2).sqrt)/2 : ℕ)
theorem f_val (n : ℕ) : f n = val n := by
  simpa [f, val, Nat.cast_add] using floor_goldenRatio_nat (n+1)

noncomputable def b (n : ℕ) : ℤ := (-1)^n * c n
def g (n : ℕ) : ℤ := (-1)^n * val n
def shift (a : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | n+1 => a n
def d (n : ℕ) : ℤ := g n + 2*shift g n + shift (shift g) n
def conv (a b : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), a (n-i) * b i

theorem dbound (n : ℕ) : |d n| ≤ 1 := by
  rcases n with _ | (_ | n)
  · norm_num [d,g,val,shift]
  · norm_num [d,g,val,shift]
  · have h := floor_second_difference (((n:ℝ)+1)*Real.goldenRatio) Real.goldenRatio
      (by linarith [Real.one_lt_goldenRatio]) (by linarith [Real.goldenRatio_lt_two])
    have h' : |f (n+2) - 2*f (n+1) + f n| ≤ 1 := by
      convert! h using 2 <;> unfold f <;> push_cast <;> ring_nf
    simp only [f_val] at h'
    change |(-1:ℤ)^(n+2)*val (n+2) + 2*((-1)^ (n+1)*val (n+1)) + (-1)^n*val n| ≤ 1
    simp only [pow_succ]
    rw [show (-1:ℤ)^n * -1 * -1 * val (n+2) + 2*((-1)^n * -1 * val (n+1)) + (-1)^n * val n =
      (-1)^n * (val (n+2)-2*val (n+1)+val n) by ring, abs_mul, abs_neg_one_pow, one_mul]
    exact h'

theorem cb (n : ℕ) : conv g b n = if n=0 then 1 else 0 := by
  cases n with
  | zero => norm_num [conv,g,b,c,val]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false]
    unfold conv
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self]
    have h (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
        g (n+1-i) * b i = (-1:ℤ)^(n+1) * (f (n+1-i) * c i) := by
      have hle : i ≤ n+1 := by have := Finset.mem_range.mp hi; omega
      unfold g b
      rw [f_val]
      have hh : (-1:ℤ)^(n+1-i) * (-1)^i = (-1:ℤ)^(n+1) := by rw [← pow_add, Nat.sub_add_cancel hle]
      linear_combination (val (n+1-i)*c i)*hh
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, b, c]
    have hg : g 0 = 1 := by norm_num [g,val]
    rw [hg, one_mul, Fin.sum_univ_eq_sum_range (fun i => f (n+1-i)*c i) (n+1)]
    ring

theorem conv_shift (a b : ℕ → ℤ) (n : ℕ) : conv (shift a) b (n+1) = conv a b n := by
  unfold conv
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, shift, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+1-i = (n-i)+1 by have := Finset.mem_range.mp hi; omega]

theorem cd (n : ℕ) : conv d b (n+3) = 0 := by
  have he : conv d b (n+3) = conv g b (n+3) + 2*conv (shift g) b (n+3) +
      conv (shift (shift g)) b (n+3) := by
    simp only [conv,d,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [he, conv_shift,conv_shift,conv_shift,cb,cb,cb]
  simp

end BeattyRatio

namespace BeattyRatio

theorem box (v : ℕ → ℤ) (e : ℤ)
    (lo : ∀ j < 12, 8*v (j+1) ≤ 5*v j) (hi : ∀ j < 12, 5*v j ≤ 9*v (j+1))
    (hl : -8*v 12 ≤ 3*e) (hu : 3*e ≤ 8*v 12) (hv : 0 ≤ v 0) :
    8*v 0 ≤ 5*((1)*v 0 + (1)*v 1 + (1)*v 2 + (0)*v 3 + (-1)*v 4 + (-1)*v 5 + (-1)*v 6 + (-1)*v 7 + (0)*v 8 + (1)*v 9 + (1)*v 10 + (0)*v 11 + e) ∧ 5*((1)*v 0 + (1)*v 1 + (1)*v 2 + (0)*v 3 + (-1)*v 4 + (-1)*v 5 + (-1)*v 6 + (-1)*v 7 + (0)*v 8 + (1)*v 9 + (1)*v 10 + (0)*v 11 + e) ≤ 9*v 0 := by
  let z12 := e
  let z11 := (0)*v 11 + z12
  have l11 : (-5)*v 11 ≤ 3*z11 := by
    dsimp only [z11]; linarith only [hl, lo 11 (by decide)]
  have u11 : 3*z11 ≤ (5)*v 11 := by
    dsimp only [z11]; linarith only [hu, lo 11 (by decide)]
  let z10 := (1)*v 10 + z11
  have l10 : (-1)*v 10 ≤ 24*z10 := by
    dsimp only [z10]; linarith only [l11, lo 10 (by decide)]
  have u10 : 24*z10 ≤ (49)*v 10 := by
    dsimp only [z10]; linarith only [u11, lo 10 (by decide)]
  let z9 := (1)*v 9 + z10
  have l9 : (187)*v 9 ≤ 192*z9 := by
    dsimp only [z9]; linarith only [l10, lo 9 (by decide)]
  have u9 : 192*z9 ≤ (437)*v 9 := by
    dsimp only [z9]; linarith only [u10, lo 9 (by decide)]
  let z8 := (0)*v 8 + z9
  have l8 : (935)*v 8 ≤ 1728*z8 := by
    dsimp only [z8]; linarith only [l9, hi 8 (by decide)]
  have u8 : 1536*z8 ≤ (2185)*v 8 := by
    dsimp only [z8]; linarith only [u9, lo 8 (by decide)]
  let z7 := (-1)*v 7 + z8
  have l7 : (-10877)*v 7 ≤ 15552*z7 := by
    dsimp only [z7]; linarith only [l8, hi 7 (by decide)]
  have u7 : 12288*z7 ≤ (-1363)*v 7 := by
    dsimp only [z7]; linarith only [u8, lo 7 (by decide)]
  let z6 := (-1)*v 6 + z7
  have l6 : (-178801)*v 6 ≤ 124416*z6 := by
    dsimp only [z6]; linarith only [l7, lo 6 (by decide)]
  have u6 : 110592*z6 ≤ (-117407)*v 6 := by
    dsimp only [z6]; linarith only [u7, hi 6 (by decide)]
  let z5 := (-1)*v 5 + z6
  have l5 : (-1889333)*v 5 ≤ 995328*z5 := by
    dsimp only [z5]; linarith only [l6, lo 5 (by decide)]
  have u5 : 995328*z5 ≤ (-1582363)*v 5 := by
    dsimp only [z5]; linarith only [u6, hi 5 (by decide)]
  let z4 := (-1)*v 4 + z5
  have l4 : (-17409289)*v 4 ≤ 7962624*z4 := by
    dsimp only [z4]; linarith only [l5, lo 4 (by decide)]
  have u4 : 8957952*z4 ≤ (-16869767)*v 4 := by
    dsimp only [z4]; linarith only [u5, hi 4 (by decide)]
  let z3 := (0)*v 3 + z4
  have l3 : (-87046445)*v 3 ≤ 63700992*z3 := by
    dsimp only [z3]; linarith only [l4, lo 3 (by decide)]
  have u3 : 80621568*z3 ≤ (-84348835)*v 3 := by
    dsimp only [z3]; linarith only [u4, hi 3 (by decide)]
  let z2 := (1)*v 2 + z3
  have l2 : (74375711)*v 2 ≤ 509607936*z2 := by
    dsimp only [z2]; linarith only [l3, lo 2 (by decide)]
  have u2 : 725594112*z2 ≤ (303849937)*v 2 := by
    dsimp only [z2]; linarith only [u3, hi 2 (by decide)]
  let z1 := (1)*v 1 + z2
  have l1 : (4958349979)*v 1 ≤ 4586471424*z1 := by
    dsimp only [z1]; linarith only [l2, hi 1 (by decide)]
  have u1 : 5804752896*z1 ≤ (7324002581)*v 1 := by
    dsimp only [z1]; linarith only [u2, lo 1 (by decide)]
  let z0 := (1)*v 0 + z1
  have l0 : (66069992711)*v 0 ≤ 41278242816*z0 := by
    dsimp only [z0]; linarith only [l1, hi 0 (by decide)]
  have u0 : 46438023168*z0 ≤ (83058036073)*v 0 := by
    dsimp only [z0]; linarith only [u1, lo 0 (by decide)]
  have heq : z0 = (1)*v 0 + (1)*v 1 + (1)*v 2 + (0)*v 3 + (-1)*v 4 + (-1)*v 5 + (-1)*v 6 + (-1)*v 7 + (0)*v 8 + (1)*v 9 + (1)*v 10 + (0)*v 11 + e := by dsimp [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]; ring
  rw [← heq]
  constructor <;> linarith only [l0,u0,hv]

end BeattyRatio

namespace BeattyRatio
open OMA.S_mo_258155
def Good (n : ℕ) : Prop :=
  0 < b n ∧ 3*(∑ i ∈ Finset.range (n+1), b i) ≤ 8*b n ∧
  (0 < n → 8*b (n-1) ≤ 5*b n) ∧ (5 ≤ n → 5*b n ≤ 9*b (n-1))

theorem early (n : ℕ) (hn : n ≤ 16) : Good n := by
  have h0 : b 0 = 1 := by simp [b,c]
  have h1 : b 1 = 3 := by
    have h := cb 1
    norm_num [conv, Finset.sum_range_succ,g,val,h0] at h
    omega
  have h2 : b 2 = 5 := by
    have h := cb 2
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1] at h
    omega
  have h3 : b 3 = 9 := by
    have h := cb 3
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2] at h
    omega
  have h4 : b 4 = 17 := by
    have h := cb 4
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3] at h
    omega
  have h5 : b 5 = 30 := by
    have h := cb 5
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4] at h
    omega
  have h6 : b 6 = 52 := by
    have h := cb 6
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5] at h
    omega
  have h7 : b 7 = 90 := by
    have h := cb 7
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6] at h
    omega
  have h8 : b 8 = 154 := by
    have h := cb 8
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7] at h
    omega
  have h9 : b 9 = 262 := by
    have h := cb 9
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8] at h
    omega
  have h10 : b 10 = 446 := by
    have h := cb 10
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9] at h
    omega
  have h11 : b 11 = 758 := by
    have h := cb 11
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10] at h
    omega
  have h12 : b 12 = 1285 := by
    have h := cb 12
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] at h
    omega
  have h13 : b 13 = 2176 := by
    have h := cb 13
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] at h
    omega
  have h14 : b 14 = 3683 := by
    have h := cb 14
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13] at h
    omega
  have h15 : b 15 = 6230 := by
    have h := cb 15
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14] at h
    omega
  have h16 : b 16 = 10533 := by
    have h := cb 16
    norm_num [conv, Finset.sum_range_succ,g,val,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15] at h
    omega
  interval_cases n <;> norm_num [Good, Finset.sum_range_succ, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
theorem tail_bound (m : ℕ) (h : ∀ i ≤ m, Good i) :
    let e := -(∑ i ∈ Finset.range (m+1), d (m+13-i)*b i);
    -8*b m ≤ 3*e ∧ 3*e ≤ 8*b m := by
  dsimp only
  have he : |∑ i ∈ Finset.range (m+1), d (m+13-i)*b i| ≤ ∑ i ∈ Finset.range (m+1), b i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp := (h i (by omega)).1
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_left hp.le (dbound _)
  have hm := (h m le_rfl).2.1
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> omega
theorem twelve (m : ℕ) :
    b (m+13) = (1)*b (m+12) + (1)*b (m+11) + (1)*b (m+10) + (0)*b (m+9) + (-1)*b (m+8) + (-1)*b (m+7) + (-1)*b (m+6) + (-1)*b (m+5) + (0)*b (m+4) + (1)*b (m+3) + (1)*b (m+2) + (0)*b (m+1) - ∑ i ∈ Finset.range (m+1), d (m+13-i)*b i := by
  have h := cd (m+10)
  change ∑ i ∈ Finset.range ((m+1)+13), d (m+13-i)*b i = 0 at h
  rw [Finset.sum_range_add] at h
  have expand (F : ℕ → ℤ) : (∑ i ∈ Finset.range 13, F i) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 + F 10 + F 11 + F 12 := by simp [Finset.sum_range_succ]
  rw [expand] at h
  have t0 : m+13-(m+1+0) = 12 := by omega
  have t1 : m+13-(m+1+1) = 11 := by omega
  have t2 : m+13-(m+1+2) = 10 := by omega
  have t3 : m+13-(m+1+3) = 9 := by omega
  have t4 : m+13-(m+1+4) = 8 := by omega
  have t5 : m+13-(m+1+5) = 7 := by omega
  have t6 : m+13-(m+1+6) = 6 := by omega
  have t7 : m+13-(m+1+7) = 5 := by omega
  have t8 : m+13-(m+1+8) = 4 := by omega
  have t9 : m+13-(m+1+9) = 3 := by omega
  have t10 : m+13-(m+1+10) = 2 := by omega
  have t11 : m+13-(m+1+11) = 1 := by omega
  have t12 : m+13-(m+1+12) = 0 := by omega
  simp only [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12] at h
  have d0 : d 0 = 1 := by norm_num [d,g,val,shift]
  have d1 : d 1 = -1 := by norm_num [d,g,val,shift]
  have d2 : d 2 = -1 := by norm_num [d,g,val,shift]
  have d3 : d 3 = -1 := by norm_num [d,g,val,shift]
  have d4 : d 4 = 0 := by norm_num [d,g,val,shift]
  have d5 : d 5 = 1 := by norm_num [d,g,val,shift]
  have d6 : d 6 = 1 := by norm_num [d,g,val,shift]
  have d7 : d 7 = 1 := by norm_num [d,g,val,shift]
  have d8 : d 8 = 1 := by norm_num [d,g,val,shift]
  have d9 : d 9 = 0 := by norm_num [d,g,val,shift]
  have d10 : d 10 = -1 := by norm_num [d,g,val,shift]
  have d11 : d 11 = -1 := by norm_num [d,g,val,shift]
  have d12 : d 12 = 0 := by norm_num [d,g,val,shift]
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,Nat.add_assoc,Nat.reduceAdd] at h
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem all_good (n : ℕ) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 16
    · exact early n hs
    obtain ⟨m,rfl⟩ : ∃ m, n = m+13 := ⟨n-13, by omega⟩
    let v := fun j : ℕ => b (m+12-j)
    let e := -(∑ i ∈ Finset.range (m+1), d (m+13-i)*b i)
    have hlo (j : ℕ) (hj : j < 12) : 8*v (j+1) ≤ 5*v j := by
      dsimp [v]
      rw [show m+12-(j+1) = (m+12-j)-1 by omega]
      exact (ih (m+12-j) (by omega)).2.2.1 (by omega)
    have hhi (j : ℕ) (hj : j < 12) : 5*v j ≤ 9*v (j+1) := by
      dsimp [v]
      rw [show m+12-(j+1) = (m+12-j)-1 by omega]
      exact (ih (m+12-j) (by omega)).2.2.2 (by omega)
    obtain ⟨hle,hue⟩ := tail_bound m (fun i hi => ih i (by omega))
    have vt : v 12 = b m := by rfl
    rw [← vt] at hle hue
    have vp : 0 < v 0 := by simpa [v] using (ih (m+12) (by omega)).1
    obtain ⟨h1,h2⟩ := box v e hlo hhi hle hue vp.le
    dsimp [v,e] at h1 h2
    have q0 : m+12-0 = m+12 := by rfl
    have q1 : m+12-1 = m+11 := by rfl
    have q2 : m+12-2 = m+10 := by rfl
    have q3 : m+12-3 = m+9 := by rfl
    have q4 : m+12-4 = m+8 := by rfl
    have q5 : m+12-5 = m+7 := by rfl
    have q6 : m+12-6 = m+6 := by rfl
    have q7 : m+12-7 = m+5 := by rfl
    have q8 : m+12-8 = m+4 := by rfl
    have q9 : m+12-9 = m+3 := by rfl
    have q10 : m+12-10 = m+2 := by rfl
    have q11 : m+12-11 = m+1 := by rfl
    simp only [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11] at h1 h2
    have hb := twelve m
    have lower : 8*b (m+12) ≤ 5*b (m+13) := by linarith only [hb,h1]
    have upper : 5*b (m+13) ≤ 9*b (m+12) := by linarith only [hb,h2]
    have prev := ih (m+12) (by omega)
    have pos := prev.1
    refine ⟨by omega, ?_, fun _ => lower, fun _ => upper⟩
    rw [Finset.sum_range_succ]
    have mass := prev.2.1
    linarith only [mass, lower]

theorem answer (n : ℕ) : 0 ≤ c n ↔ Even n := by
  have hb := (all_good n).1
  unfold b at hb
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul] at hb
    exact iff_of_true hb.le he
  · rw [ho.neg_one_pow, neg_one_mul] at hb
    exact iff_of_false (by omega) (Nat.not_even_iff_odd.mpr ho)

end BeattyRatio

theorem OMA.solution : type_of% @OMA.S_mo_258155.main := BeattyRatio.answer
