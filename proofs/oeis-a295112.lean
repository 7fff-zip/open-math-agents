import OMAStatements.S_oeis_a295112
import Mathlib

namespace PfA295112

open OMA.S_oeis_a295112 Filter

lemma L1 (n m : ℕ) : ((n+1).choose m : ℚ) * ((n:ℚ) + 1 - m) = (n+1) * (n.choose m : ℚ) := by
  by_cases h : m ≤ n + 1
  · have := Nat.choose_mul_succ_eq n m
    have h2 : (((n + 1 - m : ℕ)) : ℚ) = (n:ℚ) + 1 - m := by
      rw [Nat.cast_sub h]; push_cast; ring
    have h3 : ((n.choose m * (n+1) : ℕ) : ℚ) = (((n+1).choose m * (n + 1 - m) : ℕ) : ℚ) := by
      rw [this]
    push_cast at h3
    rw [h2] at h3
    linarith
  · rw [not_le] at h
    rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L2 (n m : ℕ) : (n.choose (m+1) : ℚ) * ((m:ℚ) + 1) = (n.choose m : ℚ) * ((n:ℚ) - m) := by
  by_cases h : m ≤ n
  · have := Nat.choose_succ_right_eq n m
    have h2 : (((n - m : ℕ)) : ℚ) = (n:ℚ) - m := by
      rw [Nat.cast_sub h]
    have h3 : ((n.choose (m+1) * (m+1) : ℕ) : ℚ) = ((n.choose m * (n - m) : ℕ) : ℚ) := by
      rw [this]
    push_cast at h3
    rw [h2] at h3
    linarith
  · rw [not_le] at h
    rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L3 (k : ℕ) : (((2*(k+1)).choose (k+1) : ℕ) : ℚ) * ((k:ℚ)+1) = 2 * (2*k+1) * ((2*k).choose k : ℚ) := by
  have := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom] at this
  have h3 : (((k+1) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) = ((2 * (2 * k + 1) * (2 * k).choose k : ℕ) : ℚ) := by
    rw [this]
  push_cast at h3
  linarith

noncomputable def F (n k : ℕ) : ℚ := (n.choose (2*k) : ℚ) * ((2*k).choose k : ℚ) / (2 * (k:ℚ) - 1)

noncomputable def G (n k : ℕ) : ℚ :=
  -4 * (k:ℚ)^2 * ((n+3).choose (2*k) : ℚ) * ((2*k).choose k : ℚ) / (((n:ℚ)+2)*((n:ℚ)+3))

set_option maxHeartbeats 1600000 in
lemma term_id (n k : ℕ) :
    3*((n:ℚ)+1) * F n k + (5 - n) * F (n+1) k - (3*n+7) * F (n+2) k + (n+3) * F (n+3) k
      = G n (k+1) - G n k := by
  have hk : (2 * (k:ℚ) - 1) ≠ 0 := by
    intro h
    have : (2 * k : ℚ) = 1 := by linarith
    have h2 : (2 * k : ℕ) = 1 := by exact_mod_cast this
    omega
  have e3 := L1 (n+2) (2*k)
  have e2 := L1 (n+1) (2*k)
  have e1 := L1 n (2*k)
  have f1 := L2 (n+3) (2*k)
  have f2 := L2 (n+3) (2*k+1)
  have g1 := L3 k
  push_cast at e3 e2 e1 f1 f2 g1
  have hn1 : ((n:ℚ)+1) ≠ 0 := by positivity
  have hn2 : ((n:ℚ)+2) ≠ 0 := by positivity
  have hn3 : ((n:ℚ)+3) ≠ 0 := by positivity
  set b3 : ℚ := ((n+3).choose (2*k) : ℚ) with hb3
  set c : ℚ := ((2*k).choose k : ℚ) with hc
  have b2 : ((n+2).choose (2*k) : ℚ) = b3 * ((n:ℚ)+3-2*k) / ((n:ℚ)+3) := by
    field_simp
    push_cast at e3
    nlinarith [e3]
  have b1 : ((n+1).choose (2*k) : ℚ) = ((n+2).choose (2*k) : ℚ) * ((n:ℚ)+2-2*k) / ((n:ℚ)+2) := by
    field_simp
    push_cast at e2
    nlinarith [e2]
  have b0 : (n.choose (2*k) : ℚ) = ((n+1).choose (2*k) : ℚ) * ((n:ℚ)+1-2*k) / ((n:ℚ)+1) := by
    field_simp
    nlinarith [e1]
  have q1 : ((n+3).choose (2*k+1) : ℚ) = b3 * ((n:ℚ)+3-2*k) / (2*k+1) := by
    have : (2*(k:ℚ)+1) ≠ 0 := by positivity
    field_simp
    push_cast at f1
    nlinarith [f1]
  have q2 : ((n+3).choose (2*k+1+1) : ℚ) = ((n+3).choose (2*k+1) : ℚ) * ((n:ℚ)+2-2*k) / (2*k+2) := by
    have : (2*(k:ℚ)+2) ≠ 0 := by positivity
    field_simp
    push_cast at f2
    nlinarith [f2]
  have c1 : (((2*k+1+1).choose (k+1) : ℕ) : ℚ) = 2*(2*k+1)*c/((k:ℚ)+1) := by
    have : ((k:ℚ)+1) ≠ 0 := by positivity
    have e22 : 2*(k+1) = 2*k+1+1 := by ring
    rw [e22] at g1
    field_simp
    linarith [g1]
  have e22 : 2*(k+1) = 2*k+1+1 := by ring
  unfold G F
  rw [e22]
  push_cast
  simp only [← hb3, ← hc]
  rw [b0, b1, b2, q2, q1, c1]
  have : (2*(k:ℚ)+1) ≠ 0 := by positivity
  have : (2*(k:ℚ)+2) ≠ 0 := by positivity
  have : ((k:ℚ)+1) ≠ 0 := by positivity
  have hk2 : (2 * ((k:ℚ) + 1) - 1) ≠ 0 := by
    intro h; have : (2 * (k:ℚ) + 1) = 0 := by linarith
    contradiction
  field_simp
  ring

lemma a_ext (n N : ℕ) (h : n + 1 ≤ N) : a n = ∑ k ∈ Finset.range N, F n k := by
  unfold a F
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro k hk hk2
  simp only [Finset.mem_range] at hk hk2
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem rec3 (n : ℕ) :
    3*((n:ℚ)+1) * a n + (5 - n) * a (n+1) - (3*n+7) * a (n+2) + (n+3) * a (n+3) = 0 := by
  have N : n + 4 = n + 4 := rfl
  rw [a_ext n (n+4) (by omega), a_ext (n+1) (n+4) (by omega), a_ext (n+2) (n+4) (by omega),
    a_ext (n+3) (n+4) (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have : ∀ k ∈ Finset.range (n+4), 3*((n:ℚ)+1) * F n k + (5 - n) * F (n+1) k - (3*n+7) * F (n+2) k + (n+3) * F (n+3) k
      = G n (k+1) - G n k := fun k _ => term_id n k
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub]
  have h1 : G n (n+4) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h2 : G n 0 = 0 := by unfold G; simp
  rw [h1, h2]; ring

noncomputable def lw (n : ℚ) : ℚ := (48*n^3 - 72*n^2 - 9*n - 640) / (16*n^3)
noncomputable def uw (n : ℚ) : ℚ := (48*n^2 - 72*n - 9) / (16*n^2)

lemma cLo_ok (n : ℚ) (hn : 12 ≤ n) : 0 ≤ 3*n+7-(n+3)*lw (n+2) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 ≤ m ∧ n = 12 + m := ⟨n - 12, by linarith, by ring⟩
  have h0 : (12 + m : ℚ) ≠ 0 := by positivity
  have h1 : (12 + m + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (12 + m + 2 : ℚ) ≠ 0 := by positivity
  have key : 3*(12+m)+7-((12+m)+3)*lw ((12+m)+2) = (135362 + 26437*m^1 + 1761*m^2 + 40*m^3) / (43904 + 9408*m^1 + 672*m^2 + 16*m^3) := by
    simp only [lw, uw]
    field_simp
    ring
  have hp : 0 ≤ (135362 + 26437*m^1 + 1761*m^2 + 40*m^3) / (43904 + 9408*m^1 + 672*m^2 + 16*m^3) := by positivity
  rw [← key] at hp
  linarith

lemma cHi_ok (n : ℚ) (hn : 12 ≤ n) : 0 ≤ 3*n+7-(n+3)*uw (n+2) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 ≤ m ∧ n = 12 + m := ⟨n - 12, by linarith, by ring⟩
  have h0 : (12 + m : ℚ) ≠ 0 := by positivity
  have h1 : (12 + m + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (12 + m + 2 : ℚ) ≠ 0 := by positivity
  have key : 3*(12+m)+7-((12+m)+3)*uw ((12+m)+2) = (8983 + 1201*m^1 + 40*m^2) / (3136 + 448*m^1 + 16*m^2) := by
    simp only [lw, uw]
    field_simp
    ring
  have hp : 0 ≤ (8983 + 1201*m^1 + 40*m^2) / (3136 + 448*m^1 + 16*m^2) := by positivity
  rw [← key] at hp
  linarith

lemma Gap_ok (n : ℚ) (hn : 12 ≤ n) : uw n < lw (n+1) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 ≤ m ∧ n = 12 + m := ⟨n - 12, by linarith, by ring⟩
  have h0 : (12 + m : ℚ) ≠ 0 := by positivity
  have h1 : (12 + m + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (12 + m + 2 : ℚ) ≠ 0 := by positivity
  have key : lw ((12+m)+1) - uw (12+m) = (908496 + 315696*m^1 + 33824*m^2 + 1152*m^3) / (80990208 + 32188416*m^1 + 5115136*m^2 + 406272*m^3 + 16128*m^4 + 256*m^5) := by
    simp only [lw, uw]
    field_simp
    ring
  have hp : 0 < (908496 + 315696*m^1 + 33824*m^2 + 1152*m^3) / (80990208 + 32188416*m^1 + 5115136*m^2 + 406272*m^3 + 16128*m^4 + 256*m^5) := by positivity
  rw [← key] at hp
  linarith

lemma Qlo_ok (n : ℚ) (hn : 12 ≤ n) : 0 ≤ (3*n+7-(n+3)*lw (n+2))*lw n*lw (n+1)+(n-5)*lw n-3*(n+1) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 ≤ m ∧ n = 12 + m := ⟨n - 12, by linarith, by ring⟩
  have h0 : (12 + m : ℚ) ≠ 0 := by positivity
  have h1 : (12 + m + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (12 + m + 2 : ℚ) ≠ 0 := by positivity
  have key : (3*(12+m)+7-((12+m)+3)*lw ((12+m)+2))*lw (12+m)*lw ((12+m)+1)+((12+m)-5)*lw (12+m)-3*((12+m)+1) = (318474271593897984 + 322786413929336832*m^1 + 140150388316032000*m^2 + 34884036006236160*m^3 + 5563476016249760*m^4 + 597535167037872*m^5 + 43942051005472*m^6 + 2190833398032*m^7 + 71017083264*m^8 + 1353625088*m^9 + 11534336*m^10) / (1179727140678008832 + 1114906968113283072*m^1 + 482747047993147392*m^2 + 126636285619077120*m^3 + 22415114351149056*m^4 + 2820335128805376*m^5 + 258657935163392*m^6 + 17421874495488*m^7 + 855317544960*m^8 + 29849223168*m^9 + 702873600*m^10 + 10027008*m^11 + 65536*m^12) := by
    simp only [lw, uw]
    field_simp
    ring
  have hp : 0 ≤ (318474271593897984 + 322786413929336832*m^1 + 140150388316032000*m^2 + 34884036006236160*m^3 + 5563476016249760*m^4 + 597535167037872*m^5 + 43942051005472*m^6 + 2190833398032*m^7 + 71017083264*m^8 + 1353625088*m^9 + 11534336*m^10) / (1179727140678008832 + 1114906968113283072*m^1 + 482747047993147392*m^2 + 126636285619077120*m^3 + 22415114351149056*m^4 + 2820335128805376*m^5 + 258657935163392*m^6 + 17421874495488*m^7 + 855317544960*m^8 + 29849223168*m^9 + 702873600*m^10 + 10027008*m^11 + 65536*m^12) := by positivity
  rw [← key] at hp
  linarith

lemma Qhi_ok (n : ℚ) (hn : 12 ≤ n) : (3*n+7-(n+3)*uw (n+2))*uw n*uw (n+1)+(n-5)*uw n-3*(n+1) ≤ 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 ≤ m ∧ n = 12 + m := ⟨n - 12, by linarith, by ring⟩
  have h0 : (12 + m : ℚ) ≠ 0 := by positivity
  have h1 : (12 + m + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (12 + m + 2 : ℚ) ≠ 0 := by positivity
  have key : -((3*(12+m)+7-((12+m)+3)*uw ((12+m)+2))*uw (12+m)*uw ((12+m)+1)+((12+m)-5)*uw (12+m)-3*((12+m)+1)) = (33854578497792 + 16464566708352*m^1 + 3332612457360*m^2 + 359354847600*m^3 + 21771188352*m^4 + 702632448*m^5 + 9437184*m^6) / (45014008725504 + 28360474361856*m^1 + 7812855889920*m^2 + 1229186924544*m^3 + 120796217344*m^4 + 7593000960*m^5 + 298123264*m^6 + 6684672*m^7 + 65536*m^8) := by
    simp only [lw, uw]
    field_simp
    ring
  have hp : 0 ≤ (33854578497792 + 16464566708352*m^1 + 3332612457360*m^2 + 359354847600*m^3 + 21771188352*m^4 + 702632448*m^5 + 9437184*m^6) / (45014008725504 + 28360474361856*m^1 + 7812855889920*m^2 + 1229186924544*m^3 + 120796217344*m^4 + 7593000960*m^5 + 298123264*m^6 + 6684672*m^7 + 65536*m^8) := by positivity
  rw [← key] at hp
  linarith


lemma a_rec (n : ℕ) : a (n+3) = ((3*(n:ℚ)+7) * a (n+2) - (5 - n) * a (n+1) - 3*((n:ℚ)+1) * a n) / ((n:ℚ)+3) := by
  have h := rec3 n
  have : ((n:ℚ)+3) ≠ 0 := by positivity
  field_simp
  linarith

lemma a0 : a 0 = -1 := by norm_num [a]
lemma a1 : a 1 = -1 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
lemma a2 : a 2 = 1 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
lemma a3 : a 3 = 5 := by
  rw [a_rec 0, a2, a1, a0]; norm_num
lemma a4 : a 4 = 13 := by
  rw [a_rec 1, a3, a2, a1]; norm_num
lemma a5 : a 5 = 29 := by
  rw [a_rec 2, a4, a3, a2]; norm_num
lemma a6 : a 6 = 63 := by
  rw [a_rec 3, a5, a4, a3]; norm_num
lemma a7 : a 7 = 139 := by
  rw [a_rec 4, a6, a5, a4]; norm_num
lemma a8 : a 8 = 317 := by
  rw [a_rec 5, a7, a6, a5]; norm_num
lemma a9 : a 9 = 749 := by
  rw [a_rec 6, a8, a7, a6]; norm_num
lemma a10 : a 10 = 1827 := by
  rw [a_rec 7, a9, a8, a7]; norm_num
lemma a11 : a 11 = 4575 := by
  rw [a_rec 8, a10, a9, a8]; norm_num
lemma a12 : a 12 = 11699 := by
  rw [a_rec 9, a11, a10, a9]; norm_num
lemma a13 : a 13 = 30419 := by
  rw [a_rec 10, a12, a11, a10]; norm_num
lemma a14 : a 14 = 80161 := by
  rw [a_rec 11, a13, a12, a11]; norm_num
lemma a15 : a 15 = 213573 := by
  rw [a_rec 12, a14, a13, a12]; norm_num
lemma a16 : a 16 = 574253 := by
  rw [a_rec 13, a15, a14, a13]; norm_num
lemma a17 : a 17 = 1556077 := by
  rw [a_rec 14, a16, a15, a14]; norm_num
lemma a18 : a 18 = 4244835 := by
  rw [a_rec 15, a17, a16, a15]; norm_num
lemma a19 : a 19 = 11647151 := by
  rw [a_rec 16, a18, a17, a16]; norm_num
lemma a20 : a 20 = 32122231 := by
  rw [a_rec 17, a19, a18, a17]; norm_num
lemma a21 : a 21 = 88995879 := by
  rw [a_rec 18, a20, a19, a18]; norm_num
lemma a22 : a 22 = 247573565 := by
  rw [a_rec 19, a21, a20, a19]; norm_num
lemma a23 : a 23 = 691246369 := by
  rw [a_rec 20, a22, a21, a20]; norm_num
lemma a24 : a 24 = 1936445619 := by
  rw [a_rec 21, a23, a22, a21]; norm_num
lemma a25 : a 25 = 5441165699 := by
  rw [a_rec 22, a24, a23, a22]; norm_num

lemma step_lo (n x y z lx ly Lz : ℚ) (hn : 5 < n) (hlx : 0 < lx) (hly : 0 < ly)
    (hx : lx < x) (hy : ly < y)
    (hz : (n+3)*x*y*z = (3*n+7)*x*y + (n-5)*x - 3*(n+1))
    (hQ : 0 ≤ (3*n+7-(n+3)*Lz)*lx*ly + (n-5)*lx - 3*(n+1))
    (hc : 0 ≤ 3*n+7-(n+3)*Lz) : Lz < z := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy : 0 < x*y := mul_pos hx0 hy0
  have h1 : lx*ly ≤ x*y := by nlinarith [mul_pos (sub_pos.mpr hx) hy0, mul_pos hlx (sub_pos.mpr hy)]
  have h2 : (3*n+7-(n+3)*Lz)*(lx*ly) ≤ (3*n+7-(n+3)*Lz)*(x*y) := mul_le_mul_of_nonneg_left h1 hc
  by_contra hcon
  push Not at hcon
  have h3 : (n+3)*x*y*z ≤ (n+3)*x*y*Lz := by
    have : 0 ≤ (n+3)*x*y := by positivity
    exact mul_le_mul_of_nonneg_left hcon this
  have h4 : (n-5)*lx < (n-5)*x := mul_lt_mul_of_pos_left hx (by linarith)
  nlinarith

lemma step_hi (n x y z ux uy Uz : ℚ) (hn : 5 < n) (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : x < ux) (hy : y < uy)
    (hz : (n+3)*x*y*z = (3*n+7)*x*y + (n-5)*x - 3*(n+1))
    (hQ : (3*n+7-(n+3)*Uz)*ux*uy + (n-5)*ux - 3*(n+1) ≤ 0)
    (hc : 0 ≤ 3*n+7-(n+3)*Uz) : z < Uz := by
  have hxy : 0 < x*y := mul_pos hx0 hy0
  have h1 : x*y ≤ ux*uy := by nlinarith [mul_pos (sub_pos.mpr hx) hy0, mul_pos (by linarith : 0 < ux) (sub_pos.mpr hy)]
  have h2 : (3*n+7-(n+3)*Uz)*(x*y) ≤ (3*n+7-(n+3)*Uz)*(ux*uy) := mul_le_mul_of_nonneg_left h1 hc
  by_contra hcon
  push Not at hcon
  have h3 : (n+3)*x*y*Uz ≤ (n+3)*x*y*z := by
    have : 0 ≤ (n+3)*x*y := by positivity
    exact mul_le_mul_of_nonneg_left hcon this
  have h4 : (n-5)*x < (n-5)*ux := mul_lt_mul_of_pos_left hx (by linarith)
  nlinarith

lemma lw_pos (n : ℚ) (hn : 12 ≤ n) : 0 < lw n := by
  unfold lw
  apply div_pos
  · nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ n - 12) (by linarith : (0:ℚ) ≤ n - 12), mul_nonneg (mul_nonneg (by linarith : (0:ℚ) ≤ n - 12) (by linarith : (0:ℚ) ≤ n - 12)) (by linarith : (0:ℚ) ≤ n)]
  · positivity

lemma ratio_rec (n : ℕ) (h0 : 0 < a n) (h1 : 0 < a (n+1)) (h2 : 0 < a (n+2)) :
    ((n:ℚ)+3) * (a (n+1) / a n) * (a (n+2) / a (n+1)) * (a (n+3) / a (n+2)) =
      (3*n+7) * (a (n+1) / a n) * (a (n+2) / a (n+1)) + (n-5) * (a (n+1) / a n) - 3*(n+1) := by
  have h := rec3 n
  have e0 := h0.ne'
  have e1 := h1.ne'
  have e2 := h2.ne'
  field_simp
  first | linear_combination (-1:ℚ) * h | linear_combination h | linear_combination (a n) * h | linear_combination (-(a n)) * h

theorem bounds (n : ℕ) (hn : 12 ≤ n) :
    0 < a n ∧ 0 < a (n+1) ∧ lw (n:ℚ) < a (n+1) / a n ∧ a (n+1) / a n < uw (n:ℚ) ∧
    lw ((n:ℚ)+1) < a (n+2) / a (n+1) ∧ a (n+2) / a (n+1) < uw ((n:ℚ)+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [a12, a13, a14]
    norm_num [lw, uw]
  | succ n hn ih =>
    obtain ⟨h0, h1, hl0, hu0, hl1, hu1⟩ := ih
    have hnq : (12:ℚ) ≤ n := by exact_mod_cast hn
    have hlp1 : 0 < lw ((n:ℚ)+1) := lw_pos _ (by linarith)
    have hlp0 : 0 < lw (n:ℚ) := lw_pos _ (by linarith)
    have h2 : 0 < a (n+2) := by
      have : 0 < a (n+2) / a (n+1) := lt_trans hlp1 hl1
      exact (div_pos_iff_of_pos_right h1).mp this
    have hr := ratio_rec n h0 h1 h2
    set x := a (n+1) / a n with hx
    set y := a (n+2) / a (n+1) with hy
    set z := a (n+3) / a (n+2) with hz
    have hlz : lw ((n:ℚ)+2) < z := by
      refine step_lo (n:ℚ) x y z (lw n) (lw ((n:ℚ)+1)) (lw ((n:ℚ)+2)) (by linarith) hlp0 hlp1 hl0 hl1 hr
        (by have := Qlo_ok (n:ℚ) hnq; linarith) (cLo_ok (n:ℚ) hnq)
    have huz : z < uw ((n:ℚ)+2) := by
      refine step_hi (n:ℚ) x y z (uw n) (uw ((n:ℚ)+1)) (uw ((n:ℚ)+2)) (by linarith) (by linarith) (by linarith) hu0 hu1 hr
        (Qhi_ok (n:ℚ) hnq) (cHi_ok (n:ℚ) hnq)
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · push_cast; exact hl1
    · push_cast; exact hu1
    · push_cast; rw [show (n:ℚ)+1+1 = n+2 by ring]; exact hlz
    · push_cast; rw [show (n:ℚ)+1+1 = n+2 by ring]; exact huz

lemma pos_a (n : ℕ) (h5 : 5 ≤ n) : 0 < a n := by
  by_cases h : 12 ≤ n
  · exact (bounds n h).1
  · push Not at h
    interval_cases n <;> norm_num [a5, a6, a7, a8, a9, a10, a11]

lemma rq_lt (n : ℕ) (h5 : 5 ≤ n) : a (n+1) / a n < a (n+2) / a (n+1) := by
  by_cases h : 12 ≤ n
  · obtain ⟨_, _, _, h1, h2, _⟩ := bounds n h
    have hq : (12:ℚ) ≤ n := by exact_mod_cast h
    have := Gap_ok (n:ℚ) hq
    linarith
  · push Not at h
    interval_cases n <;> norm_num [a5, a6, a7, a8, a9, a10, a11, a12, a13]

lemma strictMonoOn_nat {f : ℕ → ℝ} {N : ℕ} (h : ∀ n, N ≤ n → f n < f (n+1)) :
    StrictMonoOn f (Set.Ici N) := by
  intro i hi j hj hij
  simp only [Set.mem_Ici] at hi hj
  induction j, hj using Nat.le_induction with
  | base => exact absurd hi (not_le.mpr hij)
  | succ j hj ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h1 | h1
    · exact lt_trans (ih h1) (h j hj)
    · subst h1; exact h i hi

lemma ratio_mono : StrictMonoOn ratio (Set.Ici 5) := by
  apply strictMonoOn_nat
  intro n hn
  have h0 := pos_a n hn
  have h1 := pos_a (n+1) (by omega)
  have h2 := rq_lt n hn
  unfold ratio
  have h3 : ((a (n+1) / a n : ℚ) : ℝ) < ((a (n+2) / a (n+1) : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3

lemma lw_cast (n : ℕ) (hn : 1 ≤ n) : ((lw (n:ℚ) : ℚ) : ℝ) =
    3 - 9/2*(1/(n:ℝ)) - 9/16*(1/(n:ℝ))^2 - 40*(1/(n:ℝ))^3 := by
  have : (n:ℝ) ≠ 0 := by positivity
  unfold lw
  push_cast
  field_simp
  ring

lemma uw_cast (n : ℕ) (hn : 1 ≤ n) : ((uw (n:ℚ) : ℚ) : ℝ) =
    3 - 9/2*(1/(n:ℝ)) - 9/16*(1/(n:ℝ))^2 := by
  have : (n:ℝ) ≠ 0 := by positivity
  unfold uw
  push_cast
  field_simp
  ring

lemma ratio_tendsto : Tendsto ratio atTop (nhds 3) := by
  have h0 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hl : Tendsto (fun n : ℕ => 3 - 9/2*(1/(n:ℝ)) - 9/16*(1/(n:ℝ))^2 - 40*(1/(n:ℝ))^3) atTop (nhds 3) := by
    have := ((tendsto_const_nhds (x := (3:ℝ))).sub (h0.const_mul (9/2))).sub ((h0.pow 2).const_mul (9/16))
    have := this.sub ((h0.pow 3).const_mul 40)
    simpa using this
  have hu : Tendsto (fun n : ℕ => 3 - 9/2*(1/(n:ℝ)) - 9/16*(1/(n:ℝ))^2) atTop (nhds 3) := by
    have := ((tendsto_const_nhds (x := (3:ℝ))).sub (h0.const_mul (9/2))).sub ((h0.pow 2).const_mul (9/16))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 12] with n hn
    obtain ⟨h0, h1, hl0, hu0, -⟩ := bounds n hn
    rw [← lw_cast n (by omega)]
    unfold ratio
    have : ((lw (n:ℚ) : ℚ) : ℝ) ≤ ((a (n+1) / a n : ℚ) : ℝ) := by exact_mod_cast hl0.le
    push_cast at this ⊢
    exact this
  · filter_upwards [eventually_ge_atTop 12] with n hn
    obtain ⟨h0, h1, hl0, hu0, -⟩ := bounds n hn
    rw [← uw_cast n (by omega)]
    unfold ratio
    have : ((a (n+1) / a n : ℚ) : ℝ) ≤ ((uw (n:ℚ) : ℚ) : ℝ) := by exact_mod_cast hu0.le
    push_cast at this ⊢
    exact this

lemma Kb_ok (n : ℚ) (hn : 12 ≤ n) : n*(n+1)*(uw (n+1) - lw n) ≤ (41/10) * lw n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℚ, 0 ≤ m ∧ n = 12 + m := ⟨n - 12, by linarith, by ring⟩
  have h0 : (12 + m : ℚ) ≠ 0 := by positivity
  have h1 : (12 + m + 1 : ℚ) ≠ 0 := by positivity
  have key : (41/10) * lw (12+m) - (12+m)*((12+m)+1)*(uw ((12+m)+1) - lw (12+m)) = ((25323703861248/5:ℚ) + (21578784473088/5:ℚ)*m^1 + (7558940381184/5:ℚ)*m^2 + (1454544545792/5:ℚ)*m^3 + (170244867968/5:ℚ)*m^4 + 2500524544*m^5 + (565301376/5:ℚ)*m^6 + (14434816/5:ℚ)*m^7 + (159744/5:ℚ)*m^8) / (2066969788416 + 1351480246272*m^1 + 386537619456*m^2 + 63163072512*m^3 + 6449725440*m^4 + 421429248*m^5 + 17207296*m^6 + 401408*m^7 + 4096*m^8) := by
    simp only [lw, uw]
    field_simp
    ring
  have hp : 0 ≤ ((25323703861248/5:ℚ) + (21578784473088/5:ℚ)*m^1 + (7558940381184/5:ℚ)*m^2 + (1454544545792/5:ℚ)*m^3 + (170244867968/5:ℚ)*m^4 + 2500524544*m^5 + (565301376/5:ℚ)*m^6 + (14434816/5:ℚ)*m^7 + (159744/5:ℚ)*m^8) / (2066969788416 + 1351480246272*m^1 + 386537619456*m^2 + 63163072512*m^3 + 6449725440*m^4 + 421429248*m^5 + 17207296*m^6 + 401408*m^7 + 4096*m^8) := by positivity
  rw [← key] at hp
  linarith

lemma pos_a_r (n : ℕ) (h5 : 5 ≤ n) : 0 < ((a n : ℚ) : ℝ) := by exact_mod_cast pos_a n h5

lemma ratio_pos (n : ℕ) (h5 : 5 ≤ n) : 0 < ratio n := by
  unfold ratio
  have := pos_a_r n h5
  have := pos_a_r (n+1) (by omega)
  positivity

noncomputable def xr (n : ℕ) : ℝ := Real.log ((a n : ℚ) : ℝ)
noncomputable def dl (n : ℕ) : ℝ := Real.log (ratio n)
noncomputable def gg (n : ℕ) : ℝ := xr (n+1) / ((n:ℝ)+1) - xr n / (n:ℝ)

lemma xr_succ (n : ℕ) (h5 : 5 ≤ n) : xr (n+1) = xr n + dl n := by
  unfold xr dl ratio
  have h0 := pos_a_r n h5
  have h1 := pos_a_r (n+1) (by omega)
  rw [← Real.log_mul h0.ne' (by positivity)]
  congr 1
  field_simp

lemma rootRatio_eq (n : ℕ) (h5 : 5 ≤ n) : rootRatio n = Real.exp (gg n) := by
  unfold rootRatio gg xr
  have h0 := pos_a_r n h5
  have h1 := pos_a_r (n+1) (by omega)
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h0, ← Real.exp_sub]
  congr 1
  push_cast
  ring

lemma gg_diff (n : ℕ) (h5 : 5 ≤ n) :
    gg (n+1) - gg n = (2 * xr n - (n:ℝ)*((n:ℝ)+3) * dl n + (n:ℝ)*((n:ℝ)+1) * dl (n+1)) /
      ((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have e1 := xr_succ n h5
  have e2 := xr_succ (n+1) (by omega)
  unfold gg
  rw [e2, e1]
  push_cast
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def ww (n : ℕ) : ℝ := (n:ℝ) * dl n - xr n

lemma ww_succ (n : ℕ) (h5 : 5 ≤ n) : ww n < ww (n+1) := by
  have e1 := xr_succ n h5
  have hlt : dl n < dl (n+1) := by
    unfold dl
    exact Real.log_lt_log (ratio_pos n h5) (ratio_mono (by simpa using h5) (by simp; omega) (by omega))
  unfold ww
  rw [e1]
  push_cast
  nlinarith

lemma ww_mono : MonotoneOn ww (Set.Ici 5) :=
  (strictMonoOn_nat (fun n hn => ww_succ n hn)).monotoneOn

lemma ww_eq (n : ℕ) (h5 : 5 ≤ n) : ww n = Real.log ((ratio n)^n / ((a n : ℚ) : ℝ)) := by
  unfold ww dl xr
  rw [Real.log_div (pow_pos (ratio_pos n h5) n).ne' (pos_a_r n h5).ne', Real.log_pow]

lemma ww9 : Real.log 4 ≤ ww 9 := by
  rw [ww_eq 9 (by norm_num)]
  apply Real.log_le_log (by norm_num)
  norm_num [ratio, a9, a10]

lemma ww12 : 3 * Real.log 2 ≤ ww 12 := by
  rw [ww_eq 12 (by norm_num)]
  have : 3 * Real.log 2 = Real.log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  rw [this]
  apply Real.log_le_log (by norm_num)
  norm_num [ratio, a12, a13]

lemma K_big_q (n : ℕ) (hn : 12 ≤ n) :
    (n:ℚ)*((n:ℚ)+1)*((a (n+2) / a (n+1)) / (a (n+1) / a n) - 1) < 41/10 := by
  obtain ⟨h0, h1, hl0, hu0, hl1, hu1⟩ := bounds n hn
  have hq : (12:ℚ) ≤ n := by exact_mod_cast hn
  have hlw := lw_pos (n:ℚ) hq
  have hx0 : 0 < a (n+1) / a n := lt_trans hlw hl0
  have hy0 : 0 < a (n+2) / a (n+1) := lt_trans (lw_pos _ (by linarith)) hl1
  have hdiv : (a (n+2) / a (n+1)) / (a (n+1) / a n) < uw ((n:ℚ)+1) / lw (n:ℚ) := by
    rw [div_lt_div_iff₀ hx0 hlw]
    have : 0 < uw ((n:ℚ)+1) := lt_trans hy0 hu1
    nlinarith [mul_lt_mul_of_pos_left hl0 (lt_trans hy0 hu1), mul_lt_mul_of_pos_right hu1 hx0]
  have hn0 : 0 < (n:ℚ)*((n:ℚ)+1) := by positivity
  have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right hdiv 1) hn0
  have key : (n:ℚ)*((n:ℚ)+1)*(uw ((n:ℚ)+1) / lw (n:ℚ) - 1) =
      (n:ℚ)*((n:ℚ)+1)*(uw ((n:ℚ)+1) - lw (n:ℚ)) / lw (n:ℚ) := by
    field_simp
  have h3 : (n:ℚ)*((n:ℚ)+1)*(uw ((n:ℚ)+1) / lw (n:ℚ) - 1) ≤ 41/10 := by
    rw [key, div_le_iff₀ hlw]
    exact Kb_ok (n:ℚ) hq
  linarith

lemma K_small_q (n : ℕ) (hn : 9 ≤ n) (hn2 : n ≤ 11) :
    (n:ℚ)*((n:ℚ)+1)*((a (n+2) / a (n+1)) / (a (n+1) / a n) - 1) < 27/10 := by
  interval_cases n <;> norm_num [a9, a10, a11, a12, a13]

lemma ratio_succ_cast (n : ℕ) : ratio (n+1) / ratio n = (((a (n+2) / a (n+1)) / (a (n+1) / a n) : ℚ) : ℝ) := by
  unfold ratio
  push_cast
  rfl

lemma gg_anti_step (n : ℕ) (hn : 9 ≤ n) : gg (n+1) < gg n := by
  have h5 : 5 ≤ n := by omega
  have hd := gg_diff n h5
  have hnpos : (0:ℝ) < (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) := by positivity
  have hlt : gg (n+1) - gg n < 0 := by
    rw [hd]
    apply div_neg_of_neg_of_pos _ hnpos
    -- need n(n+1)(dl(n+1) - dl n) < 2 ww n
    have hrat : dl (n+1) - dl n ≤ ratio (n+1) / ratio n - 1 := by
      unfold dl
      rw [← Real.log_div (ratio_pos (n+1) (by omega)).ne' (ratio_pos n h5).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (ratio_pos (n+1) (by omega)) (ratio_pos n h5))
    have hK : (n:ℝ)*((n:ℝ)+1)*(ratio (n+1) / ratio n - 1) < 2 * ww n := by
      rw [ratio_succ_cast]
      have hl2 := Real.log_two_gt_d9
      by_cases h12 : 12 ≤ n
      · have := K_big_q n h12
        have h' : (n:ℝ)*((n:ℝ)+1)*((((a (n+2) / a (n+1)) / (a (n+1) / a n) : ℚ) : ℝ) - 1) < 41/10 := by
          have h'' := Rat.cast_lt (K := ℝ).mpr this
          push_cast at h'' ⊢
          exact h''
        have := ww_mono (show 12 ∈ Set.Ici 5 by simp) (show n ∈ Set.Ici 5 by simpa using h5) h12
        nlinarith [ww12]
      · push Not at h12
        have := K_small_q n hn (by omega)
        have h' : (n:ℝ)*((n:ℝ)+1)*((((a (n+2) / a (n+1)) / (a (n+1) / a n) : ℚ) : ℝ) - 1) < 27/10 := by
          have h'' := Rat.cast_lt (K := ℝ).mpr this
          push_cast at h'' ⊢
          exact h''
        have := ww_mono (show 9 ∈ Set.Ici 5 by simp) (show n ∈ Set.Ici 5 by simpa using h5) hn
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
        nlinarith [ww9]
    have hn0 : (0:ℝ) < (n:ℝ)*((n:ℝ)+1) := by positivity
    have := mul_le_mul_of_nonneg_left hrat hn0.le
    unfold ww at hK
    nlinarith
  linarith

lemma rootRatio_anti : StrictAntiOn rootRatio (Set.Ici 9) := by
  have := strictMonoOn_nat (f := fun n => - rootRatio n) (N := 9) (by
    intro n hn
    have h1 := rootRatio_eq n (by omega)
    have h2 := rootRatio_eq (n+1) (by omega)
    have h3 := Real.exp_lt_exp.mpr (gg_anti_step n hn)
    show - rootRatio n < - rootRatio (n+1)
    rw [h1, h2]
    linarith)
  intro i hi j hj hij
  have := this hi hj hij
  simp only at this
  linarith

lemma xr_sum (n : ℕ) (hn : 5 ≤ n) :
    xr n = (xr 5 - ∑ i ∈ Finset.range 5, dl i) + ∑ i ∈ Finset.range n, dl i := by
  induction n, hn using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    rw [xr_succ n hn, ih, Finset.sum_range_succ _ n]
    ring

lemma xr_div_tendsto : Tendsto (fun n : ℕ => xr n / (n:ℝ)) atTop (nhds (Real.log 3)) := by
  have hd : Tendsto dl atTop (nhds (Real.log 3)) :=
    (ratio_tendsto.log (by norm_num))
  have hc := hd.cesaro
  have h0 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 := (h0.const_mul (xr 5 - ∑ i ∈ Finset.range 5, dl i)).add hc
  simp only [mul_zero, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  rw [xr_sum n hn]
  have : (n:ℝ) ≠ 0 := by
    have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  field_simp

lemma rootRatio_tendsto : Tendsto rootRatio atTop (nhds 1) := by
  have h1 := xr_div_tendsto
  have h2 : Tendsto (fun n : ℕ => xr (n+1) / ((n:ℝ)+1)) atTop (nhds (Real.log 3)) := by
    have := h1.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp
  have h3 := (h2.sub h1)
  simp only [sub_self] at h3
  have h4 := (Real.continuous_exp.tendsto 0).comp h3
  simp only [Real.exp_zero, Function.comp_def] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  rw [rootRatio_eq n hn]
  rfl

end PfA295112

theorem OMA.solution : type_of% @OMA.S_oeis_a295112.main := by
  exact ⟨PfA295112.ratio_mono, PfA295112.ratio_tendsto, PfA295112.rootRatio_anti, PfA295112.rootRatio_tendsto⟩
