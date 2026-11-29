import OMAStatements.S_oeis_a000079

/-!
Reduction oeis-a000079.R1 (the Collatz map n -> n/2, 3n+1).

Every orbit from y >= 1 stays >= 1.  By strong induction it suffices that every orbit from a
start y >= 2 outside the target set drops below its start.  This descent is proved here for every
even y and, by uniform chains of at most 13 steps, for 109 of the 128 odd classes mod 256.
The remaining 19 odd classes are split into H1 to H4.
-/

namespace OMA.R_oeis_a000079_R1

open OMA.S_oeis_a000079

/-- Descent for the odd classes 27, 91, 155, 251 (mod 256). -/
def H1 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 256 = 27 ∨ y % 256 = 91 ∨ y % 256 = 155 ∨ y % 256 = 251) →
  ∃ k : ℕ, (hailstoneStep^[k]) y < y

/-- Descent for the odd classes 71, 103, 167, 231 (mod 256). -/
def H2 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 256 = 71 ∨ y % 256 = 103 ∨ y % 256 = 167 ∨ y % 256 = 231) →
  ∃ k : ℕ, (hailstoneStep^[k]) y < y

/-- Descent for the odd classes 47, 111, 207, 239 (mod 256). -/
def H3 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 256 = 47 ∨ y % 256 = 111 ∨ y % 256 = 207 ∨ y % 256 = 239) →
  ∃ k : ℕ, (hailstoneStep^[k]) y < y

/-- Descent for the odd classes 31, 63, 127, 159, 191, 223, 255 (mod 256). -/
def H4 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 256 = 31 ∨ y % 256 = 63 ∨ y % 256 = 127 ∨ y % 256 = 159 ∨ y % 256 = 191 ∨ y % 256 = 223 ∨ y % 256 = 255) →
  ∃ k : ℕ, (hailstoneStep^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) : hailstoneStep y = v := by
  unfold hailstoneStep
  split_ifs <;> omega

lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ hailstoneStep y := by
  unfold hailstoneStep
  split_ifs <;> omega

lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ (hailstoneStep^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_pos _ ih

lemma desc_even (y : ℕ) (h : y % 2 = 0) (hy : 2 ≤ y) : ∃ k : ℕ, (hailstoneStep^[k]) y < y :=
  ⟨1, by rw [show (hailstoneStep^[1]) y = hailstoneStep y from rfl, s_val y (y / 2) (by omega)]; omega⟩

lemma desc_1 (t : ℕ) (hy : 2 ≤ 256 * t + 1) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 1) < 256 * t + 1 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 1) (768 * t + 4) (by omega),
    s_val (768 * t + 4) (384 * t + 2) (by omega),
    s_val (384 * t + 2) (192 * t + 1) (by omega)]
  omega

lemma desc_3 (t : ℕ) (hy : 2 ≤ 256 * t + 3) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 3) < 256 * t + 3 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 3) (768 * t + 10) (by omega),
    s_val (768 * t + 10) (384 * t + 5) (by omega),
    s_val (384 * t + 5) (1152 * t + 16) (by omega),
    s_val (1152 * t + 16) (576 * t + 8) (by omega),
    s_val (576 * t + 8) (288 * t + 4) (by omega),
    s_val (288 * t + 4) (144 * t + 2) (by omega)]
  omega

lemma desc_5 (t : ℕ) (hy : 2 ≤ 256 * t + 5) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 5) < 256 * t + 5 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 5) (768 * t + 16) (by omega),
    s_val (768 * t + 16) (384 * t + 8) (by omega),
    s_val (384 * t + 8) (192 * t + 4) (by omega)]
  omega

lemma desc_7 (t : ℕ) (hy : 2 ≤ 256 * t + 7) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 7) < 256 * t + 7 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 7) (768 * t + 22) (by omega),
    s_val (768 * t + 22) (384 * t + 11) (by omega),
    s_val (384 * t + 11) (1152 * t + 34) (by omega),
    s_val (1152 * t + 34) (576 * t + 17) (by omega),
    s_val (576 * t + 17) (1728 * t + 52) (by omega),
    s_val (1728 * t + 52) (864 * t + 26) (by omega),
    s_val (864 * t + 26) (432 * t + 13) (by omega),
    s_val (432 * t + 13) (1296 * t + 40) (by omega),
    s_val (1296 * t + 40) (648 * t + 20) (by omega),
    s_val (648 * t + 20) (324 * t + 10) (by omega),
    s_val (324 * t + 10) (162 * t + 5) (by omega)]
  omega

lemma desc_9 (t : ℕ) (hy : 2 ≤ 256 * t + 9) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 9) < 256 * t + 9 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 9) (768 * t + 28) (by omega),
    s_val (768 * t + 28) (384 * t + 14) (by omega),
    s_val (384 * t + 14) (192 * t + 7) (by omega)]
  omega

lemma desc_11 (t : ℕ) (hy : 2 ≤ 256 * t + 11) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 11) < 256 * t + 11 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 11) (768 * t + 34) (by omega),
    s_val (768 * t + 34) (384 * t + 17) (by omega),
    s_val (384 * t + 17) (1152 * t + 52) (by omega),
    s_val (1152 * t + 52) (576 * t + 26) (by omega),
    s_val (576 * t + 26) (288 * t + 13) (by omega),
    s_val (288 * t + 13) (864 * t + 40) (by omega),
    s_val (864 * t + 40) (432 * t + 20) (by omega),
    s_val (432 * t + 20) (216 * t + 10) (by omega)]
  omega

lemma desc_13 (t : ℕ) (hy : 2 ≤ 256 * t + 13) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 13) < 256 * t + 13 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 13) (768 * t + 40) (by omega),
    s_val (768 * t + 40) (384 * t + 20) (by omega),
    s_val (384 * t + 20) (192 * t + 10) (by omega)]
  omega

lemma desc_15 (t : ℕ) (hy : 2 ≤ 256 * t + 15) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 15) < 256 * t + 15 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 15) (768 * t + 46) (by omega),
    s_val (768 * t + 46) (384 * t + 23) (by omega),
    s_val (384 * t + 23) (1152 * t + 70) (by omega),
    s_val (1152 * t + 70) (576 * t + 35) (by omega),
    s_val (576 * t + 35) (1728 * t + 106) (by omega),
    s_val (1728 * t + 106) (864 * t + 53) (by omega),
    s_val (864 * t + 53) (2592 * t + 160) (by omega),
    s_val (2592 * t + 160) (1296 * t + 80) (by omega),
    s_val (1296 * t + 80) (648 * t + 40) (by omega),
    s_val (648 * t + 40) (324 * t + 20) (by omega),
    s_val (324 * t + 20) (162 * t + 10) (by omega)]
  omega

lemma desc_17 (t : ℕ) (hy : 2 ≤ 256 * t + 17) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 17) < 256 * t + 17 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 17) (768 * t + 52) (by omega),
    s_val (768 * t + 52) (384 * t + 26) (by omega),
    s_val (384 * t + 26) (192 * t + 13) (by omega)]
  omega

lemma desc_19 (t : ℕ) (hy : 2 ≤ 256 * t + 19) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 19) < 256 * t + 19 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 19) (768 * t + 58) (by omega),
    s_val (768 * t + 58) (384 * t + 29) (by omega),
    s_val (384 * t + 29) (1152 * t + 88) (by omega),
    s_val (1152 * t + 88) (576 * t + 44) (by omega),
    s_val (576 * t + 44) (288 * t + 22) (by omega),
    s_val (288 * t + 22) (144 * t + 11) (by omega)]
  omega

lemma desc_21 (t : ℕ) (hy : 2 ≤ 256 * t + 21) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 21) < 256 * t + 21 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 21) (768 * t + 64) (by omega),
    s_val (768 * t + 64) (384 * t + 32) (by omega),
    s_val (384 * t + 32) (192 * t + 16) (by omega)]
  omega

lemma desc_23 (t : ℕ) (hy : 2 ≤ 256 * t + 23) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 23) < 256 * t + 23 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 23) (768 * t + 70) (by omega),
    s_val (768 * t + 70) (384 * t + 35) (by omega),
    s_val (384 * t + 35) (1152 * t + 106) (by omega),
    s_val (1152 * t + 106) (576 * t + 53) (by omega),
    s_val (576 * t + 53) (1728 * t + 160) (by omega),
    s_val (1728 * t + 160) (864 * t + 80) (by omega),
    s_val (864 * t + 80) (432 * t + 40) (by omega),
    s_val (432 * t + 40) (216 * t + 20) (by omega)]
  omega

lemma desc_25 (t : ℕ) (hy : 2 ≤ 256 * t + 25) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 25) < 256 * t + 25 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 25) (768 * t + 76) (by omega),
    s_val (768 * t + 76) (384 * t + 38) (by omega),
    s_val (384 * t + 38) (192 * t + 19) (by omega)]
  omega

lemma desc_29 (t : ℕ) (hy : 2 ≤ 256 * t + 29) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 29) < 256 * t + 29 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 29) (768 * t + 88) (by omega),
    s_val (768 * t + 88) (384 * t + 44) (by omega),
    s_val (384 * t + 44) (192 * t + 22) (by omega)]
  omega

lemma desc_33 (t : ℕ) (hy : 2 ≤ 256 * t + 33) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 33) < 256 * t + 33 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 33) (768 * t + 100) (by omega),
    s_val (768 * t + 100) (384 * t + 50) (by omega),
    s_val (384 * t + 50) (192 * t + 25) (by omega)]
  omega

lemma desc_35 (t : ℕ) (hy : 2 ≤ 256 * t + 35) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 35) < 256 * t + 35 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 35) (768 * t + 106) (by omega),
    s_val (768 * t + 106) (384 * t + 53) (by omega),
    s_val (384 * t + 53) (1152 * t + 160) (by omega),
    s_val (1152 * t + 160) (576 * t + 80) (by omega),
    s_val (576 * t + 80) (288 * t + 40) (by omega),
    s_val (288 * t + 40) (144 * t + 20) (by omega)]
  omega

lemma desc_37 (t : ℕ) (hy : 2 ≤ 256 * t + 37) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 37) < 256 * t + 37 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 37) (768 * t + 112) (by omega),
    s_val (768 * t + 112) (384 * t + 56) (by omega),
    s_val (384 * t + 56) (192 * t + 28) (by omega)]
  omega

lemma desc_39 (t : ℕ) (hy : 2 ≤ 256 * t + 39) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 39) < 256 * t + 39 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 39) (768 * t + 118) (by omega),
    s_val (768 * t + 118) (384 * t + 59) (by omega),
    s_val (384 * t + 59) (1152 * t + 178) (by omega),
    s_val (1152 * t + 178) (576 * t + 89) (by omega),
    s_val (576 * t + 89) (1728 * t + 268) (by omega),
    s_val (1728 * t + 268) (864 * t + 134) (by omega),
    s_val (864 * t + 134) (432 * t + 67) (by omega),
    s_val (432 * t + 67) (1296 * t + 202) (by omega),
    s_val (1296 * t + 202) (648 * t + 101) (by omega),
    s_val (648 * t + 101) (1944 * t + 304) (by omega),
    s_val (1944 * t + 304) (972 * t + 152) (by omega),
    s_val (972 * t + 152) (486 * t + 76) (by omega),
    s_val (486 * t + 76) (243 * t + 38) (by omega)]
  omega

lemma desc_41 (t : ℕ) (hy : 2 ≤ 256 * t + 41) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 41) < 256 * t + 41 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 41) (768 * t + 124) (by omega),
    s_val (768 * t + 124) (384 * t + 62) (by omega),
    s_val (384 * t + 62) (192 * t + 31) (by omega)]
  omega

lemma desc_43 (t : ℕ) (hy : 2 ≤ 256 * t + 43) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 43) < 256 * t + 43 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 43) (768 * t + 130) (by omega),
    s_val (768 * t + 130) (384 * t + 65) (by omega),
    s_val (384 * t + 65) (1152 * t + 196) (by omega),
    s_val (1152 * t + 196) (576 * t + 98) (by omega),
    s_val (576 * t + 98) (288 * t + 49) (by omega),
    s_val (288 * t + 49) (864 * t + 148) (by omega),
    s_val (864 * t + 148) (432 * t + 74) (by omega),
    s_val (432 * t + 74) (216 * t + 37) (by omega)]
  omega

lemma desc_45 (t : ℕ) (hy : 2 ≤ 256 * t + 45) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 45) < 256 * t + 45 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 45) (768 * t + 136) (by omega),
    s_val (768 * t + 136) (384 * t + 68) (by omega),
    s_val (384 * t + 68) (192 * t + 34) (by omega)]
  omega

lemma desc_49 (t : ℕ) (hy : 2 ≤ 256 * t + 49) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 49) < 256 * t + 49 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 49) (768 * t + 148) (by omega),
    s_val (768 * t + 148) (384 * t + 74) (by omega),
    s_val (384 * t + 74) (192 * t + 37) (by omega)]
  omega

lemma desc_51 (t : ℕ) (hy : 2 ≤ 256 * t + 51) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 51) < 256 * t + 51 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 51) (768 * t + 154) (by omega),
    s_val (768 * t + 154) (384 * t + 77) (by omega),
    s_val (384 * t + 77) (1152 * t + 232) (by omega),
    s_val (1152 * t + 232) (576 * t + 116) (by omega),
    s_val (576 * t + 116) (288 * t + 58) (by omega),
    s_val (288 * t + 58) (144 * t + 29) (by omega)]
  omega

lemma desc_53 (t : ℕ) (hy : 2 ≤ 256 * t + 53) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 53) < 256 * t + 53 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 53) (768 * t + 160) (by omega),
    s_val (768 * t + 160) (384 * t + 80) (by omega),
    s_val (384 * t + 80) (192 * t + 40) (by omega)]
  omega

lemma desc_55 (t : ℕ) (hy : 2 ≤ 256 * t + 55) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 55) < 256 * t + 55 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 55) (768 * t + 166) (by omega),
    s_val (768 * t + 166) (384 * t + 83) (by omega),
    s_val (384 * t + 83) (1152 * t + 250) (by omega),
    s_val (1152 * t + 250) (576 * t + 125) (by omega),
    s_val (576 * t + 125) (1728 * t + 376) (by omega),
    s_val (1728 * t + 376) (864 * t + 188) (by omega),
    s_val (864 * t + 188) (432 * t + 94) (by omega),
    s_val (432 * t + 94) (216 * t + 47) (by omega)]
  omega

lemma desc_57 (t : ℕ) (hy : 2 ≤ 256 * t + 57) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 57) < 256 * t + 57 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 57) (768 * t + 172) (by omega),
    s_val (768 * t + 172) (384 * t + 86) (by omega),
    s_val (384 * t + 86) (192 * t + 43) (by omega)]
  omega

lemma desc_59 (t : ℕ) (hy : 2 ≤ 256 * t + 59) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 59) < 256 * t + 59 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 59) (768 * t + 178) (by omega),
    s_val (768 * t + 178) (384 * t + 89) (by omega),
    s_val (384 * t + 89) (1152 * t + 268) (by omega),
    s_val (1152 * t + 268) (576 * t + 134) (by omega),
    s_val (576 * t + 134) (288 * t + 67) (by omega),
    s_val (288 * t + 67) (864 * t + 202) (by omega),
    s_val (864 * t + 202) (432 * t + 101) (by omega),
    s_val (432 * t + 101) (1296 * t + 304) (by omega),
    s_val (1296 * t + 304) (648 * t + 152) (by omega),
    s_val (648 * t + 152) (324 * t + 76) (by omega),
    s_val (324 * t + 76) (162 * t + 38) (by omega)]
  omega

lemma desc_61 (t : ℕ) (hy : 2 ≤ 256 * t + 61) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 61) < 256 * t + 61 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 61) (768 * t + 184) (by omega),
    s_val (768 * t + 184) (384 * t + 92) (by omega),
    s_val (384 * t + 92) (192 * t + 46) (by omega)]
  omega

lemma desc_65 (t : ℕ) (hy : 2 ≤ 256 * t + 65) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 65) < 256 * t + 65 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 65) (768 * t + 196) (by omega),
    s_val (768 * t + 196) (384 * t + 98) (by omega),
    s_val (384 * t + 98) (192 * t + 49) (by omega)]
  omega

lemma desc_67 (t : ℕ) (hy : 2 ≤ 256 * t + 67) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 67) < 256 * t + 67 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 67) (768 * t + 202) (by omega),
    s_val (768 * t + 202) (384 * t + 101) (by omega),
    s_val (384 * t + 101) (1152 * t + 304) (by omega),
    s_val (1152 * t + 304) (576 * t + 152) (by omega),
    s_val (576 * t + 152) (288 * t + 76) (by omega),
    s_val (288 * t + 76) (144 * t + 38) (by omega)]
  omega

lemma desc_69 (t : ℕ) (hy : 2 ≤ 256 * t + 69) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 69) < 256 * t + 69 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 69) (768 * t + 208) (by omega),
    s_val (768 * t + 208) (384 * t + 104) (by omega),
    s_val (384 * t + 104) (192 * t + 52) (by omega)]
  omega

lemma desc_73 (t : ℕ) (hy : 2 ≤ 256 * t + 73) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 73) < 256 * t + 73 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 73) (768 * t + 220) (by omega),
    s_val (768 * t + 220) (384 * t + 110) (by omega),
    s_val (384 * t + 110) (192 * t + 55) (by omega)]
  omega

lemma desc_75 (t : ℕ) (hy : 2 ≤ 256 * t + 75) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 75) < 256 * t + 75 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 75) (768 * t + 226) (by omega),
    s_val (768 * t + 226) (384 * t + 113) (by omega),
    s_val (384 * t + 113) (1152 * t + 340) (by omega),
    s_val (1152 * t + 340) (576 * t + 170) (by omega),
    s_val (576 * t + 170) (288 * t + 85) (by omega),
    s_val (288 * t + 85) (864 * t + 256) (by omega),
    s_val (864 * t + 256) (432 * t + 128) (by omega),
    s_val (432 * t + 128) (216 * t + 64) (by omega)]
  omega

lemma desc_77 (t : ℕ) (hy : 2 ≤ 256 * t + 77) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 77) < 256 * t + 77 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 77) (768 * t + 232) (by omega),
    s_val (768 * t + 232) (384 * t + 116) (by omega),
    s_val (384 * t + 116) (192 * t + 58) (by omega)]
  omega

lemma desc_79 (t : ℕ) (hy : 2 ≤ 256 * t + 79) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 79) < 256 * t + 79 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 79) (768 * t + 238) (by omega),
    s_val (768 * t + 238) (384 * t + 119) (by omega),
    s_val (384 * t + 119) (1152 * t + 358) (by omega),
    s_val (1152 * t + 358) (576 * t + 179) (by omega),
    s_val (576 * t + 179) (1728 * t + 538) (by omega),
    s_val (1728 * t + 538) (864 * t + 269) (by omega),
    s_val (864 * t + 269) (2592 * t + 808) (by omega),
    s_val (2592 * t + 808) (1296 * t + 404) (by omega),
    s_val (1296 * t + 404) (648 * t + 202) (by omega),
    s_val (648 * t + 202) (324 * t + 101) (by omega),
    s_val (324 * t + 101) (972 * t + 304) (by omega),
    s_val (972 * t + 304) (486 * t + 152) (by omega),
    s_val (486 * t + 152) (243 * t + 76) (by omega)]
  omega

lemma desc_81 (t : ℕ) (hy : 2 ≤ 256 * t + 81) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 81) < 256 * t + 81 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 81) (768 * t + 244) (by omega),
    s_val (768 * t + 244) (384 * t + 122) (by omega),
    s_val (384 * t + 122) (192 * t + 61) (by omega)]
  omega

lemma desc_83 (t : ℕ) (hy : 2 ≤ 256 * t + 83) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 83) < 256 * t + 83 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 83) (768 * t + 250) (by omega),
    s_val (768 * t + 250) (384 * t + 125) (by omega),
    s_val (384 * t + 125) (1152 * t + 376) (by omega),
    s_val (1152 * t + 376) (576 * t + 188) (by omega),
    s_val (576 * t + 188) (288 * t + 94) (by omega),
    s_val (288 * t + 94) (144 * t + 47) (by omega)]
  omega

lemma desc_85 (t : ℕ) (hy : 2 ≤ 256 * t + 85) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 85) < 256 * t + 85 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 85) (768 * t + 256) (by omega),
    s_val (768 * t + 256) (384 * t + 128) (by omega),
    s_val (384 * t + 128) (192 * t + 64) (by omega)]
  omega

lemma desc_87 (t : ℕ) (hy : 2 ≤ 256 * t + 87) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 87) < 256 * t + 87 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 87) (768 * t + 262) (by omega),
    s_val (768 * t + 262) (384 * t + 131) (by omega),
    s_val (384 * t + 131) (1152 * t + 394) (by omega),
    s_val (1152 * t + 394) (576 * t + 197) (by omega),
    s_val (576 * t + 197) (1728 * t + 592) (by omega),
    s_val (1728 * t + 592) (864 * t + 296) (by omega),
    s_val (864 * t + 296) (432 * t + 148) (by omega),
    s_val (432 * t + 148) (216 * t + 74) (by omega)]
  omega

lemma desc_89 (t : ℕ) (hy : 2 ≤ 256 * t + 89) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 89) < 256 * t + 89 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 89) (768 * t + 268) (by omega),
    s_val (768 * t + 268) (384 * t + 134) (by omega),
    s_val (384 * t + 134) (192 * t + 67) (by omega)]
  omega

lemma desc_93 (t : ℕ) (hy : 2 ≤ 256 * t + 93) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 93) < 256 * t + 93 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 93) (768 * t + 280) (by omega),
    s_val (768 * t + 280) (384 * t + 140) (by omega),
    s_val (384 * t + 140) (192 * t + 70) (by omega)]
  omega

lemma desc_95 (t : ℕ) (hy : 2 ≤ 256 * t + 95) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 95) < 256 * t + 95 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 95) (768 * t + 286) (by omega),
    s_val (768 * t + 286) (384 * t + 143) (by omega),
    s_val (384 * t + 143) (1152 * t + 430) (by omega),
    s_val (1152 * t + 430) (576 * t + 215) (by omega),
    s_val (576 * t + 215) (1728 * t + 646) (by omega),
    s_val (1728 * t + 646) (864 * t + 323) (by omega),
    s_val (864 * t + 323) (2592 * t + 970) (by omega),
    s_val (2592 * t + 970) (1296 * t + 485) (by omega),
    s_val (1296 * t + 485) (3888 * t + 1456) (by omega),
    s_val (3888 * t + 1456) (1944 * t + 728) (by omega),
    s_val (1944 * t + 728) (972 * t + 364) (by omega),
    s_val (972 * t + 364) (486 * t + 182) (by omega),
    s_val (486 * t + 182) (243 * t + 91) (by omega)]
  omega

lemma desc_97 (t : ℕ) (hy : 2 ≤ 256 * t + 97) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 97) < 256 * t + 97 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 97) (768 * t + 292) (by omega),
    s_val (768 * t + 292) (384 * t + 146) (by omega),
    s_val (384 * t + 146) (192 * t + 73) (by omega)]
  omega

lemma desc_99 (t : ℕ) (hy : 2 ≤ 256 * t + 99) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 99) < 256 * t + 99 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 99) (768 * t + 298) (by omega),
    s_val (768 * t + 298) (384 * t + 149) (by omega),
    s_val (384 * t + 149) (1152 * t + 448) (by omega),
    s_val (1152 * t + 448) (576 * t + 224) (by omega),
    s_val (576 * t + 224) (288 * t + 112) (by omega),
    s_val (288 * t + 112) (144 * t + 56) (by omega)]
  omega

lemma desc_101 (t : ℕ) (hy : 2 ≤ 256 * t + 101) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 101) < 256 * t + 101 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 101) (768 * t + 304) (by omega),
    s_val (768 * t + 304) (384 * t + 152) (by omega),
    s_val (384 * t + 152) (192 * t + 76) (by omega)]
  omega

lemma desc_105 (t : ℕ) (hy : 2 ≤ 256 * t + 105) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 105) < 256 * t + 105 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 105) (768 * t + 316) (by omega),
    s_val (768 * t + 316) (384 * t + 158) (by omega),
    s_val (384 * t + 158) (192 * t + 79) (by omega)]
  omega

lemma desc_107 (t : ℕ) (hy : 2 ≤ 256 * t + 107) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 107) < 256 * t + 107 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 107) (768 * t + 322) (by omega),
    s_val (768 * t + 322) (384 * t + 161) (by omega),
    s_val (384 * t + 161) (1152 * t + 484) (by omega),
    s_val (1152 * t + 484) (576 * t + 242) (by omega),
    s_val (576 * t + 242) (288 * t + 121) (by omega),
    s_val (288 * t + 121) (864 * t + 364) (by omega),
    s_val (864 * t + 364) (432 * t + 182) (by omega),
    s_val (432 * t + 182) (216 * t + 91) (by omega)]
  omega

lemma desc_109 (t : ℕ) (hy : 2 ≤ 256 * t + 109) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 109) < 256 * t + 109 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 109) (768 * t + 328) (by omega),
    s_val (768 * t + 328) (384 * t + 164) (by omega),
    s_val (384 * t + 164) (192 * t + 82) (by omega)]
  omega

lemma desc_113 (t : ℕ) (hy : 2 ≤ 256 * t + 113) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 113) < 256 * t + 113 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 113) (768 * t + 340) (by omega),
    s_val (768 * t + 340) (384 * t + 170) (by omega),
    s_val (384 * t + 170) (192 * t + 85) (by omega)]
  omega

lemma desc_115 (t : ℕ) (hy : 2 ≤ 256 * t + 115) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 115) < 256 * t + 115 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 115) (768 * t + 346) (by omega),
    s_val (768 * t + 346) (384 * t + 173) (by omega),
    s_val (384 * t + 173) (1152 * t + 520) (by omega),
    s_val (1152 * t + 520) (576 * t + 260) (by omega),
    s_val (576 * t + 260) (288 * t + 130) (by omega),
    s_val (288 * t + 130) (144 * t + 65) (by omega)]
  omega

lemma desc_117 (t : ℕ) (hy : 2 ≤ 256 * t + 117) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 117) < 256 * t + 117 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 117) (768 * t + 352) (by omega),
    s_val (768 * t + 352) (384 * t + 176) (by omega),
    s_val (384 * t + 176) (192 * t + 88) (by omega)]
  omega

lemma desc_119 (t : ℕ) (hy : 2 ≤ 256 * t + 119) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 119) < 256 * t + 119 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 119) (768 * t + 358) (by omega),
    s_val (768 * t + 358) (384 * t + 179) (by omega),
    s_val (384 * t + 179) (1152 * t + 538) (by omega),
    s_val (1152 * t + 538) (576 * t + 269) (by omega),
    s_val (576 * t + 269) (1728 * t + 808) (by omega),
    s_val (1728 * t + 808) (864 * t + 404) (by omega),
    s_val (864 * t + 404) (432 * t + 202) (by omega),
    s_val (432 * t + 202) (216 * t + 101) (by omega)]
  omega

lemma desc_121 (t : ℕ) (hy : 2 ≤ 256 * t + 121) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 121) < 256 * t + 121 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 121) (768 * t + 364) (by omega),
    s_val (768 * t + 364) (384 * t + 182) (by omega),
    s_val (384 * t + 182) (192 * t + 91) (by omega)]
  omega

lemma desc_123 (t : ℕ) (hy : 2 ≤ 256 * t + 123) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 123) < 256 * t + 123 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 123) (768 * t + 370) (by omega),
    s_val (768 * t + 370) (384 * t + 185) (by omega),
    s_val (384 * t + 185) (1152 * t + 556) (by omega),
    s_val (1152 * t + 556) (576 * t + 278) (by omega),
    s_val (576 * t + 278) (288 * t + 139) (by omega),
    s_val (288 * t + 139) (864 * t + 418) (by omega),
    s_val (864 * t + 418) (432 * t + 209) (by omega),
    s_val (432 * t + 209) (1296 * t + 628) (by omega),
    s_val (1296 * t + 628) (648 * t + 314) (by omega),
    s_val (648 * t + 314) (324 * t + 157) (by omega),
    s_val (324 * t + 157) (972 * t + 472) (by omega),
    s_val (972 * t + 472) (486 * t + 236) (by omega),
    s_val (486 * t + 236) (243 * t + 118) (by omega)]
  omega

lemma desc_125 (t : ℕ) (hy : 2 ≤ 256 * t + 125) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 125) < 256 * t + 125 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 125) (768 * t + 376) (by omega),
    s_val (768 * t + 376) (384 * t + 188) (by omega),
    s_val (384 * t + 188) (192 * t + 94) (by omega)]
  omega

lemma desc_129 (t : ℕ) (hy : 2 ≤ 256 * t + 129) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 129) < 256 * t + 129 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 129) (768 * t + 388) (by omega),
    s_val (768 * t + 388) (384 * t + 194) (by omega),
    s_val (384 * t + 194) (192 * t + 97) (by omega)]
  omega

lemma desc_131 (t : ℕ) (hy : 2 ≤ 256 * t + 131) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 131) < 256 * t + 131 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 131) (768 * t + 394) (by omega),
    s_val (768 * t + 394) (384 * t + 197) (by omega),
    s_val (384 * t + 197) (1152 * t + 592) (by omega),
    s_val (1152 * t + 592) (576 * t + 296) (by omega),
    s_val (576 * t + 296) (288 * t + 148) (by omega),
    s_val (288 * t + 148) (144 * t + 74) (by omega)]
  omega

lemma desc_133 (t : ℕ) (hy : 2 ≤ 256 * t + 133) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 133) < 256 * t + 133 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 133) (768 * t + 400) (by omega),
    s_val (768 * t + 400) (384 * t + 200) (by omega),
    s_val (384 * t + 200) (192 * t + 100) (by omega)]
  omega

lemma desc_135 (t : ℕ) (hy : 2 ≤ 256 * t + 135) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 135) < 256 * t + 135 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 135) (768 * t + 406) (by omega),
    s_val (768 * t + 406) (384 * t + 203) (by omega),
    s_val (384 * t + 203) (1152 * t + 610) (by omega),
    s_val (1152 * t + 610) (576 * t + 305) (by omega),
    s_val (576 * t + 305) (1728 * t + 916) (by omega),
    s_val (1728 * t + 916) (864 * t + 458) (by omega),
    s_val (864 * t + 458) (432 * t + 229) (by omega),
    s_val (432 * t + 229) (1296 * t + 688) (by omega),
    s_val (1296 * t + 688) (648 * t + 344) (by omega),
    s_val (648 * t + 344) (324 * t + 172) (by omega),
    s_val (324 * t + 172) (162 * t + 86) (by omega)]
  omega

lemma desc_137 (t : ℕ) (hy : 2 ≤ 256 * t + 137) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 137) < 256 * t + 137 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 137) (768 * t + 412) (by omega),
    s_val (768 * t + 412) (384 * t + 206) (by omega),
    s_val (384 * t + 206) (192 * t + 103) (by omega)]
  omega

lemma desc_139 (t : ℕ) (hy : 2 ≤ 256 * t + 139) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 139) < 256 * t + 139 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 139) (768 * t + 418) (by omega),
    s_val (768 * t + 418) (384 * t + 209) (by omega),
    s_val (384 * t + 209) (1152 * t + 628) (by omega),
    s_val (1152 * t + 628) (576 * t + 314) (by omega),
    s_val (576 * t + 314) (288 * t + 157) (by omega),
    s_val (288 * t + 157) (864 * t + 472) (by omega),
    s_val (864 * t + 472) (432 * t + 236) (by omega),
    s_val (432 * t + 236) (216 * t + 118) (by omega)]
  omega

lemma desc_141 (t : ℕ) (hy : 2 ≤ 256 * t + 141) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 141) < 256 * t + 141 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 141) (768 * t + 424) (by omega),
    s_val (768 * t + 424) (384 * t + 212) (by omega),
    s_val (384 * t + 212) (192 * t + 106) (by omega)]
  omega

lemma desc_143 (t : ℕ) (hy : 2 ≤ 256 * t + 143) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 143) < 256 * t + 143 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 143) (768 * t + 430) (by omega),
    s_val (768 * t + 430) (384 * t + 215) (by omega),
    s_val (384 * t + 215) (1152 * t + 646) (by omega),
    s_val (1152 * t + 646) (576 * t + 323) (by omega),
    s_val (576 * t + 323) (1728 * t + 970) (by omega),
    s_val (1728 * t + 970) (864 * t + 485) (by omega),
    s_val (864 * t + 485) (2592 * t + 1456) (by omega),
    s_val (2592 * t + 1456) (1296 * t + 728) (by omega),
    s_val (1296 * t + 728) (648 * t + 364) (by omega),
    s_val (648 * t + 364) (324 * t + 182) (by omega),
    s_val (324 * t + 182) (162 * t + 91) (by omega)]
  omega

lemma desc_145 (t : ℕ) (hy : 2 ≤ 256 * t + 145) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 145) < 256 * t + 145 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 145) (768 * t + 436) (by omega),
    s_val (768 * t + 436) (384 * t + 218) (by omega),
    s_val (384 * t + 218) (192 * t + 109) (by omega)]
  omega

lemma desc_147 (t : ℕ) (hy : 2 ≤ 256 * t + 147) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 147) < 256 * t + 147 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 147) (768 * t + 442) (by omega),
    s_val (768 * t + 442) (384 * t + 221) (by omega),
    s_val (384 * t + 221) (1152 * t + 664) (by omega),
    s_val (1152 * t + 664) (576 * t + 332) (by omega),
    s_val (576 * t + 332) (288 * t + 166) (by omega),
    s_val (288 * t + 166) (144 * t + 83) (by omega)]
  omega

lemma desc_149 (t : ℕ) (hy : 2 ≤ 256 * t + 149) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 149) < 256 * t + 149 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 149) (768 * t + 448) (by omega),
    s_val (768 * t + 448) (384 * t + 224) (by omega),
    s_val (384 * t + 224) (192 * t + 112) (by omega)]
  omega

lemma desc_151 (t : ℕ) (hy : 2 ≤ 256 * t + 151) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 151) < 256 * t + 151 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 151) (768 * t + 454) (by omega),
    s_val (768 * t + 454) (384 * t + 227) (by omega),
    s_val (384 * t + 227) (1152 * t + 682) (by omega),
    s_val (1152 * t + 682) (576 * t + 341) (by omega),
    s_val (576 * t + 341) (1728 * t + 1024) (by omega),
    s_val (1728 * t + 1024) (864 * t + 512) (by omega),
    s_val (864 * t + 512) (432 * t + 256) (by omega),
    s_val (432 * t + 256) (216 * t + 128) (by omega)]
  omega

lemma desc_153 (t : ℕ) (hy : 2 ≤ 256 * t + 153) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 153) < 256 * t + 153 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 153) (768 * t + 460) (by omega),
    s_val (768 * t + 460) (384 * t + 230) (by omega),
    s_val (384 * t + 230) (192 * t + 115) (by omega)]
  omega

lemma desc_157 (t : ℕ) (hy : 2 ≤ 256 * t + 157) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 157) < 256 * t + 157 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 157) (768 * t + 472) (by omega),
    s_val (768 * t + 472) (384 * t + 236) (by omega),
    s_val (384 * t + 236) (192 * t + 118) (by omega)]
  omega

lemma desc_161 (t : ℕ) (hy : 2 ≤ 256 * t + 161) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 161) < 256 * t + 161 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 161) (768 * t + 484) (by omega),
    s_val (768 * t + 484) (384 * t + 242) (by omega),
    s_val (384 * t + 242) (192 * t + 121) (by omega)]
  omega

lemma desc_163 (t : ℕ) (hy : 2 ≤ 256 * t + 163) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 163) < 256 * t + 163 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 163) (768 * t + 490) (by omega),
    s_val (768 * t + 490) (384 * t + 245) (by omega),
    s_val (384 * t + 245) (1152 * t + 736) (by omega),
    s_val (1152 * t + 736) (576 * t + 368) (by omega),
    s_val (576 * t + 368) (288 * t + 184) (by omega),
    s_val (288 * t + 184) (144 * t + 92) (by omega)]
  omega

lemma desc_165 (t : ℕ) (hy : 2 ≤ 256 * t + 165) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 165) < 256 * t + 165 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 165) (768 * t + 496) (by omega),
    s_val (768 * t + 496) (384 * t + 248) (by omega),
    s_val (384 * t + 248) (192 * t + 124) (by omega)]
  omega

lemma desc_169 (t : ℕ) (hy : 2 ≤ 256 * t + 169) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 169) < 256 * t + 169 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 169) (768 * t + 508) (by omega),
    s_val (768 * t + 508) (384 * t + 254) (by omega),
    s_val (384 * t + 254) (192 * t + 127) (by omega)]
  omega

lemma desc_171 (t : ℕ) (hy : 2 ≤ 256 * t + 171) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 171) < 256 * t + 171 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 171) (768 * t + 514) (by omega),
    s_val (768 * t + 514) (384 * t + 257) (by omega),
    s_val (384 * t + 257) (1152 * t + 772) (by omega),
    s_val (1152 * t + 772) (576 * t + 386) (by omega),
    s_val (576 * t + 386) (288 * t + 193) (by omega),
    s_val (288 * t + 193) (864 * t + 580) (by omega),
    s_val (864 * t + 580) (432 * t + 290) (by omega),
    s_val (432 * t + 290) (216 * t + 145) (by omega)]
  omega

lemma desc_173 (t : ℕ) (hy : 2 ≤ 256 * t + 173) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 173) < 256 * t + 173 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 173) (768 * t + 520) (by omega),
    s_val (768 * t + 520) (384 * t + 260) (by omega),
    s_val (384 * t + 260) (192 * t + 130) (by omega)]
  omega

lemma desc_175 (t : ℕ) (hy : 2 ≤ 256 * t + 175) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 175) < 256 * t + 175 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 175) (768 * t + 526) (by omega),
    s_val (768 * t + 526) (384 * t + 263) (by omega),
    s_val (384 * t + 263) (1152 * t + 790) (by omega),
    s_val (1152 * t + 790) (576 * t + 395) (by omega),
    s_val (576 * t + 395) (1728 * t + 1186) (by omega),
    s_val (1728 * t + 1186) (864 * t + 593) (by omega),
    s_val (864 * t + 593) (2592 * t + 1780) (by omega),
    s_val (2592 * t + 1780) (1296 * t + 890) (by omega),
    s_val (1296 * t + 890) (648 * t + 445) (by omega),
    s_val (648 * t + 445) (1944 * t + 1336) (by omega),
    s_val (1944 * t + 1336) (972 * t + 668) (by omega),
    s_val (972 * t + 668) (486 * t + 334) (by omega),
    s_val (486 * t + 334) (243 * t + 167) (by omega)]
  omega

lemma desc_177 (t : ℕ) (hy : 2 ≤ 256 * t + 177) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 177) < 256 * t + 177 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 177) (768 * t + 532) (by omega),
    s_val (768 * t + 532) (384 * t + 266) (by omega),
    s_val (384 * t + 266) (192 * t + 133) (by omega)]
  omega

lemma desc_179 (t : ℕ) (hy : 2 ≤ 256 * t + 179) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 179) < 256 * t + 179 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 179) (768 * t + 538) (by omega),
    s_val (768 * t + 538) (384 * t + 269) (by omega),
    s_val (384 * t + 269) (1152 * t + 808) (by omega),
    s_val (1152 * t + 808) (576 * t + 404) (by omega),
    s_val (576 * t + 404) (288 * t + 202) (by omega),
    s_val (288 * t + 202) (144 * t + 101) (by omega)]
  omega

lemma desc_181 (t : ℕ) (hy : 2 ≤ 256 * t + 181) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 181) < 256 * t + 181 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 181) (768 * t + 544) (by omega),
    s_val (768 * t + 544) (384 * t + 272) (by omega),
    s_val (384 * t + 272) (192 * t + 136) (by omega)]
  omega

lemma desc_183 (t : ℕ) (hy : 2 ≤ 256 * t + 183) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 183) < 256 * t + 183 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 183) (768 * t + 550) (by omega),
    s_val (768 * t + 550) (384 * t + 275) (by omega),
    s_val (384 * t + 275) (1152 * t + 826) (by omega),
    s_val (1152 * t + 826) (576 * t + 413) (by omega),
    s_val (576 * t + 413) (1728 * t + 1240) (by omega),
    s_val (1728 * t + 1240) (864 * t + 620) (by omega),
    s_val (864 * t + 620) (432 * t + 310) (by omega),
    s_val (432 * t + 310) (216 * t + 155) (by omega)]
  omega

lemma desc_185 (t : ℕ) (hy : 2 ≤ 256 * t + 185) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 185) < 256 * t + 185 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 185) (768 * t + 556) (by omega),
    s_val (768 * t + 556) (384 * t + 278) (by omega),
    s_val (384 * t + 278) (192 * t + 139) (by omega)]
  omega

lemma desc_187 (t : ℕ) (hy : 2 ≤ 256 * t + 187) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 187) < 256 * t + 187 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 187) (768 * t + 562) (by omega),
    s_val (768 * t + 562) (384 * t + 281) (by omega),
    s_val (384 * t + 281) (1152 * t + 844) (by omega),
    s_val (1152 * t + 844) (576 * t + 422) (by omega),
    s_val (576 * t + 422) (288 * t + 211) (by omega),
    s_val (288 * t + 211) (864 * t + 634) (by omega),
    s_val (864 * t + 634) (432 * t + 317) (by omega),
    s_val (432 * t + 317) (1296 * t + 952) (by omega),
    s_val (1296 * t + 952) (648 * t + 476) (by omega),
    s_val (648 * t + 476) (324 * t + 238) (by omega),
    s_val (324 * t + 238) (162 * t + 119) (by omega)]
  omega

lemma desc_189 (t : ℕ) (hy : 2 ≤ 256 * t + 189) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 189) < 256 * t + 189 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 189) (768 * t + 568) (by omega),
    s_val (768 * t + 568) (384 * t + 284) (by omega),
    s_val (384 * t + 284) (192 * t + 142) (by omega)]
  omega

lemma desc_193 (t : ℕ) (hy : 2 ≤ 256 * t + 193) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 193) < 256 * t + 193 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 193) (768 * t + 580) (by omega),
    s_val (768 * t + 580) (384 * t + 290) (by omega),
    s_val (384 * t + 290) (192 * t + 145) (by omega)]
  omega

lemma desc_195 (t : ℕ) (hy : 2 ≤ 256 * t + 195) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 195) < 256 * t + 195 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 195) (768 * t + 586) (by omega),
    s_val (768 * t + 586) (384 * t + 293) (by omega),
    s_val (384 * t + 293) (1152 * t + 880) (by omega),
    s_val (1152 * t + 880) (576 * t + 440) (by omega),
    s_val (576 * t + 440) (288 * t + 220) (by omega),
    s_val (288 * t + 220) (144 * t + 110) (by omega)]
  omega

lemma desc_197 (t : ℕ) (hy : 2 ≤ 256 * t + 197) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 197) < 256 * t + 197 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 197) (768 * t + 592) (by omega),
    s_val (768 * t + 592) (384 * t + 296) (by omega),
    s_val (384 * t + 296) (192 * t + 148) (by omega)]
  omega

lemma desc_199 (t : ℕ) (hy : 2 ≤ 256 * t + 199) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 199) < 256 * t + 199 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 199) (768 * t + 598) (by omega),
    s_val (768 * t + 598) (384 * t + 299) (by omega),
    s_val (384 * t + 299) (1152 * t + 898) (by omega),
    s_val (1152 * t + 898) (576 * t + 449) (by omega),
    s_val (576 * t + 449) (1728 * t + 1348) (by omega),
    s_val (1728 * t + 1348) (864 * t + 674) (by omega),
    s_val (864 * t + 674) (432 * t + 337) (by omega),
    s_val (432 * t + 337) (1296 * t + 1012) (by omega),
    s_val (1296 * t + 1012) (648 * t + 506) (by omega),
    s_val (648 * t + 506) (324 * t + 253) (by omega),
    s_val (324 * t + 253) (972 * t + 760) (by omega),
    s_val (972 * t + 760) (486 * t + 380) (by omega),
    s_val (486 * t + 380) (243 * t + 190) (by omega)]
  omega

lemma desc_201 (t : ℕ) (hy : 2 ≤ 256 * t + 201) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 201) < 256 * t + 201 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 201) (768 * t + 604) (by omega),
    s_val (768 * t + 604) (384 * t + 302) (by omega),
    s_val (384 * t + 302) (192 * t + 151) (by omega)]
  omega

lemma desc_203 (t : ℕ) (hy : 2 ≤ 256 * t + 203) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 203) < 256 * t + 203 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 203) (768 * t + 610) (by omega),
    s_val (768 * t + 610) (384 * t + 305) (by omega),
    s_val (384 * t + 305) (1152 * t + 916) (by omega),
    s_val (1152 * t + 916) (576 * t + 458) (by omega),
    s_val (576 * t + 458) (288 * t + 229) (by omega),
    s_val (288 * t + 229) (864 * t + 688) (by omega),
    s_val (864 * t + 688) (432 * t + 344) (by omega),
    s_val (432 * t + 344) (216 * t + 172) (by omega)]
  omega

lemma desc_205 (t : ℕ) (hy : 2 ≤ 256 * t + 205) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 205) < 256 * t + 205 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 205) (768 * t + 616) (by omega),
    s_val (768 * t + 616) (384 * t + 308) (by omega),
    s_val (384 * t + 308) (192 * t + 154) (by omega)]
  omega

lemma desc_209 (t : ℕ) (hy : 2 ≤ 256 * t + 209) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 209) < 256 * t + 209 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 209) (768 * t + 628) (by omega),
    s_val (768 * t + 628) (384 * t + 314) (by omega),
    s_val (384 * t + 314) (192 * t + 157) (by omega)]
  omega

lemma desc_211 (t : ℕ) (hy : 2 ≤ 256 * t + 211) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 211) < 256 * t + 211 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 211) (768 * t + 634) (by omega),
    s_val (768 * t + 634) (384 * t + 317) (by omega),
    s_val (384 * t + 317) (1152 * t + 952) (by omega),
    s_val (1152 * t + 952) (576 * t + 476) (by omega),
    s_val (576 * t + 476) (288 * t + 238) (by omega),
    s_val (288 * t + 238) (144 * t + 119) (by omega)]
  omega

lemma desc_213 (t : ℕ) (hy : 2 ≤ 256 * t + 213) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 213) < 256 * t + 213 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 213) (768 * t + 640) (by omega),
    s_val (768 * t + 640) (384 * t + 320) (by omega),
    s_val (384 * t + 320) (192 * t + 160) (by omega)]
  omega

lemma desc_215 (t : ℕ) (hy : 2 ≤ 256 * t + 215) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 215) < 256 * t + 215 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 215) (768 * t + 646) (by omega),
    s_val (768 * t + 646) (384 * t + 323) (by omega),
    s_val (384 * t + 323) (1152 * t + 970) (by omega),
    s_val (1152 * t + 970) (576 * t + 485) (by omega),
    s_val (576 * t + 485) (1728 * t + 1456) (by omega),
    s_val (1728 * t + 1456) (864 * t + 728) (by omega),
    s_val (864 * t + 728) (432 * t + 364) (by omega),
    s_val (432 * t + 364) (216 * t + 182) (by omega)]
  omega

lemma desc_217 (t : ℕ) (hy : 2 ≤ 256 * t + 217) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 217) < 256 * t + 217 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 217) (768 * t + 652) (by omega),
    s_val (768 * t + 652) (384 * t + 326) (by omega),
    s_val (384 * t + 326) (192 * t + 163) (by omega)]
  omega

lemma desc_219 (t : ℕ) (hy : 2 ≤ 256 * t + 219) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 219) < 256 * t + 219 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 219) (768 * t + 658) (by omega),
    s_val (768 * t + 658) (384 * t + 329) (by omega),
    s_val (384 * t + 329) (1152 * t + 988) (by omega),
    s_val (1152 * t + 988) (576 * t + 494) (by omega),
    s_val (576 * t + 494) (288 * t + 247) (by omega),
    s_val (288 * t + 247) (864 * t + 742) (by omega),
    s_val (864 * t + 742) (432 * t + 371) (by omega),
    s_val (432 * t + 371) (1296 * t + 1114) (by omega),
    s_val (1296 * t + 1114) (648 * t + 557) (by omega),
    s_val (648 * t + 557) (1944 * t + 1672) (by omega),
    s_val (1944 * t + 1672) (972 * t + 836) (by omega),
    s_val (972 * t + 836) (486 * t + 418) (by omega),
    s_val (486 * t + 418) (243 * t + 209) (by omega)]
  omega

lemma desc_221 (t : ℕ) (hy : 2 ≤ 256 * t + 221) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 221) < 256 * t + 221 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 221) (768 * t + 664) (by omega),
    s_val (768 * t + 664) (384 * t + 332) (by omega),
    s_val (384 * t + 332) (192 * t + 166) (by omega)]
  omega

lemma desc_225 (t : ℕ) (hy : 2 ≤ 256 * t + 225) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 225) < 256 * t + 225 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 225) (768 * t + 676) (by omega),
    s_val (768 * t + 676) (384 * t + 338) (by omega),
    s_val (384 * t + 338) (192 * t + 169) (by omega)]
  omega

lemma desc_227 (t : ℕ) (hy : 2 ≤ 256 * t + 227) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 227) < 256 * t + 227 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 227) (768 * t + 682) (by omega),
    s_val (768 * t + 682) (384 * t + 341) (by omega),
    s_val (384 * t + 341) (1152 * t + 1024) (by omega),
    s_val (1152 * t + 1024) (576 * t + 512) (by omega),
    s_val (576 * t + 512) (288 * t + 256) (by omega),
    s_val (288 * t + 256) (144 * t + 128) (by omega)]
  omega

lemma desc_229 (t : ℕ) (hy : 2 ≤ 256 * t + 229) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 229) < 256 * t + 229 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 229) (768 * t + 688) (by omega),
    s_val (768 * t + 688) (384 * t + 344) (by omega),
    s_val (384 * t + 344) (192 * t + 172) (by omega)]
  omega

lemma desc_233 (t : ℕ) (hy : 2 ≤ 256 * t + 233) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 233) < 256 * t + 233 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 233) (768 * t + 700) (by omega),
    s_val (768 * t + 700) (384 * t + 350) (by omega),
    s_val (384 * t + 350) (192 * t + 175) (by omega)]
  omega

lemma desc_235 (t : ℕ) (hy : 2 ≤ 256 * t + 235) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 235) < 256 * t + 235 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 235) (768 * t + 706) (by omega),
    s_val (768 * t + 706) (384 * t + 353) (by omega),
    s_val (384 * t + 353) (1152 * t + 1060) (by omega),
    s_val (1152 * t + 1060) (576 * t + 530) (by omega),
    s_val (576 * t + 530) (288 * t + 265) (by omega),
    s_val (288 * t + 265) (864 * t + 796) (by omega),
    s_val (864 * t + 796) (432 * t + 398) (by omega),
    s_val (432 * t + 398) (216 * t + 199) (by omega)]
  omega

lemma desc_237 (t : ℕ) (hy : 2 ≤ 256 * t + 237) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 237) < 256 * t + 237 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 237) (768 * t + 712) (by omega),
    s_val (768 * t + 712) (384 * t + 356) (by omega),
    s_val (384 * t + 356) (192 * t + 178) (by omega)]
  omega

lemma desc_241 (t : ℕ) (hy : 2 ≤ 256 * t + 241) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 241) < 256 * t + 241 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 241) (768 * t + 724) (by omega),
    s_val (768 * t + 724) (384 * t + 362) (by omega),
    s_val (384 * t + 362) (192 * t + 181) (by omega)]
  omega

lemma desc_243 (t : ℕ) (hy : 2 ≤ 256 * t + 243) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 243) < 256 * t + 243 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 243) (768 * t + 730) (by omega),
    s_val (768 * t + 730) (384 * t + 365) (by omega),
    s_val (384 * t + 365) (1152 * t + 1096) (by omega),
    s_val (1152 * t + 1096) (576 * t + 548) (by omega),
    s_val (576 * t + 548) (288 * t + 274) (by omega),
    s_val (288 * t + 274) (144 * t + 137) (by omega)]
  omega

lemma desc_245 (t : ℕ) (hy : 2 ≤ 256 * t + 245) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 245) < 256 * t + 245 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 245) (768 * t + 736) (by omega),
    s_val (768 * t + 736) (384 * t + 368) (by omega),
    s_val (384 * t + 368) (192 * t + 184) (by omega)]
  omega

lemma desc_247 (t : ℕ) (hy : 2 ≤ 256 * t + 247) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 247) < 256 * t + 247 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 247) (768 * t + 742) (by omega),
    s_val (768 * t + 742) (384 * t + 371) (by omega),
    s_val (384 * t + 371) (1152 * t + 1114) (by omega),
    s_val (1152 * t + 1114) (576 * t + 557) (by omega),
    s_val (576 * t + 557) (1728 * t + 1672) (by omega),
    s_val (1728 * t + 1672) (864 * t + 836) (by omega),
    s_val (864 * t + 836) (432 * t + 418) (by omega),
    s_val (432 * t + 418) (216 * t + 209) (by omega)]
  omega

lemma desc_249 (t : ℕ) (hy : 2 ≤ 256 * t + 249) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 249) < 256 * t + 249 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 249) (768 * t + 748) (by omega),
    s_val (768 * t + 748) (384 * t + 374) (by omega),
    s_val (384 * t + 374) (192 * t + 187) (by omega)]
  omega

lemma desc_253 (t : ℕ) (hy : 2 ≤ 256 * t + 253) :
    ∃ k : ℕ, (hailstoneStep^[k]) (256 * t + 253) < 256 * t + 253 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 253) (768 * t + 760) (by omega),
    s_val (768 * t + 760) (384 * t + 380) (by omega),
    s_val (384 * t + 380) (192 * t + 190) (by omega)]
  omega

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hy : 2 ≤ y) :
    ∃ k : ℕ, (hailstoneStep^[k]) y < y := by
  by_cases h0 : y % 2 = 0
  · exact desc_even y h0 hy
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 256 ∧ y = 256 * t + r :=
    ⟨y / 256, y % 256, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 256).symm⟩
  interval_cases r
  · omega
  · exact desc_1 t hy
  · omega
  · exact desc_3 t hy
  · omega
  · exact desc_5 t hy
  · omega
  · exact desc_7 t hy
  · omega
  · exact desc_9 t hy
  · omega
  · exact desc_11 t hy
  · omega
  · exact desc_13 t hy
  · omega
  · exact desc_15 t hy
  · omega
  · exact desc_17 t hy
  · omega
  · exact desc_19 t hy
  · omega
  · exact desc_21 t hy
  · omega
  · exact desc_23 t hy
  · omega
  · exact desc_25 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_29 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_33 t hy
  · omega
  · exact desc_35 t hy
  · omega
  · exact desc_37 t hy
  · omega
  · exact desc_39 t hy
  · omega
  · exact desc_41 t hy
  · omega
  · exact desc_43 t hy
  · omega
  · exact desc_45 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_49 t hy
  · omega
  · exact desc_51 t hy
  · omega
  · exact desc_53 t hy
  · omega
  · exact desc_55 t hy
  · omega
  · exact desc_57 t hy
  · omega
  · exact desc_59 t hy
  · omega
  · exact desc_61 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_65 t hy
  · omega
  · exact desc_67 t hy
  · omega
  · exact desc_69 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_73 t hy
  · omega
  · exact desc_75 t hy
  · omega
  · exact desc_77 t hy
  · omega
  · exact desc_79 t hy
  · omega
  · exact desc_81 t hy
  · omega
  · exact desc_83 t hy
  · omega
  · exact desc_85 t hy
  · omega
  · exact desc_87 t hy
  · omega
  · exact desc_89 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_93 t hy
  · omega
  · exact desc_95 t hy
  · omega
  · exact desc_97 t hy
  · omega
  · exact desc_99 t hy
  · omega
  · exact desc_101 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_105 t hy
  · omega
  · exact desc_107 t hy
  · omega
  · exact desc_109 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_113 t hy
  · omega
  · exact desc_115 t hy
  · omega
  · exact desc_117 t hy
  · omega
  · exact desc_119 t hy
  · omega
  · exact desc_121 t hy
  · omega
  · exact desc_123 t hy
  · omega
  · exact desc_125 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_129 t hy
  · omega
  · exact desc_131 t hy
  · omega
  · exact desc_133 t hy
  · omega
  · exact desc_135 t hy
  · omega
  · exact desc_137 t hy
  · omega
  · exact desc_139 t hy
  · omega
  · exact desc_141 t hy
  · omega
  · exact desc_143 t hy
  · omega
  · exact desc_145 t hy
  · omega
  · exact desc_147 t hy
  · omega
  · exact desc_149 t hy
  · omega
  · exact desc_151 t hy
  · omega
  · exact desc_153 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_157 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_161 t hy
  · omega
  · exact desc_163 t hy
  · omega
  · exact desc_165 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_169 t hy
  · omega
  · exact desc_171 t hy
  · omega
  · exact desc_173 t hy
  · omega
  · exact desc_175 t hy
  · omega
  · exact desc_177 t hy
  · omega
  · exact desc_179 t hy
  · omega
  · exact desc_181 t hy
  · omega
  · exact desc_183 t hy
  · omega
  · exact desc_185 t hy
  · omega
  · exact desc_187 t hy
  · omega
  · exact desc_189 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_193 t hy
  · omega
  · exact desc_195 t hy
  · omega
  · exact desc_197 t hy
  · omega
  · exact desc_199 t hy
  · omega
  · exact desc_201 t hy
  · omega
  · exact desc_203 t hy
  · omega
  · exact desc_205 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_209 t hy
  · omega
  · exact desc_211 t hy
  · omega
  · exact desc_213 t hy
  · omega
  · exact desc_215 t hy
  · omega
  · exact desc_217 t hy
  · omega
  · exact desc_219 t hy
  · omega
  · exact desc_221 t hy
  · omega
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_225 t hy
  · omega
  · exact desc_227 t hy
  · omega
  · exact desc_229 t hy
  · omega
  · exact h2 _ hy (by omega)
  · omega
  · exact desc_233 t hy
  · omega
  · exact desc_235 t hy
  · omega
  · exact desc_237 t hy
  · omega
  · exact h3 _ hy (by omega)
  · omega
  · exact desc_241 t hy
  · omega
  · exact desc_243 t hy
  · omega
  · exact desc_245 t hy
  · omega
  · exact desc_247 t hy
  · omega
  · exact desc_249 t hy
  · omega
  · exact h1 _ hy (by omega)
  · omega
  · exact desc_253 t hy
  · omega
  · exact h4 _ hy (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000079.main := by
  intro h1 h2 h3 h4
  have key : ∀ y : ℕ, 1 ≤ y → ∃ j, IsPowerOfTwo ((hailstoneStep^[j]) y) := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      rcases Nat.lt_or_ge y 2 with hl | hl
      · exact ⟨0, 0, by simp only [Function.iterate_zero, id]; omega⟩
      · obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
  intro n hn
  exact key n hn

end OMA.R_oeis_a000079_R1

