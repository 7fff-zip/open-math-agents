import OMAStatements.S_oeis_a081169

/-!
Reduction oeis-a081169.R1 (the map n -> n/2, 3n-1).

Every orbit from y >= 1 stays >= 1.  By strong induction it suffices that every orbit from a
start y >= 2 outside the target set drops below its start.  This descent is proved here for every
even y and, by uniform chains of at most 13 steps, for 109 of the 128 odd classes mod 256.
The remaining 19 odd classes are split into H1 to H4.
-/

namespace OMA.R_oeis_a081169_R1

open OMA.S_oeis_a081169

/-- Descent for the odd classes 1, 5, 17, 25, 33 (mod 256). -/
def H1 : Prop := ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y → (y % 256 = 1 ∨ y % 256 = 5 ∨ y % 256 = 17 ∨ y % 256 = 25 ∨ y % 256 = 33) →
  ∃ k : ℕ, (tmap^[k]) y < y

/-- Descent for the odd classes 49, 65, 89, 97, 101 (mod 256). -/
def H2 : Prop := ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y → (y % 256 = 49 ∨ y % 256 = 65 ∨ y % 256 = 89 ∨ y % 256 = 97 ∨ y % 256 = 101) →
  ∃ k : ℕ, (tmap^[k]) y < y

/-- Descent for the odd classes 129, 145, 153, 165, 185 (mod 256). -/
def H3 : Prop := ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y → (y % 256 = 129 ∨ y % 256 = 145 ∨ y % 256 = 153 ∨ y % 256 = 165 ∨ y % 256 = 185) →
  ∃ k : ℕ, (tmap^[k]) y < y

/-- Descent for the odd classes 193, 209, 225, 229 (mod 256). -/
def H4 : Prop := ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y → (y % 256 = 193 ∨ y % 256 = 209 ∨ y % 256 = 225 ∨ y % 256 = 229) →
  ∃ k : ℕ, (tmap^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y - 1)) : tmap y = v := by
  unfold tmap
  split_ifs <;> omega

lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ tmap y := by
  unfold tmap
  split_ifs <;> omega

lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ (tmap^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_pos _ ih

lemma desc_even (y : ℕ) (h : y % 2 = 0) (hy : 2 ≤ y) : ∃ k : ℕ, (tmap^[k]) y < y :=
  ⟨1, by rw [show (tmap^[1]) y = tmap y from rfl, s_val y (y / 2) (by omega)]; omega⟩

lemma desc_3 (t : ℕ) (hy : 2 ≤ 256 * t + 3) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 3) < 256 * t + 3 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 3) (768 * t + 8) (by omega),
    s_val (768 * t + 8) (384 * t + 4) (by omega),
    s_val (384 * t + 4) (192 * t + 2) (by omega)]
  omega

lemma desc_7 (t : ℕ) (hy : 2 ≤ 256 * t + 7) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 7) < 256 * t + 7 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 7) (768 * t + 20) (by omega),
    s_val (768 * t + 20) (384 * t + 10) (by omega),
    s_val (384 * t + 10) (192 * t + 5) (by omega)]
  omega

lemma desc_9 (t : ℕ) (hy : 2 ≤ 256 * t + 9) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 9) < 256 * t + 9 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 9) (768 * t + 26) (by omega),
    s_val (768 * t + 26) (384 * t + 13) (by omega),
    s_val (384 * t + 13) (1152 * t + 38) (by omega),
    s_val (1152 * t + 38) (576 * t + 19) (by omega),
    s_val (576 * t + 19) (1728 * t + 56) (by omega),
    s_val (1728 * t + 56) (864 * t + 28) (by omega),
    s_val (864 * t + 28) (432 * t + 14) (by omega),
    s_val (432 * t + 14) (216 * t + 7) (by omega)]
  omega

lemma desc_11 (t : ℕ) (hy : 2 ≤ 256 * t + 11) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 11) < 256 * t + 11 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 11) (768 * t + 32) (by omega),
    s_val (768 * t + 32) (384 * t + 16) (by omega),
    s_val (384 * t + 16) (192 * t + 8) (by omega)]
  omega

lemma desc_13 (t : ℕ) (hy : 2 ≤ 256 * t + 13) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 13) < 256 * t + 13 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 13) (768 * t + 38) (by omega),
    s_val (768 * t + 38) (384 * t + 19) (by omega),
    s_val (384 * t + 19) (1152 * t + 56) (by omega),
    s_val (1152 * t + 56) (576 * t + 28) (by omega),
    s_val (576 * t + 28) (288 * t + 14) (by omega),
    s_val (288 * t + 14) (144 * t + 7) (by omega)]
  omega

lemma desc_15 (t : ℕ) (hy : 2 ≤ 256 * t + 15) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 15) < 256 * t + 15 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 15) (768 * t + 44) (by omega),
    s_val (768 * t + 44) (384 * t + 22) (by omega),
    s_val (384 * t + 22) (192 * t + 11) (by omega)]
  omega

lemma desc_19 (t : ℕ) (hy : 2 ≤ 256 * t + 19) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 19) < 256 * t + 19 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 19) (768 * t + 56) (by omega),
    s_val (768 * t + 56) (384 * t + 28) (by omega),
    s_val (384 * t + 28) (192 * t + 14) (by omega)]
  omega

lemma desc_21 (t : ℕ) (hy : 2 ≤ 256 * t + 21) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 21) < 256 * t + 21 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 21) (768 * t + 62) (by omega),
    s_val (768 * t + 62) (384 * t + 31) (by omega),
    s_val (384 * t + 31) (1152 * t + 92) (by omega),
    s_val (1152 * t + 92) (576 * t + 46) (by omega),
    s_val (576 * t + 46) (288 * t + 23) (by omega),
    s_val (288 * t + 23) (864 * t + 68) (by omega),
    s_val (864 * t + 68) (432 * t + 34) (by omega),
    s_val (432 * t + 34) (216 * t + 17) (by omega)]
  omega

lemma desc_23 (t : ℕ) (hy : 2 ≤ 256 * t + 23) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 23) < 256 * t + 23 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 23) (768 * t + 68) (by omega),
    s_val (768 * t + 68) (384 * t + 34) (by omega),
    s_val (384 * t + 34) (192 * t + 17) (by omega)]
  omega

lemma desc_27 (t : ℕ) (hy : 2 ≤ 256 * t + 27) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 27) < 256 * t + 27 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 27) (768 * t + 80) (by omega),
    s_val (768 * t + 80) (384 * t + 40) (by omega),
    s_val (384 * t + 40) (192 * t + 20) (by omega)]
  omega

lemma desc_29 (t : ℕ) (hy : 2 ≤ 256 * t + 29) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 29) < 256 * t + 29 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 29) (768 * t + 86) (by omega),
    s_val (768 * t + 86) (384 * t + 43) (by omega),
    s_val (384 * t + 43) (1152 * t + 128) (by omega),
    s_val (1152 * t + 128) (576 * t + 64) (by omega),
    s_val (576 * t + 64) (288 * t + 32) (by omega),
    s_val (288 * t + 32) (144 * t + 16) (by omega)]
  omega

lemma desc_31 (t : ℕ) (hy : 2 ≤ 256 * t + 31) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 31) < 256 * t + 31 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 31) (768 * t + 92) (by omega),
    s_val (768 * t + 92) (384 * t + 46) (by omega),
    s_val (384 * t + 46) (192 * t + 23) (by omega)]
  omega

lemma desc_35 (t : ℕ) (hy : 2 ≤ 256 * t + 35) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 35) < 256 * t + 35 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 35) (768 * t + 104) (by omega),
    s_val (768 * t + 104) (384 * t + 52) (by omega),
    s_val (384 * t + 52) (192 * t + 26) (by omega)]
  omega

lemma desc_37 (t : ℕ) (hy : 2 ≤ 256 * t + 37) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 37) < 256 * t + 37 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 37) (768 * t + 110) (by omega),
    s_val (768 * t + 110) (384 * t + 55) (by omega),
    s_val (384 * t + 55) (1152 * t + 164) (by omega),
    s_val (1152 * t + 164) (576 * t + 82) (by omega),
    s_val (576 * t + 82) (288 * t + 41) (by omega),
    s_val (288 * t + 41) (864 * t + 122) (by omega),
    s_val (864 * t + 122) (432 * t + 61) (by omega),
    s_val (432 * t + 61) (1296 * t + 182) (by omega),
    s_val (1296 * t + 182) (648 * t + 91) (by omega),
    s_val (648 * t + 91) (1944 * t + 272) (by omega),
    s_val (1944 * t + 272) (972 * t + 136) (by omega),
    s_val (972 * t + 136) (486 * t + 68) (by omega),
    s_val (486 * t + 68) (243 * t + 34) (by omega)]
  omega

lemma desc_39 (t : ℕ) (hy : 2 ≤ 256 * t + 39) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 39) < 256 * t + 39 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 39) (768 * t + 116) (by omega),
    s_val (768 * t + 116) (384 * t + 58) (by omega),
    s_val (384 * t + 58) (192 * t + 29) (by omega)]
  omega

lemma desc_41 (t : ℕ) (hy : 2 ≤ 256 * t + 41) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 41) < 256 * t + 41 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 41) (768 * t + 122) (by omega),
    s_val (768 * t + 122) (384 * t + 61) (by omega),
    s_val (384 * t + 61) (1152 * t + 182) (by omega),
    s_val (1152 * t + 182) (576 * t + 91) (by omega),
    s_val (576 * t + 91) (1728 * t + 272) (by omega),
    s_val (1728 * t + 272) (864 * t + 136) (by omega),
    s_val (864 * t + 136) (432 * t + 68) (by omega),
    s_val (432 * t + 68) (216 * t + 34) (by omega)]
  omega

lemma desc_43 (t : ℕ) (hy : 2 ≤ 256 * t + 43) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 43) < 256 * t + 43 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 43) (768 * t + 128) (by omega),
    s_val (768 * t + 128) (384 * t + 64) (by omega),
    s_val (384 * t + 64) (192 * t + 32) (by omega)]
  omega

lemma desc_45 (t : ℕ) (hy : 2 ≤ 256 * t + 45) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 45) < 256 * t + 45 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 45) (768 * t + 134) (by omega),
    s_val (768 * t + 134) (384 * t + 67) (by omega),
    s_val (384 * t + 67) (1152 * t + 200) (by omega),
    s_val (1152 * t + 200) (576 * t + 100) (by omega),
    s_val (576 * t + 100) (288 * t + 50) (by omega),
    s_val (288 * t + 50) (144 * t + 25) (by omega)]
  omega

lemma desc_47 (t : ℕ) (hy : 2 ≤ 256 * t + 47) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 47) < 256 * t + 47 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 47) (768 * t + 140) (by omega),
    s_val (768 * t + 140) (384 * t + 70) (by omega),
    s_val (384 * t + 70) (192 * t + 35) (by omega)]
  omega

lemma desc_51 (t : ℕ) (hy : 2 ≤ 256 * t + 51) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 51) < 256 * t + 51 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 51) (768 * t + 152) (by omega),
    s_val (768 * t + 152) (384 * t + 76) (by omega),
    s_val (384 * t + 76) (192 * t + 38) (by omega)]
  omega

lemma desc_53 (t : ℕ) (hy : 2 ≤ 256 * t + 53) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 53) < 256 * t + 53 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 53) (768 * t + 158) (by omega),
    s_val (768 * t + 158) (384 * t + 79) (by omega),
    s_val (384 * t + 79) (1152 * t + 236) (by omega),
    s_val (1152 * t + 236) (576 * t + 118) (by omega),
    s_val (576 * t + 118) (288 * t + 59) (by omega),
    s_val (288 * t + 59) (864 * t + 176) (by omega),
    s_val (864 * t + 176) (432 * t + 88) (by omega),
    s_val (432 * t + 88) (216 * t + 44) (by omega)]
  omega

lemma desc_55 (t : ℕ) (hy : 2 ≤ 256 * t + 55) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 55) < 256 * t + 55 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 55) (768 * t + 164) (by omega),
    s_val (768 * t + 164) (384 * t + 82) (by omega),
    s_val (384 * t + 82) (192 * t + 41) (by omega)]
  omega

lemma desc_57 (t : ℕ) (hy : 2 ≤ 256 * t + 57) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 57) < 256 * t + 57 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 57) (768 * t + 170) (by omega),
    s_val (768 * t + 170) (384 * t + 85) (by omega),
    s_val (384 * t + 85) (1152 * t + 254) (by omega),
    s_val (1152 * t + 254) (576 * t + 127) (by omega),
    s_val (576 * t + 127) (1728 * t + 380) (by omega),
    s_val (1728 * t + 380) (864 * t + 190) (by omega),
    s_val (864 * t + 190) (432 * t + 95) (by omega),
    s_val (432 * t + 95) (1296 * t + 284) (by omega),
    s_val (1296 * t + 284) (648 * t + 142) (by omega),
    s_val (648 * t + 142) (324 * t + 71) (by omega),
    s_val (324 * t + 71) (972 * t + 212) (by omega),
    s_val (972 * t + 212) (486 * t + 106) (by omega),
    s_val (486 * t + 106) (243 * t + 53) (by omega)]
  omega

lemma desc_59 (t : ℕ) (hy : 2 ≤ 256 * t + 59) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 59) < 256 * t + 59 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 59) (768 * t + 176) (by omega),
    s_val (768 * t + 176) (384 * t + 88) (by omega),
    s_val (384 * t + 88) (192 * t + 44) (by omega)]
  omega

lemma desc_61 (t : ℕ) (hy : 2 ≤ 256 * t + 61) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 61) < 256 * t + 61 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 61) (768 * t + 182) (by omega),
    s_val (768 * t + 182) (384 * t + 91) (by omega),
    s_val (384 * t + 91) (1152 * t + 272) (by omega),
    s_val (1152 * t + 272) (576 * t + 136) (by omega),
    s_val (576 * t + 136) (288 * t + 68) (by omega),
    s_val (288 * t + 68) (144 * t + 34) (by omega)]
  omega

lemma desc_63 (t : ℕ) (hy : 2 ≤ 256 * t + 63) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 63) < 256 * t + 63 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 63) (768 * t + 188) (by omega),
    s_val (768 * t + 188) (384 * t + 94) (by omega),
    s_val (384 * t + 94) (192 * t + 47) (by omega)]
  omega

lemma desc_67 (t : ℕ) (hy : 2 ≤ 256 * t + 67) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 67) < 256 * t + 67 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 67) (768 * t + 200) (by omega),
    s_val (768 * t + 200) (384 * t + 100) (by omega),
    s_val (384 * t + 100) (192 * t + 50) (by omega)]
  omega

lemma desc_69 (t : ℕ) (hy : 2 ≤ 256 * t + 69) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 69) < 256 * t + 69 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 69) (768 * t + 206) (by omega),
    s_val (768 * t + 206) (384 * t + 103) (by omega),
    s_val (384 * t + 103) (1152 * t + 308) (by omega),
    s_val (1152 * t + 308) (576 * t + 154) (by omega),
    s_val (576 * t + 154) (288 * t + 77) (by omega),
    s_val (288 * t + 77) (864 * t + 230) (by omega),
    s_val (864 * t + 230) (432 * t + 115) (by omega),
    s_val (432 * t + 115) (1296 * t + 344) (by omega),
    s_val (1296 * t + 344) (648 * t + 172) (by omega),
    s_val (648 * t + 172) (324 * t + 86) (by omega),
    s_val (324 * t + 86) (162 * t + 43) (by omega)]
  omega

lemma desc_71 (t : ℕ) (hy : 2 ≤ 256 * t + 71) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 71) < 256 * t + 71 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 71) (768 * t + 212) (by omega),
    s_val (768 * t + 212) (384 * t + 106) (by omega),
    s_val (384 * t + 106) (192 * t + 53) (by omega)]
  omega

lemma desc_73 (t : ℕ) (hy : 2 ≤ 256 * t + 73) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 73) < 256 * t + 73 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 73) (768 * t + 218) (by omega),
    s_val (768 * t + 218) (384 * t + 109) (by omega),
    s_val (384 * t + 109) (1152 * t + 326) (by omega),
    s_val (1152 * t + 326) (576 * t + 163) (by omega),
    s_val (576 * t + 163) (1728 * t + 488) (by omega),
    s_val (1728 * t + 488) (864 * t + 244) (by omega),
    s_val (864 * t + 244) (432 * t + 122) (by omega),
    s_val (432 * t + 122) (216 * t + 61) (by omega)]
  omega

lemma desc_75 (t : ℕ) (hy : 2 ≤ 256 * t + 75) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 75) < 256 * t + 75 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 75) (768 * t + 224) (by omega),
    s_val (768 * t + 224) (384 * t + 112) (by omega),
    s_val (384 * t + 112) (192 * t + 56) (by omega)]
  omega

lemma desc_77 (t : ℕ) (hy : 2 ≤ 256 * t + 77) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 77) < 256 * t + 77 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 77) (768 * t + 230) (by omega),
    s_val (768 * t + 230) (384 * t + 115) (by omega),
    s_val (384 * t + 115) (1152 * t + 344) (by omega),
    s_val (1152 * t + 344) (576 * t + 172) (by omega),
    s_val (576 * t + 172) (288 * t + 86) (by omega),
    s_val (288 * t + 86) (144 * t + 43) (by omega)]
  omega

lemma desc_79 (t : ℕ) (hy : 2 ≤ 256 * t + 79) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 79) < 256 * t + 79 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 79) (768 * t + 236) (by omega),
    s_val (768 * t + 236) (384 * t + 118) (by omega),
    s_val (384 * t + 118) (192 * t + 59) (by omega)]
  omega

lemma desc_81 (t : ℕ) (hy : 2 ≤ 256 * t + 81) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 81) < 256 * t + 81 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 81) (768 * t + 242) (by omega),
    s_val (768 * t + 242) (384 * t + 121) (by omega),
    s_val (384 * t + 121) (1152 * t + 362) (by omega),
    s_val (1152 * t + 362) (576 * t + 181) (by omega),
    s_val (576 * t + 181) (1728 * t + 542) (by omega),
    s_val (1728 * t + 542) (864 * t + 271) (by omega),
    s_val (864 * t + 271) (2592 * t + 812) (by omega),
    s_val (2592 * t + 812) (1296 * t + 406) (by omega),
    s_val (1296 * t + 406) (648 * t + 203) (by omega),
    s_val (648 * t + 203) (1944 * t + 608) (by omega),
    s_val (1944 * t + 608) (972 * t + 304) (by omega),
    s_val (972 * t + 304) (486 * t + 152) (by omega),
    s_val (486 * t + 152) (243 * t + 76) (by omega)]
  omega

lemma desc_83 (t : ℕ) (hy : 2 ≤ 256 * t + 83) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 83) < 256 * t + 83 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 83) (768 * t + 248) (by omega),
    s_val (768 * t + 248) (384 * t + 124) (by omega),
    s_val (384 * t + 124) (192 * t + 62) (by omega)]
  omega

lemma desc_85 (t : ℕ) (hy : 2 ≤ 256 * t + 85) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 85) < 256 * t + 85 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 85) (768 * t + 254) (by omega),
    s_val (768 * t + 254) (384 * t + 127) (by omega),
    s_val (384 * t + 127) (1152 * t + 380) (by omega),
    s_val (1152 * t + 380) (576 * t + 190) (by omega),
    s_val (576 * t + 190) (288 * t + 95) (by omega),
    s_val (288 * t + 95) (864 * t + 284) (by omega),
    s_val (864 * t + 284) (432 * t + 142) (by omega),
    s_val (432 * t + 142) (216 * t + 71) (by omega)]
  omega

lemma desc_87 (t : ℕ) (hy : 2 ≤ 256 * t + 87) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 87) < 256 * t + 87 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 87) (768 * t + 260) (by omega),
    s_val (768 * t + 260) (384 * t + 130) (by omega),
    s_val (384 * t + 130) (192 * t + 65) (by omega)]
  omega

lemma desc_91 (t : ℕ) (hy : 2 ≤ 256 * t + 91) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 91) < 256 * t + 91 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 91) (768 * t + 272) (by omega),
    s_val (768 * t + 272) (384 * t + 136) (by omega),
    s_val (384 * t + 136) (192 * t + 68) (by omega)]
  omega

lemma desc_93 (t : ℕ) (hy : 2 ≤ 256 * t + 93) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 93) < 256 * t + 93 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 93) (768 * t + 278) (by omega),
    s_val (768 * t + 278) (384 * t + 139) (by omega),
    s_val (384 * t + 139) (1152 * t + 416) (by omega),
    s_val (1152 * t + 416) (576 * t + 208) (by omega),
    s_val (576 * t + 208) (288 * t + 104) (by omega),
    s_val (288 * t + 104) (144 * t + 52) (by omega)]
  omega

lemma desc_95 (t : ℕ) (hy : 2 ≤ 256 * t + 95) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 95) < 256 * t + 95 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 95) (768 * t + 284) (by omega),
    s_val (768 * t + 284) (384 * t + 142) (by omega),
    s_val (384 * t + 142) (192 * t + 71) (by omega)]
  omega

lemma desc_99 (t : ℕ) (hy : 2 ≤ 256 * t + 99) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 99) < 256 * t + 99 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 99) (768 * t + 296) (by omega),
    s_val (768 * t + 296) (384 * t + 148) (by omega),
    s_val (384 * t + 148) (192 * t + 74) (by omega)]
  omega

lemma desc_103 (t : ℕ) (hy : 2 ≤ 256 * t + 103) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 103) < 256 * t + 103 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 103) (768 * t + 308) (by omega),
    s_val (768 * t + 308) (384 * t + 154) (by omega),
    s_val (384 * t + 154) (192 * t + 77) (by omega)]
  omega

lemma desc_105 (t : ℕ) (hy : 2 ≤ 256 * t + 105) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 105) < 256 * t + 105 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 105) (768 * t + 314) (by omega),
    s_val (768 * t + 314) (384 * t + 157) (by omega),
    s_val (384 * t + 157) (1152 * t + 470) (by omega),
    s_val (1152 * t + 470) (576 * t + 235) (by omega),
    s_val (576 * t + 235) (1728 * t + 704) (by omega),
    s_val (1728 * t + 704) (864 * t + 352) (by omega),
    s_val (864 * t + 352) (432 * t + 176) (by omega),
    s_val (432 * t + 176) (216 * t + 88) (by omega)]
  omega

lemma desc_107 (t : ℕ) (hy : 2 ≤ 256 * t + 107) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 107) < 256 * t + 107 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 107) (768 * t + 320) (by omega),
    s_val (768 * t + 320) (384 * t + 160) (by omega),
    s_val (384 * t + 160) (192 * t + 80) (by omega)]
  omega

lemma desc_109 (t : ℕ) (hy : 2 ≤ 256 * t + 109) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 109) < 256 * t + 109 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 109) (768 * t + 326) (by omega),
    s_val (768 * t + 326) (384 * t + 163) (by omega),
    s_val (384 * t + 163) (1152 * t + 488) (by omega),
    s_val (1152 * t + 488) (576 * t + 244) (by omega),
    s_val (576 * t + 244) (288 * t + 122) (by omega),
    s_val (288 * t + 122) (144 * t + 61) (by omega)]
  omega

lemma desc_111 (t : ℕ) (hy : 2 ≤ 256 * t + 111) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 111) < 256 * t + 111 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 111) (768 * t + 332) (by omega),
    s_val (768 * t + 332) (384 * t + 166) (by omega),
    s_val (384 * t + 166) (192 * t + 83) (by omega)]
  omega

lemma desc_113 (t : ℕ) (hy : 2 ≤ 256 * t + 113) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 113) < 256 * t + 113 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 113) (768 * t + 338) (by omega),
    s_val (768 * t + 338) (384 * t + 169) (by omega),
    s_val (384 * t + 169) (1152 * t + 506) (by omega),
    s_val (1152 * t + 506) (576 * t + 253) (by omega),
    s_val (576 * t + 253) (1728 * t + 758) (by omega),
    s_val (1728 * t + 758) (864 * t + 379) (by omega),
    s_val (864 * t + 379) (2592 * t + 1136) (by omega),
    s_val (2592 * t + 1136) (1296 * t + 568) (by omega),
    s_val (1296 * t + 568) (648 * t + 284) (by omega),
    s_val (648 * t + 284) (324 * t + 142) (by omega),
    s_val (324 * t + 142) (162 * t + 71) (by omega)]
  omega

lemma desc_115 (t : ℕ) (hy : 2 ≤ 256 * t + 115) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 115) < 256 * t + 115 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 115) (768 * t + 344) (by omega),
    s_val (768 * t + 344) (384 * t + 172) (by omega),
    s_val (384 * t + 172) (192 * t + 86) (by omega)]
  omega

lemma desc_117 (t : ℕ) (hy : 2 ≤ 256 * t + 117) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 117) < 256 * t + 117 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 117) (768 * t + 350) (by omega),
    s_val (768 * t + 350) (384 * t + 175) (by omega),
    s_val (384 * t + 175) (1152 * t + 524) (by omega),
    s_val (1152 * t + 524) (576 * t + 262) (by omega),
    s_val (576 * t + 262) (288 * t + 131) (by omega),
    s_val (288 * t + 131) (864 * t + 392) (by omega),
    s_val (864 * t + 392) (432 * t + 196) (by omega),
    s_val (432 * t + 196) (216 * t + 98) (by omega)]
  omega

lemma desc_119 (t : ℕ) (hy : 2 ≤ 256 * t + 119) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 119) < 256 * t + 119 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 119) (768 * t + 356) (by omega),
    s_val (768 * t + 356) (384 * t + 178) (by omega),
    s_val (384 * t + 178) (192 * t + 89) (by omega)]
  omega

lemma desc_121 (t : ℕ) (hy : 2 ≤ 256 * t + 121) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 121) < 256 * t + 121 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 121) (768 * t + 362) (by omega),
    s_val (768 * t + 362) (384 * t + 181) (by omega),
    s_val (384 * t + 181) (1152 * t + 542) (by omega),
    s_val (1152 * t + 542) (576 * t + 271) (by omega),
    s_val (576 * t + 271) (1728 * t + 812) (by omega),
    s_val (1728 * t + 812) (864 * t + 406) (by omega),
    s_val (864 * t + 406) (432 * t + 203) (by omega),
    s_val (432 * t + 203) (1296 * t + 608) (by omega),
    s_val (1296 * t + 608) (648 * t + 304) (by omega),
    s_val (648 * t + 304) (324 * t + 152) (by omega),
    s_val (324 * t + 152) (162 * t + 76) (by omega)]
  omega

lemma desc_123 (t : ℕ) (hy : 2 ≤ 256 * t + 123) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 123) < 256 * t + 123 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 123) (768 * t + 368) (by omega),
    s_val (768 * t + 368) (384 * t + 184) (by omega),
    s_val (384 * t + 184) (192 * t + 92) (by omega)]
  omega

lemma desc_125 (t : ℕ) (hy : 2 ≤ 256 * t + 125) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 125) < 256 * t + 125 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 125) (768 * t + 374) (by omega),
    s_val (768 * t + 374) (384 * t + 187) (by omega),
    s_val (384 * t + 187) (1152 * t + 560) (by omega),
    s_val (1152 * t + 560) (576 * t + 280) (by omega),
    s_val (576 * t + 280) (288 * t + 140) (by omega),
    s_val (288 * t + 140) (144 * t + 70) (by omega)]
  omega

lemma desc_127 (t : ℕ) (hy : 2 ≤ 256 * t + 127) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 127) < 256 * t + 127 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 127) (768 * t + 380) (by omega),
    s_val (768 * t + 380) (384 * t + 190) (by omega),
    s_val (384 * t + 190) (192 * t + 95) (by omega)]
  omega

lemma desc_131 (t : ℕ) (hy : 2 ≤ 256 * t + 131) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 131) < 256 * t + 131 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 131) (768 * t + 392) (by omega),
    s_val (768 * t + 392) (384 * t + 196) (by omega),
    s_val (384 * t + 196) (192 * t + 98) (by omega)]
  omega

lemma desc_133 (t : ℕ) (hy : 2 ≤ 256 * t + 133) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 133) < 256 * t + 133 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 133) (768 * t + 398) (by omega),
    s_val (768 * t + 398) (384 * t + 199) (by omega),
    s_val (384 * t + 199) (1152 * t + 596) (by omega),
    s_val (1152 * t + 596) (576 * t + 298) (by omega),
    s_val (576 * t + 298) (288 * t + 149) (by omega),
    s_val (288 * t + 149) (864 * t + 446) (by omega),
    s_val (864 * t + 446) (432 * t + 223) (by omega),
    s_val (432 * t + 223) (1296 * t + 668) (by omega),
    s_val (1296 * t + 668) (648 * t + 334) (by omega),
    s_val (648 * t + 334) (324 * t + 167) (by omega),
    s_val (324 * t + 167) (972 * t + 500) (by omega),
    s_val (972 * t + 500) (486 * t + 250) (by omega),
    s_val (486 * t + 250) (243 * t + 125) (by omega)]
  omega

lemma desc_135 (t : ℕ) (hy : 2 ≤ 256 * t + 135) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 135) < 256 * t + 135 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 135) (768 * t + 404) (by omega),
    s_val (768 * t + 404) (384 * t + 202) (by omega),
    s_val (384 * t + 202) (192 * t + 101) (by omega)]
  omega

lemma desc_137 (t : ℕ) (hy : 2 ≤ 256 * t + 137) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 137) < 256 * t + 137 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 137) (768 * t + 410) (by omega),
    s_val (768 * t + 410) (384 * t + 205) (by omega),
    s_val (384 * t + 205) (1152 * t + 614) (by omega),
    s_val (1152 * t + 614) (576 * t + 307) (by omega),
    s_val (576 * t + 307) (1728 * t + 920) (by omega),
    s_val (1728 * t + 920) (864 * t + 460) (by omega),
    s_val (864 * t + 460) (432 * t + 230) (by omega),
    s_val (432 * t + 230) (216 * t + 115) (by omega)]
  omega

lemma desc_139 (t : ℕ) (hy : 2 ≤ 256 * t + 139) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 139) < 256 * t + 139 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 139) (768 * t + 416) (by omega),
    s_val (768 * t + 416) (384 * t + 208) (by omega),
    s_val (384 * t + 208) (192 * t + 104) (by omega)]
  omega

lemma desc_141 (t : ℕ) (hy : 2 ≤ 256 * t + 141) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 141) < 256 * t + 141 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 141) (768 * t + 422) (by omega),
    s_val (768 * t + 422) (384 * t + 211) (by omega),
    s_val (384 * t + 211) (1152 * t + 632) (by omega),
    s_val (1152 * t + 632) (576 * t + 316) (by omega),
    s_val (576 * t + 316) (288 * t + 158) (by omega),
    s_val (288 * t + 158) (144 * t + 79) (by omega)]
  omega

lemma desc_143 (t : ℕ) (hy : 2 ≤ 256 * t + 143) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 143) < 256 * t + 143 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 143) (768 * t + 428) (by omega),
    s_val (768 * t + 428) (384 * t + 214) (by omega),
    s_val (384 * t + 214) (192 * t + 107) (by omega)]
  omega

lemma desc_147 (t : ℕ) (hy : 2 ≤ 256 * t + 147) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 147) < 256 * t + 147 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 147) (768 * t + 440) (by omega),
    s_val (768 * t + 440) (384 * t + 220) (by omega),
    s_val (384 * t + 220) (192 * t + 110) (by omega)]
  omega

lemma desc_149 (t : ℕ) (hy : 2 ≤ 256 * t + 149) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 149) < 256 * t + 149 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 149) (768 * t + 446) (by omega),
    s_val (768 * t + 446) (384 * t + 223) (by omega),
    s_val (384 * t + 223) (1152 * t + 668) (by omega),
    s_val (1152 * t + 668) (576 * t + 334) (by omega),
    s_val (576 * t + 334) (288 * t + 167) (by omega),
    s_val (288 * t + 167) (864 * t + 500) (by omega),
    s_val (864 * t + 500) (432 * t + 250) (by omega),
    s_val (432 * t + 250) (216 * t + 125) (by omega)]
  omega

lemma desc_151 (t : ℕ) (hy : 2 ≤ 256 * t + 151) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 151) < 256 * t + 151 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 151) (768 * t + 452) (by omega),
    s_val (768 * t + 452) (384 * t + 226) (by omega),
    s_val (384 * t + 226) (192 * t + 113) (by omega)]
  omega

lemma desc_155 (t : ℕ) (hy : 2 ≤ 256 * t + 155) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 155) < 256 * t + 155 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 155) (768 * t + 464) (by omega),
    s_val (768 * t + 464) (384 * t + 232) (by omega),
    s_val (384 * t + 232) (192 * t + 116) (by omega)]
  omega

lemma desc_157 (t : ℕ) (hy : 2 ≤ 256 * t + 157) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 157) < 256 * t + 157 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 157) (768 * t + 470) (by omega),
    s_val (768 * t + 470) (384 * t + 235) (by omega),
    s_val (384 * t + 235) (1152 * t + 704) (by omega),
    s_val (1152 * t + 704) (576 * t + 352) (by omega),
    s_val (576 * t + 352) (288 * t + 176) (by omega),
    s_val (288 * t + 176) (144 * t + 88) (by omega)]
  omega

lemma desc_159 (t : ℕ) (hy : 2 ≤ 256 * t + 159) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 159) < 256 * t + 159 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 159) (768 * t + 476) (by omega),
    s_val (768 * t + 476) (384 * t + 238) (by omega),
    s_val (384 * t + 238) (192 * t + 119) (by omega)]
  omega

lemma desc_161 (t : ℕ) (hy : 2 ≤ 256 * t + 161) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 161) < 256 * t + 161 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 161) (768 * t + 482) (by omega),
    s_val (768 * t + 482) (384 * t + 241) (by omega),
    s_val (384 * t + 241) (1152 * t + 722) (by omega),
    s_val (1152 * t + 722) (576 * t + 361) (by omega),
    s_val (576 * t + 361) (1728 * t + 1082) (by omega),
    s_val (1728 * t + 1082) (864 * t + 541) (by omega),
    s_val (864 * t + 541) (2592 * t + 1622) (by omega),
    s_val (2592 * t + 1622) (1296 * t + 811) (by omega),
    s_val (1296 * t + 811) (3888 * t + 2432) (by omega),
    s_val (3888 * t + 2432) (1944 * t + 1216) (by omega),
    s_val (1944 * t + 1216) (972 * t + 608) (by omega),
    s_val (972 * t + 608) (486 * t + 304) (by omega),
    s_val (486 * t + 304) (243 * t + 152) (by omega)]
  omega

lemma desc_163 (t : ℕ) (hy : 2 ≤ 256 * t + 163) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 163) < 256 * t + 163 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 163) (768 * t + 488) (by omega),
    s_val (768 * t + 488) (384 * t + 244) (by omega),
    s_val (384 * t + 244) (192 * t + 122) (by omega)]
  omega

lemma desc_167 (t : ℕ) (hy : 2 ≤ 256 * t + 167) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 167) < 256 * t + 167 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 167) (768 * t + 500) (by omega),
    s_val (768 * t + 500) (384 * t + 250) (by omega),
    s_val (384 * t + 250) (192 * t + 125) (by omega)]
  omega

lemma desc_169 (t : ℕ) (hy : 2 ≤ 256 * t + 169) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 169) < 256 * t + 169 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 169) (768 * t + 506) (by omega),
    s_val (768 * t + 506) (384 * t + 253) (by omega),
    s_val (384 * t + 253) (1152 * t + 758) (by omega),
    s_val (1152 * t + 758) (576 * t + 379) (by omega),
    s_val (576 * t + 379) (1728 * t + 1136) (by omega),
    s_val (1728 * t + 1136) (864 * t + 568) (by omega),
    s_val (864 * t + 568) (432 * t + 284) (by omega),
    s_val (432 * t + 284) (216 * t + 142) (by omega)]
  omega

lemma desc_171 (t : ℕ) (hy : 2 ≤ 256 * t + 171) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 171) < 256 * t + 171 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 171) (768 * t + 512) (by omega),
    s_val (768 * t + 512) (384 * t + 256) (by omega),
    s_val (384 * t + 256) (192 * t + 128) (by omega)]
  omega

lemma desc_173 (t : ℕ) (hy : 2 ≤ 256 * t + 173) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 173) < 256 * t + 173 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 173) (768 * t + 518) (by omega),
    s_val (768 * t + 518) (384 * t + 259) (by omega),
    s_val (384 * t + 259) (1152 * t + 776) (by omega),
    s_val (1152 * t + 776) (576 * t + 388) (by omega),
    s_val (576 * t + 388) (288 * t + 194) (by omega),
    s_val (288 * t + 194) (144 * t + 97) (by omega)]
  omega

lemma desc_175 (t : ℕ) (hy : 2 ≤ 256 * t + 175) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 175) < 256 * t + 175 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 175) (768 * t + 524) (by omega),
    s_val (768 * t + 524) (384 * t + 262) (by omega),
    s_val (384 * t + 262) (192 * t + 131) (by omega)]
  omega

lemma desc_177 (t : ℕ) (hy : 2 ≤ 256 * t + 177) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 177) < 256 * t + 177 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 177) (768 * t + 530) (by omega),
    s_val (768 * t + 530) (384 * t + 265) (by omega),
    s_val (384 * t + 265) (1152 * t + 794) (by omega),
    s_val (1152 * t + 794) (576 * t + 397) (by omega),
    s_val (576 * t + 397) (1728 * t + 1190) (by omega),
    s_val (1728 * t + 1190) (864 * t + 595) (by omega),
    s_val (864 * t + 595) (2592 * t + 1784) (by omega),
    s_val (2592 * t + 1784) (1296 * t + 892) (by omega),
    s_val (1296 * t + 892) (648 * t + 446) (by omega),
    s_val (648 * t + 446) (324 * t + 223) (by omega),
    s_val (324 * t + 223) (972 * t + 668) (by omega),
    s_val (972 * t + 668) (486 * t + 334) (by omega),
    s_val (486 * t + 334) (243 * t + 167) (by omega)]
  omega

lemma desc_179 (t : ℕ) (hy : 2 ≤ 256 * t + 179) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 179) < 256 * t + 179 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 179) (768 * t + 536) (by omega),
    s_val (768 * t + 536) (384 * t + 268) (by omega),
    s_val (384 * t + 268) (192 * t + 134) (by omega)]
  omega

lemma desc_181 (t : ℕ) (hy : 2 ≤ 256 * t + 181) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 181) < 256 * t + 181 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 181) (768 * t + 542) (by omega),
    s_val (768 * t + 542) (384 * t + 271) (by omega),
    s_val (384 * t + 271) (1152 * t + 812) (by omega),
    s_val (1152 * t + 812) (576 * t + 406) (by omega),
    s_val (576 * t + 406) (288 * t + 203) (by omega),
    s_val (288 * t + 203) (864 * t + 608) (by omega),
    s_val (864 * t + 608) (432 * t + 304) (by omega),
    s_val (432 * t + 304) (216 * t + 152) (by omega)]
  omega

lemma desc_183 (t : ℕ) (hy : 2 ≤ 256 * t + 183) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 183) < 256 * t + 183 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 183) (768 * t + 548) (by omega),
    s_val (768 * t + 548) (384 * t + 274) (by omega),
    s_val (384 * t + 274) (192 * t + 137) (by omega)]
  omega

lemma desc_187 (t : ℕ) (hy : 2 ≤ 256 * t + 187) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 187) < 256 * t + 187 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 187) (768 * t + 560) (by omega),
    s_val (768 * t + 560) (384 * t + 280) (by omega),
    s_val (384 * t + 280) (192 * t + 140) (by omega)]
  omega

lemma desc_189 (t : ℕ) (hy : 2 ≤ 256 * t + 189) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 189) < 256 * t + 189 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 189) (768 * t + 566) (by omega),
    s_val (768 * t + 566) (384 * t + 283) (by omega),
    s_val (384 * t + 283) (1152 * t + 848) (by omega),
    s_val (1152 * t + 848) (576 * t + 424) (by omega),
    s_val (576 * t + 424) (288 * t + 212) (by omega),
    s_val (288 * t + 212) (144 * t + 106) (by omega)]
  omega

lemma desc_191 (t : ℕ) (hy : 2 ≤ 256 * t + 191) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 191) < 256 * t + 191 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 191) (768 * t + 572) (by omega),
    s_val (768 * t + 572) (384 * t + 286) (by omega),
    s_val (384 * t + 286) (192 * t + 143) (by omega)]
  omega

lemma desc_195 (t : ℕ) (hy : 2 ≤ 256 * t + 195) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 195) < 256 * t + 195 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 195) (768 * t + 584) (by omega),
    s_val (768 * t + 584) (384 * t + 292) (by omega),
    s_val (384 * t + 292) (192 * t + 146) (by omega)]
  omega

lemma desc_197 (t : ℕ) (hy : 2 ≤ 256 * t + 197) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 197) < 256 * t + 197 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 197) (768 * t + 590) (by omega),
    s_val (768 * t + 590) (384 * t + 295) (by omega),
    s_val (384 * t + 295) (1152 * t + 884) (by omega),
    s_val (1152 * t + 884) (576 * t + 442) (by omega),
    s_val (576 * t + 442) (288 * t + 221) (by omega),
    s_val (288 * t + 221) (864 * t + 662) (by omega),
    s_val (864 * t + 662) (432 * t + 331) (by omega),
    s_val (432 * t + 331) (1296 * t + 992) (by omega),
    s_val (1296 * t + 992) (648 * t + 496) (by omega),
    s_val (648 * t + 496) (324 * t + 248) (by omega),
    s_val (324 * t + 248) (162 * t + 124) (by omega)]
  omega

lemma desc_199 (t : ℕ) (hy : 2 ≤ 256 * t + 199) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 199) < 256 * t + 199 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 199) (768 * t + 596) (by omega),
    s_val (768 * t + 596) (384 * t + 298) (by omega),
    s_val (384 * t + 298) (192 * t + 149) (by omega)]
  omega

lemma desc_201 (t : ℕ) (hy : 2 ≤ 256 * t + 201) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 201) < 256 * t + 201 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 201) (768 * t + 602) (by omega),
    s_val (768 * t + 602) (384 * t + 301) (by omega),
    s_val (384 * t + 301) (1152 * t + 902) (by omega),
    s_val (1152 * t + 902) (576 * t + 451) (by omega),
    s_val (576 * t + 451) (1728 * t + 1352) (by omega),
    s_val (1728 * t + 1352) (864 * t + 676) (by omega),
    s_val (864 * t + 676) (432 * t + 338) (by omega),
    s_val (432 * t + 338) (216 * t + 169) (by omega)]
  omega

lemma desc_203 (t : ℕ) (hy : 2 ≤ 256 * t + 203) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 203) < 256 * t + 203 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 203) (768 * t + 608) (by omega),
    s_val (768 * t + 608) (384 * t + 304) (by omega),
    s_val (384 * t + 304) (192 * t + 152) (by omega)]
  omega

lemma desc_205 (t : ℕ) (hy : 2 ≤ 256 * t + 205) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 205) < 256 * t + 205 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 205) (768 * t + 614) (by omega),
    s_val (768 * t + 614) (384 * t + 307) (by omega),
    s_val (384 * t + 307) (1152 * t + 920) (by omega),
    s_val (1152 * t + 920) (576 * t + 460) (by omega),
    s_val (576 * t + 460) (288 * t + 230) (by omega),
    s_val (288 * t + 230) (144 * t + 115) (by omega)]
  omega

lemma desc_207 (t : ℕ) (hy : 2 ≤ 256 * t + 207) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 207) < 256 * t + 207 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 207) (768 * t + 620) (by omega),
    s_val (768 * t + 620) (384 * t + 310) (by omega),
    s_val (384 * t + 310) (192 * t + 155) (by omega)]
  omega

lemma desc_211 (t : ℕ) (hy : 2 ≤ 256 * t + 211) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 211) < 256 * t + 211 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 211) (768 * t + 632) (by omega),
    s_val (768 * t + 632) (384 * t + 316) (by omega),
    s_val (384 * t + 316) (192 * t + 158) (by omega)]
  omega

lemma desc_213 (t : ℕ) (hy : 2 ≤ 256 * t + 213) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 213) < 256 * t + 213 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 213) (768 * t + 638) (by omega),
    s_val (768 * t + 638) (384 * t + 319) (by omega),
    s_val (384 * t + 319) (1152 * t + 956) (by omega),
    s_val (1152 * t + 956) (576 * t + 478) (by omega),
    s_val (576 * t + 478) (288 * t + 239) (by omega),
    s_val (288 * t + 239) (864 * t + 716) (by omega),
    s_val (864 * t + 716) (432 * t + 358) (by omega),
    s_val (432 * t + 358) (216 * t + 179) (by omega)]
  omega

lemma desc_215 (t : ℕ) (hy : 2 ≤ 256 * t + 215) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 215) < 256 * t + 215 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 215) (768 * t + 644) (by omega),
    s_val (768 * t + 644) (384 * t + 322) (by omega),
    s_val (384 * t + 322) (192 * t + 161) (by omega)]
  omega

lemma desc_217 (t : ℕ) (hy : 2 ≤ 256 * t + 217) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 217) < 256 * t + 217 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 217) (768 * t + 650) (by omega),
    s_val (768 * t + 650) (384 * t + 325) (by omega),
    s_val (384 * t + 325) (1152 * t + 974) (by omega),
    s_val (1152 * t + 974) (576 * t + 487) (by omega),
    s_val (576 * t + 487) (1728 * t + 1460) (by omega),
    s_val (1728 * t + 1460) (864 * t + 730) (by omega),
    s_val (864 * t + 730) (432 * t + 365) (by omega),
    s_val (432 * t + 365) (1296 * t + 1094) (by omega),
    s_val (1296 * t + 1094) (648 * t + 547) (by omega),
    s_val (648 * t + 547) (1944 * t + 1640) (by omega),
    s_val (1944 * t + 1640) (972 * t + 820) (by omega),
    s_val (972 * t + 820) (486 * t + 410) (by omega),
    s_val (486 * t + 410) (243 * t + 205) (by omega)]
  omega

lemma desc_219 (t : ℕ) (hy : 2 ≤ 256 * t + 219) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 219) < 256 * t + 219 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 219) (768 * t + 656) (by omega),
    s_val (768 * t + 656) (384 * t + 328) (by omega),
    s_val (384 * t + 328) (192 * t + 164) (by omega)]
  omega

lemma desc_221 (t : ℕ) (hy : 2 ≤ 256 * t + 221) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 221) < 256 * t + 221 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 221) (768 * t + 662) (by omega),
    s_val (768 * t + 662) (384 * t + 331) (by omega),
    s_val (384 * t + 331) (1152 * t + 992) (by omega),
    s_val (1152 * t + 992) (576 * t + 496) (by omega),
    s_val (576 * t + 496) (288 * t + 248) (by omega),
    s_val (288 * t + 248) (144 * t + 124) (by omega)]
  omega

lemma desc_223 (t : ℕ) (hy : 2 ≤ 256 * t + 223) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 223) < 256 * t + 223 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 223) (768 * t + 668) (by omega),
    s_val (768 * t + 668) (384 * t + 334) (by omega),
    s_val (384 * t + 334) (192 * t + 167) (by omega)]
  omega

lemma desc_227 (t : ℕ) (hy : 2 ≤ 256 * t + 227) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 227) < 256 * t + 227 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 227) (768 * t + 680) (by omega),
    s_val (768 * t + 680) (384 * t + 340) (by omega),
    s_val (384 * t + 340) (192 * t + 170) (by omega)]
  omega

lemma desc_231 (t : ℕ) (hy : 2 ≤ 256 * t + 231) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 231) < 256 * t + 231 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 231) (768 * t + 692) (by omega),
    s_val (768 * t + 692) (384 * t + 346) (by omega),
    s_val (384 * t + 346) (192 * t + 173) (by omega)]
  omega

lemma desc_233 (t : ℕ) (hy : 2 ≤ 256 * t + 233) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 233) < 256 * t + 233 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 233) (768 * t + 698) (by omega),
    s_val (768 * t + 698) (384 * t + 349) (by omega),
    s_val (384 * t + 349) (1152 * t + 1046) (by omega),
    s_val (1152 * t + 1046) (576 * t + 523) (by omega),
    s_val (576 * t + 523) (1728 * t + 1568) (by omega),
    s_val (1728 * t + 1568) (864 * t + 784) (by omega),
    s_val (864 * t + 784) (432 * t + 392) (by omega),
    s_val (432 * t + 392) (216 * t + 196) (by omega)]
  omega

lemma desc_235 (t : ℕ) (hy : 2 ≤ 256 * t + 235) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 235) < 256 * t + 235 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 235) (768 * t + 704) (by omega),
    s_val (768 * t + 704) (384 * t + 352) (by omega),
    s_val (384 * t + 352) (192 * t + 176) (by omega)]
  omega

lemma desc_237 (t : ℕ) (hy : 2 ≤ 256 * t + 237) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 237) < 256 * t + 237 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 237) (768 * t + 710) (by omega),
    s_val (768 * t + 710) (384 * t + 355) (by omega),
    s_val (384 * t + 355) (1152 * t + 1064) (by omega),
    s_val (1152 * t + 1064) (576 * t + 532) (by omega),
    s_val (576 * t + 532) (288 * t + 266) (by omega),
    s_val (288 * t + 266) (144 * t + 133) (by omega)]
  omega

lemma desc_239 (t : ℕ) (hy : 2 ≤ 256 * t + 239) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 239) < 256 * t + 239 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 239) (768 * t + 716) (by omega),
    s_val (768 * t + 716) (384 * t + 358) (by omega),
    s_val (384 * t + 358) (192 * t + 179) (by omega)]
  omega

lemma desc_241 (t : ℕ) (hy : 2 ≤ 256 * t + 241) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 241) < 256 * t + 241 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 241) (768 * t + 722) (by omega),
    s_val (768 * t + 722) (384 * t + 361) (by omega),
    s_val (384 * t + 361) (1152 * t + 1082) (by omega),
    s_val (1152 * t + 1082) (576 * t + 541) (by omega),
    s_val (576 * t + 541) (1728 * t + 1622) (by omega),
    s_val (1728 * t + 1622) (864 * t + 811) (by omega),
    s_val (864 * t + 811) (2592 * t + 2432) (by omega),
    s_val (2592 * t + 2432) (1296 * t + 1216) (by omega),
    s_val (1296 * t + 1216) (648 * t + 608) (by omega),
    s_val (648 * t + 608) (324 * t + 304) (by omega),
    s_val (324 * t + 304) (162 * t + 152) (by omega)]
  omega

lemma desc_243 (t : ℕ) (hy : 2 ≤ 256 * t + 243) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 243) < 256 * t + 243 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 243) (768 * t + 728) (by omega),
    s_val (768 * t + 728) (384 * t + 364) (by omega),
    s_val (384 * t + 364) (192 * t + 182) (by omega)]
  omega

lemma desc_245 (t : ℕ) (hy : 2 ≤ 256 * t + 245) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 245) < 256 * t + 245 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 245) (768 * t + 734) (by omega),
    s_val (768 * t + 734) (384 * t + 367) (by omega),
    s_val (384 * t + 367) (1152 * t + 1100) (by omega),
    s_val (1152 * t + 1100) (576 * t + 550) (by omega),
    s_val (576 * t + 550) (288 * t + 275) (by omega),
    s_val (288 * t + 275) (864 * t + 824) (by omega),
    s_val (864 * t + 824) (432 * t + 412) (by omega),
    s_val (432 * t + 412) (216 * t + 206) (by omega)]
  omega

lemma desc_247 (t : ℕ) (hy : 2 ≤ 256 * t + 247) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 247) < 256 * t + 247 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 247) (768 * t + 740) (by omega),
    s_val (768 * t + 740) (384 * t + 370) (by omega),
    s_val (384 * t + 370) (192 * t + 185) (by omega)]
  omega

lemma desc_249 (t : ℕ) (hy : 2 ≤ 256 * t + 249) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 249) < 256 * t + 249 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 249) (768 * t + 746) (by omega),
    s_val (768 * t + 746) (384 * t + 373) (by omega),
    s_val (384 * t + 373) (1152 * t + 1118) (by omega),
    s_val (1152 * t + 1118) (576 * t + 559) (by omega),
    s_val (576 * t + 559) (1728 * t + 1676) (by omega),
    s_val (1728 * t + 1676) (864 * t + 838) (by omega),
    s_val (864 * t + 838) (432 * t + 419) (by omega),
    s_val (432 * t + 419) (1296 * t + 1256) (by omega),
    s_val (1296 * t + 1256) (648 * t + 628) (by omega),
    s_val (648 * t + 628) (324 * t + 314) (by omega),
    s_val (324 * t + 314) (162 * t + 157) (by omega)]
  omega

lemma desc_251 (t : ℕ) (hy : 2 ≤ 256 * t + 251) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 251) < 256 * t + 251 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 251) (768 * t + 752) (by omega),
    s_val (768 * t + 752) (384 * t + 376) (by omega),
    s_val (384 * t + 376) (192 * t + 188) (by omega)]
  omega

lemma desc_253 (t : ℕ) (hy : 2 ≤ 256 * t + 253) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 253) < 256 * t + 253 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 253) (768 * t + 758) (by omega),
    s_val (768 * t + 758) (384 * t + 379) (by omega),
    s_val (384 * t + 379) (1152 * t + 1136) (by omega),
    s_val (1152 * t + 1136) (576 * t + 568) (by omega),
    s_val (576 * t + 568) (288 * t + 284) (by omega),
    s_val (288 * t + 284) (144 * t + 142) (by omega)]
  omega

lemma desc_255 (t : ℕ) (hy : 2 ≤ 256 * t + 255) :
    ∃ k : ℕ, (tmap^[k]) (256 * t + 255) < 256 * t + 255 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (256 * t + 255) (768 * t + 764) (by omega),
    s_val (768 * t + 764) (384 * t + 382) (by omega),
    s_val (384 * t + 382) (192 * t + 191) (by omega)]
  omega

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hc : y ∉ loopEntries) (hy : 2 ≤ y) :
    ∃ k : ℕ, (tmap^[k]) y < y := by
  by_cases h0 : y % 2 = 0
  · exact desc_even y h0 hy
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 256 ∧ y = 256 * t + r :=
    ⟨y / 256, y % 256, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 256).symm⟩
  interval_cases r
  · omega
  · exact h1 _ hc hy (by omega)
  · omega
  · exact desc_3 t hy
  · omega
  · exact h1 _ hc hy (by omega)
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
  · exact h1 _ hc hy (by omega)
  · omega
  · exact desc_19 t hy
  · omega
  · exact desc_21 t hy
  · omega
  · exact desc_23 t hy
  · omega
  · exact h1 _ hc hy (by omega)
  · omega
  · exact desc_27 t hy
  · omega
  · exact desc_29 t hy
  · omega
  · exact desc_31 t hy
  · omega
  · exact h1 _ hc hy (by omega)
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
  · exact desc_47 t hy
  · omega
  · exact h2 _ hc hy (by omega)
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
  · exact desc_63 t hy
  · omega
  · exact h2 _ hc hy (by omega)
  · omega
  · exact desc_67 t hy
  · omega
  · exact desc_69 t hy
  · omega
  · exact desc_71 t hy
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
  · exact h2 _ hc hy (by omega)
  · omega
  · exact desc_91 t hy
  · omega
  · exact desc_93 t hy
  · omega
  · exact desc_95 t hy
  · omega
  · exact h2 _ hc hy (by omega)
  · omega
  · exact desc_99 t hy
  · omega
  · exact h2 _ hc hy (by omega)
  · omega
  · exact desc_103 t hy
  · omega
  · exact desc_105 t hy
  · omega
  · exact desc_107 t hy
  · omega
  · exact desc_109 t hy
  · omega
  · exact desc_111 t hy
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
  · exact desc_127 t hy
  · omega
  · exact h3 _ hc hy (by omega)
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
  · exact h3 _ hc hy (by omega)
  · omega
  · exact desc_147 t hy
  · omega
  · exact desc_149 t hy
  · omega
  · exact desc_151 t hy
  · omega
  · exact h3 _ hc hy (by omega)
  · omega
  · exact desc_155 t hy
  · omega
  · exact desc_157 t hy
  · omega
  · exact desc_159 t hy
  · omega
  · exact desc_161 t hy
  · omega
  · exact desc_163 t hy
  · omega
  · exact h3 _ hc hy (by omega)
  · omega
  · exact desc_167 t hy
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
  · exact h3 _ hc hy (by omega)
  · omega
  · exact desc_187 t hy
  · omega
  · exact desc_189 t hy
  · omega
  · exact desc_191 t hy
  · omega
  · exact h4 _ hc hy (by omega)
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
  · exact desc_207 t hy
  · omega
  · exact h4 _ hc hy (by omega)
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
  · exact desc_223 t hy
  · omega
  · exact h4 _ hc hy (by omega)
  · omega
  · exact desc_227 t hy
  · omega
  · exact h4 _ hc hy (by omega)
  · omega
  · exact desc_231 t hy
  · omega
  · exact desc_233 t hy
  · omega
  · exact desc_235 t hy
  · omega
  · exact desc_237 t hy
  · omega
  · exact desc_239 t hy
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
  · exact desc_251 t hy
  · omega
  · exact desc_253 t hy
  · omega
  · exact desc_255 t hy

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a081169.main := by
  intro h1 h2 h3 h4
  have key : ∀ y : ℕ, 1 ≤ y → ∃ j, (tmap^[j]) y ∈ loopEntries := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      by_cases hc : y ∈ loopEntries
      · exact ⟨0, hc⟩
      · have hl : 2 ≤ y := by
          rcases Nat.lt_or_ge y 2 with h | h
          · exact absurd (show y ∈ loopEntries by interval_cases y; decide) hc
          · exact h
        obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hc hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
  intro n hn
  exact key n hn

end OMA.R_oeis_a081169_R1

