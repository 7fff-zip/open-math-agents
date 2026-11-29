import OMAStatements.S_oeis_a330073

/-!
Reduction oeis-a330073.R1 (the map n -> n/5 if 5 | n, else 5 (floor(n/5) + n + 1)).

Every value of an orbit from n >= 1 is >= 1, and 1 is the target.  By strong induction it
suffices that every orbit from n >= 2 drops below its start.  This descent is proved here for
multiples of 5 (one step) and, by uniform chains of at most 5 steps, for 36 of the
100 classes of n mod 125 prime to 5.  The remaining 64 classes are grouped by n mod 5
into H1 to H4.
-/

namespace OMA.R_oeis_a330073_R1

open OMA.S_oeis_a330073

/-- Descent for the classes with n = 1 (mod 5) not settled here. -/
def H1 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 125 = 1 ∨ y % 125 = 11 ∨ y % 125 = 21 ∨ y % 125 = 26 ∨ y % 125 = 31 ∨ y % 125 = 36 ∨ y % 125 = 46 ∨ y % 125 = 56 ∨ y % 125 = 61 ∨ y % 125 = 71 ∨ y % 125 = 76 ∨ y % 125 = 81 ∨ y % 125 = 101 ∨ y % 125 = 106 ∨ y % 125 = 111 ∨ y % 125 = 121) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with n = 2 (mod 5) not settled here. -/
def H2 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 125 = 2 ∨ y % 125 = 7 ∨ y % 125 = 17 ∨ y % 125 = 22 ∨ y % 125 = 32 ∨ y % 125 = 42 ∨ y % 125 = 47 ∨ y % 125 = 52 ∨ y % 125 = 57 ∨ y % 125 = 67 ∨ y % 125 = 77 ∨ y % 125 = 82 ∨ y % 125 = 92 ∨ y % 125 = 97 ∨ y % 125 = 102 ∨ y % 125 = 122) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with n = 3 (mod 5) not settled here. -/
def H3 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 125 = 18 ∨ y % 125 = 23 ∨ y % 125 = 28 ∨ y % 125 = 38 ∨ y % 125 = 43 ∨ y % 125 = 53 ∨ y % 125 = 63 ∨ y % 125 = 68 ∨ y % 125 = 73 ∨ y % 125 = 78 ∨ y % 125 = 88 ∨ y % 125 = 98 ∨ y % 125 = 103 ∨ y % 125 = 113 ∨ y % 125 = 118 ∨ y % 125 = 123) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the classes with n = 4 (mod 5) not settled here. -/
def H4 : Prop := ∀ y : ℕ, 2 ≤ y → (y % 125 = 9 ∨ y % 125 = 14 ∨ y % 125 = 19 ∨ y % 125 = 39 ∨ y % 125 = 44 ∨ y % 125 = 49 ∨ y % 125 = 59 ∨ y % 125 = 64 ∨ y % 125 = 74 ∨ y % 125 = 84 ∨ y % 125 = 89 ∨ y % 125 = 94 ∨ y % 125 = 99 ∨ y % 125 = 109 ∨ y % 125 = 119 ∨ y % 125 = 124) →
  ∃ k : ℕ, (f^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 5 = 0 ∧ 5 * v = y) ∨ (y % 5 ≠ 0 ∧ v = 5 * (y / 5 + y + 1))) : f y = v := by
  unfold f
  split_ifs <;> omega

lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ f y := by
  unfold f
  split_ifs <;> omega

lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ (f^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_pos _ ih

lemma desc_zero (y : ℕ) (h : y % 5 = 0) (hy : 1 ≤ y) : ∃ k : ℕ, (f^[k]) y < y :=
  ⟨1, by rw [show (f^[1]) y = f y from rfl, s_val y (y / 5) (by omega)]; omega⟩

lemma desc_3 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 3) < 125 * t + 3 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 3) = f (f (f (f (f (125 * t + 3))))) from rfl,
    s_val (125 * t + 3) (750 * t + 20) (by omega),
    s_val (750 * t + 20) (150 * t + 4) (by omega),
    s_val (150 * t + 4) (900 * t + 25) (by omega),
    s_val (900 * t + 25) (180 * t + 5) (by omega),
    s_val (180 * t + 5) (36 * t + 1) (by omega)]
  omega

lemma desc_4 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 4) < 125 * t + 4 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 4) = f (f (f (125 * t + 4))) from rfl,
    s_val (125 * t + 4) (750 * t + 25) (by omega),
    s_val (750 * t + 25) (150 * t + 5) (by omega),
    s_val (150 * t + 5) (30 * t + 1) (by omega)]
  omega

lemma desc_6 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 6) < 125 * t + 6 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 6) = f (f (f (f (f (125 * t + 6))))) from rfl,
    s_val (125 * t + 6) (750 * t + 40) (by omega),
    s_val (750 * t + 40) (150 * t + 8) (by omega),
    s_val (150 * t + 8) (900 * t + 50) (by omega),
    s_val (900 * t + 50) (180 * t + 10) (by omega),
    s_val (180 * t + 10) (36 * t + 2) (by omega)]
  omega

lemma desc_8 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 8) < 125 * t + 8 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 8) = f (f (f (125 * t + 8))) from rfl,
    s_val (125 * t + 8) (750 * t + 50) (by omega),
    s_val (750 * t + 50) (150 * t + 10) (by omega),
    s_val (150 * t + 10) (30 * t + 2) (by omega)]
  omega

lemma desc_12 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 12) < 125 * t + 12 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 12) = f (f (f (125 * t + 12))) from rfl,
    s_val (125 * t + 12) (750 * t + 75) (by omega),
    s_val (750 * t + 75) (150 * t + 15) (by omega),
    s_val (150 * t + 15) (30 * t + 3) (by omega)]
  omega

lemma desc_13 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 13) < 125 * t + 13 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 13) = f (f (f (f (f (125 * t + 13))))) from rfl,
    s_val (125 * t + 13) (750 * t + 80) (by omega),
    s_val (750 * t + 80) (150 * t + 16) (by omega),
    s_val (150 * t + 16) (900 * t + 100) (by omega),
    s_val (900 * t + 100) (180 * t + 20) (by omega),
    s_val (180 * t + 20) (36 * t + 4) (by omega)]
  omega

lemma desc_16 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 16) < 125 * t + 16 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 16) = f (f (f (125 * t + 16))) from rfl,
    s_val (125 * t + 16) (750 * t + 100) (by omega),
    s_val (750 * t + 100) (150 * t + 20) (by omega),
    s_val (150 * t + 20) (30 * t + 4) (by omega)]
  omega

lemma desc_24 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 24) < 125 * t + 24 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 24) = f (f (f (f (f (125 * t + 24))))) from rfl,
    s_val (125 * t + 24) (750 * t + 145) (by omega),
    s_val (750 * t + 145) (150 * t + 29) (by omega),
    s_val (150 * t + 29) (900 * t + 175) (by omega),
    s_val (900 * t + 175) (180 * t + 35) (by omega),
    s_val (180 * t + 35) (36 * t + 7) (by omega)]
  omega

lemma desc_27 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 27) < 125 * t + 27 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 27) = f (f (f (f (f (125 * t + 27))))) from rfl,
    s_val (125 * t + 27) (750 * t + 165) (by omega),
    s_val (750 * t + 165) (150 * t + 33) (by omega),
    s_val (150 * t + 33) (900 * t + 200) (by omega),
    s_val (900 * t + 200) (180 * t + 40) (by omega),
    s_val (180 * t + 40) (36 * t + 8) (by omega)]
  omega

lemma desc_29 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 29) < 125 * t + 29 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 29) = f (f (f (125 * t + 29))) from rfl,
    s_val (125 * t + 29) (750 * t + 175) (by omega),
    s_val (750 * t + 175) (150 * t + 35) (by omega),
    s_val (150 * t + 35) (30 * t + 7) (by omega)]
  omega

lemma desc_33 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 33) < 125 * t + 33 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 33) = f (f (f (125 * t + 33))) from rfl,
    s_val (125 * t + 33) (750 * t + 200) (by omega),
    s_val (750 * t + 200) (150 * t + 40) (by omega),
    s_val (150 * t + 40) (30 * t + 8) (by omega)]
  omega

lemma desc_34 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 34) < 125 * t + 34 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 34) = f (f (f (f (f (125 * t + 34))))) from rfl,
    s_val (125 * t + 34) (750 * t + 205) (by omega),
    s_val (750 * t + 205) (150 * t + 41) (by omega),
    s_val (150 * t + 41) (900 * t + 250) (by omega),
    s_val (900 * t + 250) (180 * t + 50) (by omega),
    s_val (180 * t + 50) (36 * t + 10) (by omega)]
  omega

lemma desc_37 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 37) < 125 * t + 37 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 37) = f (f (f (125 * t + 37))) from rfl,
    s_val (125 * t + 37) (750 * t + 225) (by omega),
    s_val (750 * t + 225) (150 * t + 45) (by omega),
    s_val (150 * t + 45) (30 * t + 9) (by omega)]
  omega

lemma desc_41 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 41) < 125 * t + 41 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 41) = f (f (f (125 * t + 41))) from rfl,
    s_val (125 * t + 41) (750 * t + 250) (by omega),
    s_val (750 * t + 250) (150 * t + 50) (by omega),
    s_val (150 * t + 50) (30 * t + 10) (by omega)]
  omega

lemma desc_48 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 48) < 125 * t + 48 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 48) = f (f (f (f (f (125 * t + 48))))) from rfl,
    s_val (125 * t + 48) (750 * t + 290) (by omega),
    s_val (750 * t + 290) (150 * t + 58) (by omega),
    s_val (150 * t + 58) (900 * t + 350) (by omega),
    s_val (900 * t + 350) (180 * t + 70) (by omega),
    s_val (180 * t + 70) (36 * t + 14) (by omega)]
  omega

lemma desc_51 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 51) < 125 * t + 51 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 51) = f (f (f (f (f (125 * t + 51))))) from rfl,
    s_val (125 * t + 51) (750 * t + 310) (by omega),
    s_val (750 * t + 310) (150 * t + 62) (by omega),
    s_val (150 * t + 62) (900 * t + 375) (by omega),
    s_val (900 * t + 375) (180 * t + 75) (by omega),
    s_val (180 * t + 75) (36 * t + 15) (by omega)]
  omega

lemma desc_54 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 54) < 125 * t + 54 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 54) = f (f (f (125 * t + 54))) from rfl,
    s_val (125 * t + 54) (750 * t + 325) (by omega),
    s_val (750 * t + 325) (150 * t + 65) (by omega),
    s_val (150 * t + 65) (30 * t + 13) (by omega)]
  omega

lemma desc_58 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 58) < 125 * t + 58 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 58) = f (f (f (125 * t + 58))) from rfl,
    s_val (125 * t + 58) (750 * t + 350) (by omega),
    s_val (750 * t + 350) (150 * t + 70) (by omega),
    s_val (150 * t + 70) (30 * t + 14) (by omega)]
  omega

lemma desc_62 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 62) < 125 * t + 62 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 62) = f (f (f (125 * t + 62))) from rfl,
    s_val (125 * t + 62) (750 * t + 375) (by omega),
    s_val (750 * t + 375) (150 * t + 75) (by omega),
    s_val (150 * t + 75) (30 * t + 15) (by omega)]
  omega

lemma desc_66 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 66) < 125 * t + 66 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 66) = f (f (f (125 * t + 66))) from rfl,
    s_val (125 * t + 66) (750 * t + 400) (by omega),
    s_val (750 * t + 400) (150 * t + 80) (by omega),
    s_val (150 * t + 80) (30 * t + 16) (by omega)]
  omega

lemma desc_69 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 69) < 125 * t + 69 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 69) = f (f (f (f (f (125 * t + 69))))) from rfl,
    s_val (125 * t + 69) (750 * t + 415) (by omega),
    s_val (750 * t + 415) (150 * t + 83) (by omega),
    s_val (150 * t + 83) (900 * t + 500) (by omega),
    s_val (900 * t + 500) (180 * t + 100) (by omega),
    s_val (180 * t + 100) (36 * t + 20) (by omega)]
  omega

lemma desc_72 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 72) < 125 * t + 72 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 72) = f (f (f (f (f (125 * t + 72))))) from rfl,
    s_val (125 * t + 72) (750 * t + 435) (by omega),
    s_val (750 * t + 435) (150 * t + 87) (by omega),
    s_val (150 * t + 87) (900 * t + 525) (by omega),
    s_val (900 * t + 525) (180 * t + 105) (by omega),
    s_val (180 * t + 105) (36 * t + 21) (by omega)]
  omega

lemma desc_79 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 79) < 125 * t + 79 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 79) = f (f (f (125 * t + 79))) from rfl,
    s_val (125 * t + 79) (750 * t + 475) (by omega),
    s_val (750 * t + 475) (150 * t + 95) (by omega),
    s_val (150 * t + 95) (30 * t + 19) (by omega)]
  omega

lemma desc_83 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 83) < 125 * t + 83 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 83) = f (f (f (125 * t + 83))) from rfl,
    s_val (125 * t + 83) (750 * t + 500) (by omega),
    s_val (750 * t + 500) (150 * t + 100) (by omega),
    s_val (150 * t + 100) (30 * t + 20) (by omega)]
  omega

lemma desc_86 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 86) < 125 * t + 86 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 86) = f (f (f (f (f (125 * t + 86))))) from rfl,
    s_val (125 * t + 86) (750 * t + 520) (by omega),
    s_val (750 * t + 520) (150 * t + 104) (by omega),
    s_val (150 * t + 104) (900 * t + 625) (by omega),
    s_val (900 * t + 625) (180 * t + 125) (by omega),
    s_val (180 * t + 125) (36 * t + 25) (by omega)]
  omega

lemma desc_87 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 87) < 125 * t + 87 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 87) = f (f (f (125 * t + 87))) from rfl,
    s_val (125 * t + 87) (750 * t + 525) (by omega),
    s_val (750 * t + 525) (150 * t + 105) (by omega),
    s_val (150 * t + 105) (30 * t + 21) (by omega)]
  omega

lemma desc_91 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 91) < 125 * t + 91 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 91) = f (f (f (125 * t + 91))) from rfl,
    s_val (125 * t + 91) (750 * t + 550) (by omega),
    s_val (750 * t + 550) (150 * t + 110) (by omega),
    s_val (150 * t + 110) (30 * t + 22) (by omega)]
  omega

lemma desc_93 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 93) < 125 * t + 93 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 93) = f (f (f (f (f (125 * t + 93))))) from rfl,
    s_val (125 * t + 93) (750 * t + 560) (by omega),
    s_val (750 * t + 560) (150 * t + 112) (by omega),
    s_val (150 * t + 112) (900 * t + 675) (by omega),
    s_val (900 * t + 675) (180 * t + 135) (by omega),
    s_val (180 * t + 135) (36 * t + 27) (by omega)]
  omega

lemma desc_96 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 96) < 125 * t + 96 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 96) = f (f (f (f (f (125 * t + 96))))) from rfl,
    s_val (125 * t + 96) (750 * t + 580) (by omega),
    s_val (750 * t + 580) (150 * t + 116) (by omega),
    s_val (150 * t + 116) (900 * t + 700) (by omega),
    s_val (900 * t + 700) (180 * t + 140) (by omega),
    s_val (180 * t + 140) (36 * t + 28) (by omega)]
  omega

lemma desc_104 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 104) < 125 * t + 104 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 104) = f (f (f (125 * t + 104))) from rfl,
    s_val (125 * t + 104) (750 * t + 625) (by omega),
    s_val (750 * t + 625) (150 * t + 125) (by omega),
    s_val (150 * t + 125) (30 * t + 25) (by omega)]
  omega

lemma desc_107 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 107) < 125 * t + 107 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 107) = f (f (f (f (f (125 * t + 107))))) from rfl,
    s_val (125 * t + 107) (750 * t + 645) (by omega),
    s_val (750 * t + 645) (150 * t + 129) (by omega),
    s_val (150 * t + 129) (900 * t + 775) (by omega),
    s_val (900 * t + 775) (180 * t + 155) (by omega),
    s_val (180 * t + 155) (36 * t + 31) (by omega)]
  omega

lemma desc_108 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 108) < 125 * t + 108 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 108) = f (f (f (125 * t + 108))) from rfl,
    s_val (125 * t + 108) (750 * t + 650) (by omega),
    s_val (750 * t + 650) (150 * t + 130) (by omega),
    s_val (150 * t + 130) (30 * t + 26) (by omega)]
  omega

lemma desc_112 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 112) < 125 * t + 112 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 112) = f (f (f (125 * t + 112))) from rfl,
    s_val (125 * t + 112) (750 * t + 675) (by omega),
    s_val (750 * t + 675) (150 * t + 135) (by omega),
    s_val (150 * t + 135) (30 * t + 27) (by omega)]
  omega

lemma desc_114 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 114) < 125 * t + 114 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 114) = f (f (f (f (f (125 * t + 114))))) from rfl,
    s_val (125 * t + 114) (750 * t + 685) (by omega),
    s_val (750 * t + 685) (150 * t + 137) (by omega),
    s_val (150 * t + 137) (900 * t + 825) (by omega),
    s_val (900 * t + 825) (180 * t + 165) (by omega),
    s_val (180 * t + 165) (36 * t + 33) (by omega)]
  omega

lemma desc_116 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 116) < 125 * t + 116 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 116) = f (f (f (125 * t + 116))) from rfl,
    s_val (125 * t + 116) (750 * t + 700) (by omega),
    s_val (750 * t + 700) (150 * t + 140) (by omega),
    s_val (150 * t + 140) (30 * t + 28) (by omega)]
  omega

lemma desc_117 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 117) < 125 * t + 117 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 117) = f (f (f (f (f (125 * t + 117))))) from rfl,
    s_val (125 * t + 117) (750 * t + 705) (by omega),
    s_val (750 * t + 705) (150 * t + 141) (by omega),
    s_val (150 * t + 141) (900 * t + 850) (by omega),
    s_val (900 * t + 850) (180 * t + 170) (by omega),
    s_val (180 * t + 170) (36 * t + 34) (by omega)]
  omega

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hy : 2 ≤ y) :
    ∃ k : ℕ, (f^[k]) y < y := by
  by_cases h0 : y % 5 = 0
  · exact desc_zero y h0 (by omega)
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 125 ∧ y = 125 * t + r :=
    ⟨y / 125, y % 125, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 125).symm⟩
  interval_cases r
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact desc_3 t
  · exact desc_4 t
  · omega
  · exact desc_6 t
  · exact h2 _ hy (by omega)
  · exact desc_8 t
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_12 t
  · exact desc_13 t
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_16 t
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact desc_24 t
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_27 t
  · exact h3 _ hy (by omega)
  · exact desc_29 t
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact desc_33 t
  · exact desc_34 t
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_37 t
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_41 t
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact desc_48 t
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_51 t
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact desc_54 t
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact desc_58 t
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_62 t
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_66 t
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact desc_69 t
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_72 t
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact desc_79 t
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact desc_83 t
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_86 t
  · exact desc_87 t
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_91 t
  · exact h2 _ hy (by omega)
  · exact desc_93 t
  · exact h4 _ hy (by omega)
  · omega
  · exact desc_96 t
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact desc_104 t
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_107 t
  · exact desc_108 t
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact desc_112 t
  · exact h3 _ hy (by omega)
  · exact desc_114 t
  · omega
  · exact desc_116 t
  · exact desc_117 t
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)
  · omega
  · exact h1 _ hy (by omega)
  · exact h2 _ hy (by omega)
  · exact h3 _ hy (by omega)
  · exact h4 _ hy (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a330073.main := by
  intro h1 h2 h3 h4
  have key : ∀ y : ℕ, 1 ≤ y → ∃ j, (f^[j]) y = 1 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      rcases Nat.lt_or_ge y 2 with hl | hl
      · exact ⟨0, by simp only [Function.iterate_zero, id]; omega⟩
      · obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
  exact key

end OMA.R_oeis_a330073_R1

