import OMAReductions.R_OeisA212496_conjecture_4_R1

-- Step OeisA212496.conjecture_4.R1.H1: hypothesis H1 of reduction OeisA212496.conjecture_4.R1
-- Credit: @dogaozden

open scoped ArithmeticFunction.Omega

theorem OMA.A212496c4.s (k m : ℕ) (hm : m = k + 1) : OeisA212496.b m = OeisA212496.b k +
    (if (m + Ω m) % 2 = 0 then (1 : ℚ) else -1) / (m : ℚ) := by
  subst hm; unfold OeisA212496.b; rw [Finset.sum_Icc_succ_top (by omega)]

theorem OMA.A212496c4.v0 : OeisA212496.b 0 = 0 := by simp [OeisA212496.b]

theorem OMA.A212496c4.om2 : Ω 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om3 : Ω 3 = 1 := by
  rw [show (3 : ℕ) = 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om4 : Ω 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om5 : Ω 5 = 1 := by
  rw [show (5 : ℕ) = 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om6 : Ω 6 = 2 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om7 : Ω 7 = 1 := by
  rw [show (7 : ℕ) = 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om8 : Ω 8 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om9 : Ω 9 = 2 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om10 : Ω 10 = 2 := by
  rw [show (10 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om11 : Ω 11 = 1 := by
  rw [show (11 : ℕ) = 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om12 : Ω 12 = 3 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om13 : Ω 13 = 1 := by
  rw [show (13 : ℕ) = 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om14 : Ω 14 = 2 := by
  rw [show (14 : ℕ) = 2 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om15 : Ω 15 = 2 := by
  rw [show (15 : ℕ) = 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om16 : Ω 16 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om17 : Ω 17 = 1 := by
  rw [show (17 : ℕ) = 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om18 : Ω 18 = 3 := by
  rw [show (18 : ℕ) = 2 ^ 1 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om19 : Ω 19 = 1 := by
  rw [show (19 : ℕ) = 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om20 : Ω 20 = 3 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om21 : Ω 21 = 2 := by
  rw [show (21 : ℕ) = 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om22 : Ω 22 = 2 := by
  rw [show (22 : ℕ) = 2 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om23 : Ω 23 = 1 := by
  rw [show (23 : ℕ) = 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om24 : Ω 24 = 4 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om25 : Ω 25 = 2 := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om26 : Ω 26 = 2 := by
  rw [show (26 : ℕ) = 2 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om27 : Ω 27 = 3 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om28 : Ω 28 = 3 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om29 : Ω 29 = 1 := by
  rw [show (29 : ℕ) = 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om30 : Ω 30 = 3 := by
  rw [show (30 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om31 : Ω 31 = 1 := by
  rw [show (31 : ℕ) = 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om32 : Ω 32 = 5 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om33 : Ω 33 = 2 := by
  rw [show (33 : ℕ) = 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om34 : Ω 34 = 2 := by
  rw [show (34 : ℕ) = 2 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om35 : Ω 35 = 2 := by
  rw [show (35 : ℕ) = 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om36 : Ω 36 = 4 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om37 : Ω 37 = 1 := by
  rw [show (37 : ℕ) = 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om38 : Ω 38 = 2 := by
  rw [show (38 : ℕ) = 2 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om39 : Ω 39 = 2 := by
  rw [show (39 : ℕ) = 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om40 : Ω 40 = 4 := by
  rw [show (40 : ℕ) = 2 ^ 3 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om41 : Ω 41 = 1 := by
  rw [show (41 : ℕ) = 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om42 : Ω 42 = 3 := by
  rw [show (42 : ℕ) = 2 ^ 1 * 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om43 : Ω 43 = 1 := by
  rw [show (43 : ℕ) = 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om44 : Ω 44 = 3 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om45 : Ω 45 = 3 := by
  rw [show (45 : ℕ) = 3 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om46 : Ω 46 = 2 := by
  rw [show (46 : ℕ) = 2 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om47 : Ω 47 = 1 := by
  rw [show (47 : ℕ) = 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om48 : Ω 48 = 5 := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om49 : Ω 49 = 2 := by
  rw [show (49 : ℕ) = 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om50 : Ω 50 = 3 := by
  rw [show (50 : ℕ) = 2 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om51 : Ω 51 = 2 := by
  rw [show (51 : ℕ) = 3 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om52 : Ω 52 = 3 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om53 : Ω 53 = 1 := by
  rw [show (53 : ℕ) = 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om54 : Ω 54 = 4 := by
  rw [show (54 : ℕ) = 2 ^ 1 * 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om55 : Ω 55 = 2 := by
  rw [show (55 : ℕ) = 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om56 : Ω 56 = 4 := by
  rw [show (56 : ℕ) = 2 ^ 3 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om57 : Ω 57 = 2 := by
  rw [show (57 : ℕ) = 3 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om58 : Ω 58 = 2 := by
  rw [show (58 : ℕ) = 2 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om59 : Ω 59 = 1 := by
  rw [show (59 : ℕ) = 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om60 : Ω 60 = 4 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om61 : Ω 61 = 1 := by
  rw [show (61 : ℕ) = 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om62 : Ω 62 = 2 := by
  rw [show (62 : ℕ) = 2 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om63 : Ω 63 = 3 := by
  rw [show (63 : ℕ) = 3 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om64 : Ω 64 = 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om65 : Ω 65 = 2 := by
  rw [show (65 : ℕ) = 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om66 : Ω 66 = 3 := by
  rw [show (66 : ℕ) = 2 ^ 1 * 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om67 : Ω 67 = 1 := by
  rw [show (67 : ℕ) = 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om68 : Ω 68 = 3 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om69 : Ω 69 = 2 := by
  rw [show (69 : ℕ) = 3 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om70 : Ω 70 = 3 := by
  rw [show (70 : ℕ) = 2 ^ 1 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om71 : Ω 71 = 1 := by
  rw [show (71 : ℕ) = 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om72 : Ω 72 = 5 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om73 : Ω 73 = 1 := by
  rw [show (73 : ℕ) = 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om74 : Ω 74 = 2 := by
  rw [show (74 : ℕ) = 2 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om75 : Ω 75 = 3 := by
  rw [show (75 : ℕ) = 3 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om76 : Ω 76 = 3 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om77 : Ω 77 = 2 := by
  rw [show (77 : ℕ) = 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om78 : Ω 78 = 3 := by
  rw [show (78 : ℕ) = 2 ^ 1 * 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om79 : Ω 79 = 1 := by
  rw [show (79 : ℕ) = 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om80 : Ω 80 = 5 := by
  rw [show (80 : ℕ) = 2 ^ 4 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c4.om1 : Ω 1 = 0 := by simp

theorem OMA.A212496c4.v1 : OeisA212496.b 1 = (-1 : ℚ) / 1 := by
  rw [OMA.A212496c4.s 0 1 rfl, OMA.A212496c4.v0, OMA.A212496c4.om1]; norm_num

theorem OMA.A212496c4.v2 : OeisA212496.b 2 = (-3 : ℚ) / 2 := by
  rw [OMA.A212496c4.s 1 2 rfl, OMA.A212496c4.v1, OMA.A212496c4.om2]; norm_num

theorem OMA.A212496c4.v3 : OeisA212496.b 3 = (-7 : ℚ) / 6 := by
  rw [OMA.A212496c4.s 2 3 rfl, OMA.A212496c4.v2, OMA.A212496c4.om3]; norm_num

theorem OMA.A212496c4.v4 : OeisA212496.b 4 = (-11 : ℚ) / 12 := by
  rw [OMA.A212496c4.s 3 4 rfl, OMA.A212496c4.v3, OMA.A212496c4.om4]; norm_num

theorem OMA.A212496c4.v5 : OeisA212496.b 5 = (-43 : ℚ) / 60 := by
  rw [OMA.A212496c4.s 4 5 rfl, OMA.A212496c4.v4, OMA.A212496c4.om5]; norm_num

theorem OMA.A212496c4.v6 : OeisA212496.b 6 = (-11 : ℚ) / 20 := by
  rw [OMA.A212496c4.s 5 6 rfl, OMA.A212496c4.v5, OMA.A212496c4.om6]; norm_num

theorem OMA.A212496c4.v7 : OeisA212496.b 7 = (-57 : ℚ) / 140 := by
  rw [OMA.A212496c4.s 6 7 rfl, OMA.A212496c4.v6, OMA.A212496c4.om7]; norm_num

theorem OMA.A212496c4.v8 : OeisA212496.b 8 = (-149 : ℚ) / 280 := by
  rw [OMA.A212496c4.s 7 8 rfl, OMA.A212496c4.v7, OMA.A212496c4.om8]; norm_num

theorem OMA.A212496c4.v9 : OeisA212496.b 9 = (-1621 : ℚ) / 2520 := by
  rw [OMA.A212496c4.s 8 9 rfl, OMA.A212496c4.v8, OMA.A212496c4.om9]; norm_num

theorem OMA.A212496c4.v10 : OeisA212496.b 10 = (-1369 : ℚ) / 2520 := by
  rw [OMA.A212496c4.s 9 10 rfl, OMA.A212496c4.v9, OMA.A212496c4.om10]; norm_num

theorem OMA.A212496c4.v11 : OeisA212496.b 11 = (-12539 : ℚ) / 27720 := by
  rw [OMA.A212496c4.s 10 11 rfl, OMA.A212496c4.v10, OMA.A212496c4.om11]; norm_num

theorem OMA.A212496c4.v12 : OeisA212496.b 12 = (-14849 : ℚ) / 27720 := by
  rw [OMA.A212496c4.s 11 12 rfl, OMA.A212496c4.v11, OMA.A212496c4.om12]; norm_num

theorem OMA.A212496c4.v13 : OeisA212496.b 13 = (-165317 : ℚ) / 360360 := by
  rw [OMA.A212496c4.s 12 13 rfl, OMA.A212496c4.v12, OMA.A212496c4.om13]; norm_num

theorem OMA.A212496c4.v14 : OeisA212496.b 14 = (-139577 : ℚ) / 360360 := by
  rw [OMA.A212496c4.s 13 14 rfl, OMA.A212496c4.v13, OMA.A212496c4.om14]; norm_num

theorem OMA.A212496c4.v15 : OeisA212496.b 15 = (-163601 : ℚ) / 360360 := by
  rw [OMA.A212496c4.s 14 15 rfl, OMA.A212496c4.v14, OMA.A212496c4.om15]; norm_num

theorem OMA.A212496c4.v16 : OeisA212496.b 16 = (-282157 : ℚ) / 720720 := by
  rw [OMA.A212496c4.s 15 16 rfl, OMA.A212496c4.v15, OMA.A212496c4.om16]; norm_num

theorem OMA.A212496c4.v17 : OeisA212496.b 17 = (-4075949 : ℚ) / 12252240 := by
  rw [OMA.A212496c4.s 16 17 rfl, OMA.A212496c4.v16, OMA.A212496c4.om17]; norm_num

theorem OMA.A212496c4.v18 : OeisA212496.b 18 = (-1585543 : ℚ) / 4084080 := by
  rw [OMA.A212496c4.s 17 18 rfl, OMA.A212496c4.v17, OMA.A212496c4.om18]; norm_num

theorem OMA.A212496c4.v19 : OeisA212496.b 19 = (-26041237 : ℚ) / 77597520 := by
  rw [OMA.A212496c4.s 18 19 rfl, OMA.A212496c4.v18, OMA.A212496c4.om19]; norm_num

theorem OMA.A212496c4.v20 : OeisA212496.b 20 = (-29921113 : ℚ) / 77597520 := by
  rw [OMA.A212496c4.s 19 20 rfl, OMA.A212496c4.v19, OMA.A212496c4.om20]; norm_num

theorem OMA.A212496c4.v21 : OeisA212496.b 21 = (-1600773 : ℚ) / 3695120 := by
  rw [OMA.A212496c4.s 20 21 rfl, OMA.A212496c4.v20, OMA.A212496c4.om21]; norm_num

theorem OMA.A212496c4.v22 : OeisA212496.b 22 = (-1432813 : ℚ) / 3695120 := by
  rw [OMA.A212496c4.s 21 22 rfl, OMA.A212496c4.v21, OMA.A212496c4.om22]; norm_num

theorem OMA.A212496c4.v23 : OeisA212496.b 23 = (-29259579 : ℚ) / 84987760 := by
  rw [OMA.A212496c4.s 22 23 rfl, OMA.A212496c4.v22, OMA.A212496c4.om23]; norm_num

theorem OMA.A212496c4.v24 : OeisA212496.b 24 = (-77155267 : ℚ) / 254963280 := by
  rw [OMA.A212496c4.s 23 24 rfl, OMA.A212496c4.v23, OMA.A212496c4.om24]; norm_num

theorem OMA.A212496c4.v25 : OeisA212496.b 25 = (-436768991 : ℚ) / 1274816400 := by
  rw [OMA.A212496c4.s 24 25 rfl, OMA.A212496c4.v24, OMA.A212496c4.om25]; norm_num

theorem OMA.A212496c4.v26 : OeisA212496.b 26 = (-387737591 : ℚ) / 1274816400 := by
  rw [OMA.A212496c4.s 25 26 rfl, OMA.A212496c4.v25, OMA.A212496c4.om26]; norm_num

theorem OMA.A212496c4.v27 : OeisA212496.b 27 = (-3064699519 : ℚ) / 11473347600 := by
  rw [OMA.A212496c4.s 26 27 rfl, OMA.A212496c4.v26, OMA.A212496c4.om27]; norm_num

theorem OMA.A212496c4.v28 : OeisA212496.b 28 = (-24321233533 : ℚ) / 80313433200 := by
  rw [OMA.A212496c4.s 27 28 rfl, OMA.A212496c4.v27, OMA.A212496c4.om28]; norm_num

theorem OMA.A212496c4.v29 : OeisA212496.b 29 = (-625002339257 : ℚ) / 2329089562800 := by
  rw [OMA.A212496c4.s 28 29 rfl, OMA.A212496c4.v28, OMA.A212496c4.om29]; norm_num

theorem OMA.A212496c4.v30 : OeisA212496.b 30 = (-702638658017 : ℚ) / 2329089562800 := by
  rw [OMA.A212496c4.s 29 30 rfl, OMA.A212496c4.v29, OMA.A212496c4.om30]; norm_num

theorem OMA.A212496c4.v31 : OeisA212496.b 31 = (-19452708835727 : ℚ) / 72201776446800 := by
  rw [OMA.A212496c4.s 30 31 rfl, OMA.A212496c4.v30, OMA.A212496c4.om31]; norm_num

theorem OMA.A212496c4.v32 : OeisA212496.b 32 = (-43418028699379 : ℚ) / 144403552893600 := by
  rw [OMA.A212496c4.s 31 32 rfl, OMA.A212496c4.v31, OMA.A212496c4.om32]; norm_num

theorem OMA.A212496c4.v33 : OeisA212496.b 33 = (-47793893938579 : ℚ) / 144403552893600 := by
  rw [OMA.A212496c4.s 32 33 rfl, OMA.A212496c4.v32, OMA.A212496c4.om33]; norm_num

theorem OMA.A212496c4.v34 : OeisA212496.b 34 = (-43546730618179 : ℚ) / 144403552893600 := by
  rw [OMA.A212496c4.s 33 34 rfl, OMA.A212496c4.v33, OMA.A212496c4.om34]; norm_num

theorem OMA.A212496c4.v35 : OeisA212496.b 35 = (-47672546415139 : ℚ) / 144403552893600 := by
  rw [OMA.A212496c4.s 34 35 rfl, OMA.A212496c4.v34, OMA.A212496c4.om35]; norm_num

theorem OMA.A212496c4.v36 : OeisA212496.b 36 = (-43661336612539 : ℚ) / 144403552893600 := by
  rw [OMA.A212496c4.s 35 36 rfl, OMA.A212496c4.v35, OMA.A212496c4.om36]; norm_num

theorem OMA.A212496c4.v37 : OeisA212496.b 37 = (-1471065901770343 : ℚ) / 5342931457063200 := by
  rw [OMA.A212496c4.s 36 37 rfl, OMA.A212496c4.v36, OMA.A212496c4.om37]; norm_num

theorem OMA.A212496c4.v38 : OeisA212496.b 38 = (-1330462442373943 : ℚ) / 5342931457063200 := by
  rw [OMA.A212496c4.s 37 38 rfl, OMA.A212496c4.v37, OMA.A212496c4.om38]; norm_num

theorem OMA.A212496c4.v39 : OeisA212496.b 39 = (-1467460684862743 : ℚ) / 5342931457063200 := by
  rw [OMA.A212496c4.s 38 39 rfl, OMA.A212496c4.v38, OMA.A212496c4.om39]; norm_num

theorem OMA.A212496c4.v40 : OeisA212496.b 40 = (-1333887398436163 : ℚ) / 5342931457063200 := by
  rw [OMA.A212496c4.s 39 40 rfl, OMA.A212496c4.v39, OMA.A212496c4.om40]; norm_num

theorem OMA.A212496c4.v41 : OeisA212496.b 41 = (-49346451878819483 : ℚ) / 219060189739591200 := by
  rw [OMA.A212496c4.s 40 41 rfl, OMA.A212496c4.v40, OMA.A212496c4.om41]; norm_num

theorem OMA.A212496c4.v42 : OeisA212496.b 42 = (-54562170682143083 : ℚ) / 219060189739591200 := by
  rw [OMA.A212496c4.s 41 42 rfl, OMA.A212496c4.v41, OMA.A212496c4.om42]; norm_num

theorem OMA.A212496c4.v43 : OeisA212496.b 43 = (-2127113149592561369 : ℚ) / 9419588158802421600 := by
  rw [OMA.A212496c4.s 42 43 rfl, OMA.A212496c4.v42, OMA.A212496c4.om43]; norm_num

theorem OMA.A212496c4.v44 : OeisA212496.b 44 = (-212835881696022979 : ℚ) / 856326196254765600 := by
  rw [OMA.A212496c4.s 43 44 rfl, OMA.A212496c4.v43, OMA.A212496c4.om44]; norm_num

theorem OMA.A212496c4.v45 : OeisA212496.b 45 = (-193806410668139299 : ℚ) / 856326196254765600 := by
  rw [OMA.A212496c4.s 44 45 rfl, OMA.A212496c4.v44, OMA.A212496c4.om45]; norm_num

theorem OMA.A212496c4.v46 : OeisA212496.b 46 = (-175190623793035699 : ℚ) / 856326196254765600 := by
  rw [OMA.A212496c4.s 45 46 rfl, OMA.A212496c4.v45, OMA.A212496c4.om46]; norm_num

theorem OMA.A212496c4.v47 : OeisA212496.b 47 = (-7377633122017912253 : ℚ) / 40247331223973983200 := by
  rw [OMA.A212496c4.s 46 47 rfl, OMA.A212496c4.v46, OMA.A212496c4.om47]; norm_num

theorem OMA.A212496c4.v48 : OeisA212496.b 48 = (-8216119189184036903 : ℚ) / 40247331223973983200 := by
  rw [OMA.A212496c4.s 47 48 rfl, OMA.A212496c4.v47, OMA.A212496c4.om48]; norm_num

theorem OMA.A212496c4.v49 : OeisA212496.b 49 = (-63262453070570255921 : ℚ) / 281731318567817882400 := by
  rw [OMA.A212496c4.s 48 49 rfl, OMA.A212496c4.v48, OMA.A212496c4.om49]; norm_num

theorem OMA.A212496c4.v50 : OeisA212496.b 50 = (-68897079441926613569 : ℚ) / 281731318567817882400 := by
  rw [OMA.A212496c4.s 49 50 rfl, OMA.A212496c4.v49, OMA.A212496c4.om50]; norm_num

theorem OMA.A212496c4.v51 : OeisA212496.b 51 = (-74421222943256375969 : ℚ) / 281731318567817882400 := by
  rw [OMA.A212496c4.s 50 51 rfl, OMA.A212496c4.v50, OMA.A212496c4.om51]; norm_num

theorem OMA.A212496c4.v52 : OeisA212496.b 52 = (-79839132915714412169 : ℚ) / 281731318567817882400 := by
  rw [OMA.A212496c4.s 51 52 rfl, OMA.A212496c4.v51, OMA.A212496c4.om52]; norm_num

theorem OMA.A212496c4.v53 : OeisA212496.b 53 = (-3949742725965045962557 : ℚ) / 14931759884094347767200 := by
  rw [OMA.A212496c4.s 52 53 rfl, OMA.A212496c4.v52, OMA.A212496c4.om53]; norm_num

theorem OMA.A212496c4.v54 : OeisA212496.b 54 = (-1224409551345790951919 : ℚ) / 4977253294698115922400 := by
  rw [OMA.A212496c4.s 53 54 rfl, OMA.A212496c4.v53, OMA.A212496c4.om54]; norm_num

theorem OMA.A212496c4.v55 : OeisA212496.b 55 = (-14463955723743323655589 : ℚ) / 54749786241679275146400 := by
  rw [OMA.A212496c4.s 54 55 rfl, OMA.A212496c4.v54, OMA.A212496c4.om55]; norm_num

theorem OMA.A212496c4.v56 : OeisA212496.b 56 = (-13486280969427622313689 : ℚ) / 54749786241679275146400 := by
  rw [OMA.A212496c4.s 55 56 rfl, OMA.A212496c4.v55, OMA.A212496c4.om56]; norm_num

theorem OMA.A212496c4.v57 : OeisA212496.b 57 = (-14446803535071118368889 : ℚ) / 54749786241679275146400 := by
  rw [OMA.A212496c4.s 56 57 rfl, OMA.A212496c4.v56, OMA.A212496c4.om57]; norm_num

theorem OMA.A212496c4.v58 : OeisA212496.b 58 = (-13502841703318027418089 : ℚ) / 54749786241679275146400 := by
  rw [OMA.A212496c4.s 57 58 rfl, OMA.A212496c4.v57, OMA.A212496c4.om58]; norm_num

theorem OMA.A212496c4.v59 : OeisA212496.b 59 = (-741917874254084342520851 : ℚ) / 3230237388259077233637600 := by
  rw [OMA.A212496c4.s 58 59 rfl, OMA.A212496c4.v58, OMA.A212496c4.om59]; norm_num

theorem OMA.A212496c4.v60 : OeisA212496.b 60 = (-688080584449766388626891 : ℚ) / 3230237388259077233637600 := by
  rw [OMA.A212496c4.s 59 60 rfl, OMA.A212496c4.v59, OMA.A212496c4.om60]; norm_num

theorem OMA.A212496c4.v61 : OeisA212496.b 61 = (-38742678263176672472602751 : ℚ) / 197044480683803711251893600 := by
  rw [OMA.A212496c4.s 60 61 rfl, OMA.A212496c4.v60, OMA.A212496c4.om61]; norm_num

theorem OMA.A212496c4.v62 : OeisA212496.b 62 = (-35564541477954031968539951 : ℚ) / 197044480683803711251893600 := by
  rw [OMA.A212496c4.s 61 62 rfl, OMA.A212496c4.v61, OMA.A212496c4.om62]; norm_num

theorem OMA.A212496c4.v63 : OeisA212496.b 63 = (-3604094589818871786183639 : ℚ) / 21893831187089301250210400 := by
  rw [OMA.A212496c4.s 62 63 rfl, OMA.A212496c4.v62, OMA.A212496c4.om63]; norm_num

theorem OMA.A212496c4.v64 : OeisA212496.b 64 = (-6524006955041202908298203 : ℚ) / 43787662374178602500420800 := by
  rw [OMA.A212496c4.s 63 64 rfl, OMA.A212496c4.v63, OMA.A212496c4.om64]; norm_num

theorem OMA.A212496c4.v65 : OeisA212496.b 65 = (-7197663299259335254458523 : ℚ) / 43787662374178602500420800 := by
  rw [OMA.A212496c4.s 64 65 rfl, OMA.A212496c4.v64, OMA.A212496c4.om65]; norm_num

theorem OMA.A212496c4.v66 : OeisA212496.b 66 = (-2143939835228490616920179 : ℚ) / 11942089738412346136478400 := by
  rw [OMA.A212496c4.s 65 66 rfl, OMA.A212496c4.v65, OMA.A212496c4.om66]; norm_num

theorem OMA.A212496c4.v67 : OeisA212496.b 67 = (-131701879221896525197173593 : ℚ) / 800120012473627191144052800 := by
  rw [OMA.A212496c4.s 66 67 rfl, OMA.A212496c4.v66, OMA.A212496c4.om67]; norm_num

theorem OMA.A212496c4.v68 : OeisA212496.b 68 = (-143468349993567513302233193 : ℚ) / 800120012473627191144052800 := by
  rw [OMA.A212496c4.s 67 68 rfl, OMA.A212496c4.v67, OMA.A212496c4.om68]; norm_num

theorem OMA.A212496c4.v69 : OeisA212496.b 69 = (-51688097401110075405788131 : ℚ) / 266706670824542397048017600 := by
  rw [OMA.A212496c4.s 68 69 rfl, OMA.A212496c4.v68, OMA.A212496c4.om69]; norm_num

theorem OMA.A212496c4.v70 : OeisA212496.b 70 = (-55498192698603538220759811 : ℚ) / 266706670824542397048017600 := by
  rw [OMA.A212496c4.s 69 70 rfl, OMA.A212496c4.v69, OMA.A212496c4.om70]; norm_num

theorem OMA.A212496c4.v71 : OeisA212496.b 71 = (-3673665010776308816625928981 : ℚ) / 18936173628542510190409249600 := by
  rw [OMA.A212496c4.s 70 71 rfl, OMA.A212496c4.v70, OMA.A212496c4.om71]; norm_num

theorem OMA.A212496c4.v72 : OeisA212496.b 72 = (-35430006800554593123434517029 : ℚ) / 170425562656882591713683246400 := by
  rw [OMA.A212496c4.s 71 72 rfl, OMA.A212496c4.v71, OMA.A212496c4.om72]; norm_num

theorem OMA.A212496c4.v73 : OeisA212496.b 73 = (-2415964933783602706297036496717 : ℚ) / 12441066073952429195098876987200 := by
  rw [OMA.A212496c4.s 72 73 rfl, OMA.A212496c4.v72, OMA.A212496c4.om73]; norm_num

theorem OMA.A212496c4.v74 : OeisA212496.b 74 = (-2247842419270732041498403023917 : ℚ) / 12441066073952429195098876987200 := by
  rw [OMA.A212496c4.s 73 74 rfl, OMA.A212496c4.v73, OMA.A212496c4.om74]; norm_num

theorem OMA.A212496c4.v75 : OeisA212496.b 75 = (-2081961538284699652230417997421 : ℚ) / 12441066073952429195098876987200 := by
  rw [OMA.A212496c4.s 74 75 rfl, OMA.A212496c4.v74, OMA.A212496c4.om75]; norm_num

theorem OMA.A212496c4.v76 : OeisA212496.b 76 = (-2245659776099863194271192694621 : ℚ) / 12441066073952429195098876987200 := by
  rw [OMA.A212496c4.s 75 76 rfl, OMA.A212496c4.v75, OMA.A212496c4.om76]; norm_num

theorem OMA.A212496c4.v77 : OeisA212496.b 77 = (-26479552690520270736282959210431 : ℚ) / 136851726813476721146087646859200 := by
  rw [OMA.A212496c4.s 76 77 rfl, OMA.A212496c4.v76, OMA.A212496c4.om77]; norm_num

theorem OMA.A212496c4.v78 : OeisA212496.b 78 = (-28234062008641767161232800836831 : ℚ) / 136851726813476721146087646859200 := by
  rw [OMA.A212496c4.s 77 78 rfl, OMA.A212496c4.v77, OMA.A212496c4.om78]; norm_num

theorem OMA.A212496c4.v79 : OeisA212496.b 79 = (-2093639171869222884591303619250449 : ℚ) / 10811286418264660970540924101876800 := by
  rw [OMA.A212496c4.s 78 79 rfl, OMA.A212496c4.v78, OMA.A212496c4.om79]; norm_num

theorem OMA.A212496c4.v80 : OeisA212496.b 80 = (-2228780252097531146723065170523909 : ℚ) / 10811286418264660970540924101876800 := by
  rw [OMA.A212496c4.s 79 80 rfl, OMA.A212496c4.v79, OMA.A212496c4.om80]; norm_num

theorem OMA.solution : OMA.R_OeisA212496_conjecture_4_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · rw [OMA.A212496c4.v1]; norm_num
  · rw [OMA.A212496c4.v2]; norm_num
  · rw [OMA.A212496c4.v3]; norm_num
  · rw [OMA.A212496c4.v4]; norm_num
  · rw [OMA.A212496c4.v5]; norm_num
  · rw [OMA.A212496c4.v6]; norm_num
  · rw [OMA.A212496c4.v7]; norm_num
  · rw [OMA.A212496c4.v8]; norm_num
  · rw [OMA.A212496c4.v9]; norm_num
  · rw [OMA.A212496c4.v10]; norm_num
  · rw [OMA.A212496c4.v11]; norm_num
  · rw [OMA.A212496c4.v12]; norm_num
  · rw [OMA.A212496c4.v13]; norm_num
  · rw [OMA.A212496c4.v14]; norm_num
  · rw [OMA.A212496c4.v15]; norm_num
  · rw [OMA.A212496c4.v16]; norm_num
  · rw [OMA.A212496c4.v17]; norm_num
  · rw [OMA.A212496c4.v18]; norm_num
  · rw [OMA.A212496c4.v19]; norm_num
  · rw [OMA.A212496c4.v20]; norm_num
  · rw [OMA.A212496c4.v21]; norm_num
  · rw [OMA.A212496c4.v22]; norm_num
  · rw [OMA.A212496c4.v23]; norm_num
  · rw [OMA.A212496c4.v24]; norm_num
  · rw [OMA.A212496c4.v25]; norm_num
  · rw [OMA.A212496c4.v26]; norm_num
  · rw [OMA.A212496c4.v27]; norm_num
  · rw [OMA.A212496c4.v28]; norm_num
  · rw [OMA.A212496c4.v29]; norm_num
  · rw [OMA.A212496c4.v30]; norm_num
  · rw [OMA.A212496c4.v31]; norm_num
  · rw [OMA.A212496c4.v32]; norm_num
  · rw [OMA.A212496c4.v33]; norm_num
  · rw [OMA.A212496c4.v34]; norm_num
  · rw [OMA.A212496c4.v35]; norm_num
  · rw [OMA.A212496c4.v36]; norm_num
  · rw [OMA.A212496c4.v37]; norm_num
  · rw [OMA.A212496c4.v38]; norm_num
  · rw [OMA.A212496c4.v39]; norm_num
  · rw [OMA.A212496c4.v40]; norm_num
  · rw [OMA.A212496c4.v41]; norm_num
  · rw [OMA.A212496c4.v42]; norm_num
  · rw [OMA.A212496c4.v43]; norm_num
  · rw [OMA.A212496c4.v44]; norm_num
  · rw [OMA.A212496c4.v45]; norm_num
  · rw [OMA.A212496c4.v46]; norm_num
  · rw [OMA.A212496c4.v47]; norm_num
  · rw [OMA.A212496c4.v48]; norm_num
  · rw [OMA.A212496c4.v49]; norm_num
  · rw [OMA.A212496c4.v50]; norm_num
  · rw [OMA.A212496c4.v51]; norm_num
  · rw [OMA.A212496c4.v52]; norm_num
  · rw [OMA.A212496c4.v53]; norm_num
  · rw [OMA.A212496c4.v54]; norm_num
  · rw [OMA.A212496c4.v55]; norm_num
  · rw [OMA.A212496c4.v56]; norm_num
  · rw [OMA.A212496c4.v57]; norm_num
  · rw [OMA.A212496c4.v58]; norm_num
  · rw [OMA.A212496c4.v59]; norm_num
  · rw [OMA.A212496c4.v60]; norm_num
  · rw [OMA.A212496c4.v61]; norm_num
  · rw [OMA.A212496c4.v62]; norm_num
  · rw [OMA.A212496c4.v63]; norm_num
  · rw [OMA.A212496c4.v64]; norm_num
  · rw [OMA.A212496c4.v65]; norm_num
  · rw [OMA.A212496c4.v66]; norm_num
  · rw [OMA.A212496c4.v67]; norm_num
  · rw [OMA.A212496c4.v68]; norm_num
  · rw [OMA.A212496c4.v69]; norm_num
  · rw [OMA.A212496c4.v70]; norm_num
  · rw [OMA.A212496c4.v71]; norm_num
  · rw [OMA.A212496c4.v72]; norm_num
  · rw [OMA.A212496c4.v73]; norm_num
  · rw [OMA.A212496c4.v74]; norm_num
  · rw [OMA.A212496c4.v75]; norm_num
  · rw [OMA.A212496c4.v76]; norm_num
  · rw [OMA.A212496c4.v77]; norm_num
  · rw [OMA.A212496c4.v78]; norm_num
  · rw [OMA.A212496c4.v79]; norm_num
  · rw [OMA.A212496c4.v80]; norm_num

