import OMAReductions.R_OeisA212496_conjecture_1_R1

-- Step OeisA212496.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA212496.conjecture_1.R1
-- Credit: @dogaozden

open scoped ArithmeticFunction.Omega

theorem OMA.A212496c1.s (k m : ℕ) (hm : m = k + 1) : OeisA212496.a m = OeisA212496.a k +
    (if (m + Ω m) % 2 = 0 then 1 else -1) := by
  subst hm; unfold OeisA212496.a; rw [Finset.sum_Icc_succ_top (by omega)]

theorem OMA.A212496c1.v0 : OeisA212496.a 0 = 0 := by simp [OeisA212496.a]

theorem OMA.A212496c1.om2 : Ω 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om3 : Ω 3 = 1 := by
  rw [show (3 : ℕ) = 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om4 : Ω 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om5 : Ω 5 = 1 := by
  rw [show (5 : ℕ) = 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om6 : Ω 6 = 2 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om7 : Ω 7 = 1 := by
  rw [show (7 : ℕ) = 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om8 : Ω 8 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om9 : Ω 9 = 2 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om10 : Ω 10 = 2 := by
  rw [show (10 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om11 : Ω 11 = 1 := by
  rw [show (11 : ℕ) = 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om12 : Ω 12 = 3 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om13 : Ω 13 = 1 := by
  rw [show (13 : ℕ) = 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om14 : Ω 14 = 2 := by
  rw [show (14 : ℕ) = 2 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om15 : Ω 15 = 2 := by
  rw [show (15 : ℕ) = 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om16 : Ω 16 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om17 : Ω 17 = 1 := by
  rw [show (17 : ℕ) = 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om18 : Ω 18 = 3 := by
  rw [show (18 : ℕ) = 2 ^ 1 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om19 : Ω 19 = 1 := by
  rw [show (19 : ℕ) = 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om20 : Ω 20 = 3 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om21 : Ω 21 = 2 := by
  rw [show (21 : ℕ) = 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om22 : Ω 22 = 2 := by
  rw [show (22 : ℕ) = 2 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om23 : Ω 23 = 1 := by
  rw [show (23 : ℕ) = 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om24 : Ω 24 = 4 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om25 : Ω 25 = 2 := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om26 : Ω 26 = 2 := by
  rw [show (26 : ℕ) = 2 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om27 : Ω 27 = 3 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om28 : Ω 28 = 3 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om29 : Ω 29 = 1 := by
  rw [show (29 : ℕ) = 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om30 : Ω 30 = 3 := by
  rw [show (30 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om31 : Ω 31 = 1 := by
  rw [show (31 : ℕ) = 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om32 : Ω 32 = 5 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om33 : Ω 33 = 2 := by
  rw [show (33 : ℕ) = 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om34 : Ω 34 = 2 := by
  rw [show (34 : ℕ) = 2 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om35 : Ω 35 = 2 := by
  rw [show (35 : ℕ) = 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om36 : Ω 36 = 4 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om37 : Ω 37 = 1 := by
  rw [show (37 : ℕ) = 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om38 : Ω 38 = 2 := by
  rw [show (38 : ℕ) = 2 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om39 : Ω 39 = 2 := by
  rw [show (39 : ℕ) = 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om40 : Ω 40 = 4 := by
  rw [show (40 : ℕ) = 2 ^ 3 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om41 : Ω 41 = 1 := by
  rw [show (41 : ℕ) = 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om42 : Ω 42 = 3 := by
  rw [show (42 : ℕ) = 2 ^ 1 * 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om43 : Ω 43 = 1 := by
  rw [show (43 : ℕ) = 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om44 : Ω 44 = 3 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om45 : Ω 45 = 3 := by
  rw [show (45 : ℕ) = 3 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om46 : Ω 46 = 2 := by
  rw [show (46 : ℕ) = 2 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om47 : Ω 47 = 1 := by
  rw [show (47 : ℕ) = 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om48 : Ω 48 = 5 := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om49 : Ω 49 = 2 := by
  rw [show (49 : ℕ) = 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om50 : Ω 50 = 3 := by
  rw [show (50 : ℕ) = 2 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om51 : Ω 51 = 2 := by
  rw [show (51 : ℕ) = 3 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om52 : Ω 52 = 3 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om53 : Ω 53 = 1 := by
  rw [show (53 : ℕ) = 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om54 : Ω 54 = 4 := by
  rw [show (54 : ℕ) = 2 ^ 1 * 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om55 : Ω 55 = 2 := by
  rw [show (55 : ℕ) = 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om56 : Ω 56 = 4 := by
  rw [show (56 : ℕ) = 2 ^ 3 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om57 : Ω 57 = 2 := by
  rw [show (57 : ℕ) = 3 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om58 : Ω 58 = 2 := by
  rw [show (58 : ℕ) = 2 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om59 : Ω 59 = 1 := by
  rw [show (59 : ℕ) = 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om60 : Ω 60 = 4 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om61 : Ω 61 = 1 := by
  rw [show (61 : ℕ) = 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om62 : Ω 62 = 2 := by
  rw [show (62 : ℕ) = 2 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om63 : Ω 63 = 3 := by
  rw [show (63 : ℕ) = 3 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om64 : Ω 64 = 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om65 : Ω 65 = 2 := by
  rw [show (65 : ℕ) = 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om66 : Ω 66 = 3 := by
  rw [show (66 : ℕ) = 2 ^ 1 * 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om67 : Ω 67 = 1 := by
  rw [show (67 : ℕ) = 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om68 : Ω 68 = 3 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om69 : Ω 69 = 2 := by
  rw [show (69 : ℕ) = 3 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om70 : Ω 70 = 3 := by
  rw [show (70 : ℕ) = 2 ^ 1 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om71 : Ω 71 = 1 := by
  rw [show (71 : ℕ) = 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om72 : Ω 72 = 5 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om73 : Ω 73 = 1 := by
  rw [show (73 : ℕ) = 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om74 : Ω 74 = 2 := by
  rw [show (74 : ℕ) = 2 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om75 : Ω 75 = 3 := by
  rw [show (75 : ℕ) = 3 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om76 : Ω 76 = 3 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om77 : Ω 77 = 2 := by
  rw [show (77 : ℕ) = 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om78 : Ω 78 = 3 := by
  rw [show (78 : ℕ) = 2 ^ 1 * 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om79 : Ω 79 = 1 := by
  rw [show (79 : ℕ) = 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om80 : Ω 80 = 5 := by
  rw [show (80 : ℕ) = 2 ^ 4 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c1.om1 : Ω 1 = 0 := by simp

theorem OMA.A212496c1.v1 : OeisA212496.a 1 = -1 := by
  rw [OMA.A212496c1.s 0 1 rfl, OMA.A212496c1.v0, OMA.A212496c1.om1]; norm_num

theorem OMA.A212496c1.v2 : OeisA212496.a 2 = -2 := by
  rw [OMA.A212496c1.s 1 2 rfl, OMA.A212496c1.v1, OMA.A212496c1.om2]; norm_num

theorem OMA.A212496c1.v3 : OeisA212496.a 3 = -1 := by
  rw [OMA.A212496c1.s 2 3 rfl, OMA.A212496c1.v2, OMA.A212496c1.om3]; norm_num

theorem OMA.A212496c1.v4 : OeisA212496.a 4 = 0 := by
  rw [OMA.A212496c1.s 3 4 rfl, OMA.A212496c1.v3, OMA.A212496c1.om4]; norm_num

theorem OMA.A212496c1.v5 : OeisA212496.a 5 = 1 := by
  rw [OMA.A212496c1.s 4 5 rfl, OMA.A212496c1.v4, OMA.A212496c1.om5]; norm_num

theorem OMA.A212496c1.v6 : OeisA212496.a 6 = 2 := by
  rw [OMA.A212496c1.s 5 6 rfl, OMA.A212496c1.v5, OMA.A212496c1.om6]; norm_num

theorem OMA.A212496c1.v7 : OeisA212496.a 7 = 3 := by
  rw [OMA.A212496c1.s 6 7 rfl, OMA.A212496c1.v6, OMA.A212496c1.om7]; norm_num

theorem OMA.A212496c1.v8 : OeisA212496.a 8 = 2 := by
  rw [OMA.A212496c1.s 7 8 rfl, OMA.A212496c1.v7, OMA.A212496c1.om8]; norm_num

theorem OMA.A212496c1.v9 : OeisA212496.a 9 = 1 := by
  rw [OMA.A212496c1.s 8 9 rfl, OMA.A212496c1.v8, OMA.A212496c1.om9]; norm_num

theorem OMA.A212496c1.v10 : OeisA212496.a 10 = 2 := by
  rw [OMA.A212496c1.s 9 10 rfl, OMA.A212496c1.v9, OMA.A212496c1.om10]; norm_num

theorem OMA.A212496c1.v11 : OeisA212496.a 11 = 3 := by
  rw [OMA.A212496c1.s 10 11 rfl, OMA.A212496c1.v10, OMA.A212496c1.om11]; norm_num

theorem OMA.A212496c1.v12 : OeisA212496.a 12 = 2 := by
  rw [OMA.A212496c1.s 11 12 rfl, OMA.A212496c1.v11, OMA.A212496c1.om12]; norm_num

theorem OMA.A212496c1.v13 : OeisA212496.a 13 = 3 := by
  rw [OMA.A212496c1.s 12 13 rfl, OMA.A212496c1.v12, OMA.A212496c1.om13]; norm_num

theorem OMA.A212496c1.v14 : OeisA212496.a 14 = 4 := by
  rw [OMA.A212496c1.s 13 14 rfl, OMA.A212496c1.v13, OMA.A212496c1.om14]; norm_num

theorem OMA.A212496c1.v15 : OeisA212496.a 15 = 3 := by
  rw [OMA.A212496c1.s 14 15 rfl, OMA.A212496c1.v14, OMA.A212496c1.om15]; norm_num

theorem OMA.A212496c1.v16 : OeisA212496.a 16 = 4 := by
  rw [OMA.A212496c1.s 15 16 rfl, OMA.A212496c1.v15, OMA.A212496c1.om16]; norm_num

theorem OMA.A212496c1.v17 : OeisA212496.a 17 = 5 := by
  rw [OMA.A212496c1.s 16 17 rfl, OMA.A212496c1.v16, OMA.A212496c1.om17]; norm_num

theorem OMA.A212496c1.v18 : OeisA212496.a 18 = 4 := by
  rw [OMA.A212496c1.s 17 18 rfl, OMA.A212496c1.v17, OMA.A212496c1.om18]; norm_num

theorem OMA.A212496c1.v19 : OeisA212496.a 19 = 5 := by
  rw [OMA.A212496c1.s 18 19 rfl, OMA.A212496c1.v18, OMA.A212496c1.om19]; norm_num

theorem OMA.A212496c1.v20 : OeisA212496.a 20 = 4 := by
  rw [OMA.A212496c1.s 19 20 rfl, OMA.A212496c1.v19, OMA.A212496c1.om20]; norm_num

theorem OMA.A212496c1.v21 : OeisA212496.a 21 = 3 := by
  rw [OMA.A212496c1.s 20 21 rfl, OMA.A212496c1.v20, OMA.A212496c1.om21]; norm_num

theorem OMA.A212496c1.v22 : OeisA212496.a 22 = 4 := by
  rw [OMA.A212496c1.s 21 22 rfl, OMA.A212496c1.v21, OMA.A212496c1.om22]; norm_num

theorem OMA.A212496c1.v23 : OeisA212496.a 23 = 5 := by
  rw [OMA.A212496c1.s 22 23 rfl, OMA.A212496c1.v22, OMA.A212496c1.om23]; norm_num

theorem OMA.A212496c1.v24 : OeisA212496.a 24 = 6 := by
  rw [OMA.A212496c1.s 23 24 rfl, OMA.A212496c1.v23, OMA.A212496c1.om24]; norm_num

theorem OMA.A212496c1.v25 : OeisA212496.a 25 = 5 := by
  rw [OMA.A212496c1.s 24 25 rfl, OMA.A212496c1.v24, OMA.A212496c1.om25]; norm_num

theorem OMA.A212496c1.v26 : OeisA212496.a 26 = 6 := by
  rw [OMA.A212496c1.s 25 26 rfl, OMA.A212496c1.v25, OMA.A212496c1.om26]; norm_num

theorem OMA.A212496c1.v27 : OeisA212496.a 27 = 7 := by
  rw [OMA.A212496c1.s 26 27 rfl, OMA.A212496c1.v26, OMA.A212496c1.om27]; norm_num

theorem OMA.A212496c1.v28 : OeisA212496.a 28 = 6 := by
  rw [OMA.A212496c1.s 27 28 rfl, OMA.A212496c1.v27, OMA.A212496c1.om28]; norm_num

theorem OMA.A212496c1.v29 : OeisA212496.a 29 = 7 := by
  rw [OMA.A212496c1.s 28 29 rfl, OMA.A212496c1.v28, OMA.A212496c1.om29]; norm_num

theorem OMA.A212496c1.v30 : OeisA212496.a 30 = 6 := by
  rw [OMA.A212496c1.s 29 30 rfl, OMA.A212496c1.v29, OMA.A212496c1.om30]; norm_num

theorem OMA.A212496c1.v31 : OeisA212496.a 31 = 7 := by
  rw [OMA.A212496c1.s 30 31 rfl, OMA.A212496c1.v30, OMA.A212496c1.om31]; norm_num

theorem OMA.A212496c1.v32 : OeisA212496.a 32 = 6 := by
  rw [OMA.A212496c1.s 31 32 rfl, OMA.A212496c1.v31, OMA.A212496c1.om32]; norm_num

theorem OMA.A212496c1.v33 : OeisA212496.a 33 = 5 := by
  rw [OMA.A212496c1.s 32 33 rfl, OMA.A212496c1.v32, OMA.A212496c1.om33]; norm_num

theorem OMA.A212496c1.v34 : OeisA212496.a 34 = 6 := by
  rw [OMA.A212496c1.s 33 34 rfl, OMA.A212496c1.v33, OMA.A212496c1.om34]; norm_num

theorem OMA.A212496c1.v35 : OeisA212496.a 35 = 5 := by
  rw [OMA.A212496c1.s 34 35 rfl, OMA.A212496c1.v34, OMA.A212496c1.om35]; norm_num

theorem OMA.A212496c1.v36 : OeisA212496.a 36 = 6 := by
  rw [OMA.A212496c1.s 35 36 rfl, OMA.A212496c1.v35, OMA.A212496c1.om36]; norm_num

theorem OMA.A212496c1.v37 : OeisA212496.a 37 = 7 := by
  rw [OMA.A212496c1.s 36 37 rfl, OMA.A212496c1.v36, OMA.A212496c1.om37]; norm_num

theorem OMA.A212496c1.v38 : OeisA212496.a 38 = 8 := by
  rw [OMA.A212496c1.s 37 38 rfl, OMA.A212496c1.v37, OMA.A212496c1.om38]; norm_num

theorem OMA.A212496c1.v39 : OeisA212496.a 39 = 7 := by
  rw [OMA.A212496c1.s 38 39 rfl, OMA.A212496c1.v38, OMA.A212496c1.om39]; norm_num

theorem OMA.A212496c1.v40 : OeisA212496.a 40 = 8 := by
  rw [OMA.A212496c1.s 39 40 rfl, OMA.A212496c1.v39, OMA.A212496c1.om40]; norm_num

theorem OMA.A212496c1.v41 : OeisA212496.a 41 = 9 := by
  rw [OMA.A212496c1.s 40 41 rfl, OMA.A212496c1.v40, OMA.A212496c1.om41]; norm_num

theorem OMA.A212496c1.v42 : OeisA212496.a 42 = 8 := by
  rw [OMA.A212496c1.s 41 42 rfl, OMA.A212496c1.v41, OMA.A212496c1.om42]; norm_num

theorem OMA.A212496c1.v43 : OeisA212496.a 43 = 9 := by
  rw [OMA.A212496c1.s 42 43 rfl, OMA.A212496c1.v42, OMA.A212496c1.om43]; norm_num

theorem OMA.A212496c1.v44 : OeisA212496.a 44 = 8 := by
  rw [OMA.A212496c1.s 43 44 rfl, OMA.A212496c1.v43, OMA.A212496c1.om44]; norm_num

theorem OMA.A212496c1.v45 : OeisA212496.a 45 = 9 := by
  rw [OMA.A212496c1.s 44 45 rfl, OMA.A212496c1.v44, OMA.A212496c1.om45]; norm_num

theorem OMA.A212496c1.v46 : OeisA212496.a 46 = 10 := by
  rw [OMA.A212496c1.s 45 46 rfl, OMA.A212496c1.v45, OMA.A212496c1.om46]; norm_num

theorem OMA.A212496c1.v47 : OeisA212496.a 47 = 11 := by
  rw [OMA.A212496c1.s 46 47 rfl, OMA.A212496c1.v46, OMA.A212496c1.om47]; norm_num

theorem OMA.A212496c1.v48 : OeisA212496.a 48 = 10 := by
  rw [OMA.A212496c1.s 47 48 rfl, OMA.A212496c1.v47, OMA.A212496c1.om48]; norm_num

theorem OMA.A212496c1.v49 : OeisA212496.a 49 = 9 := by
  rw [OMA.A212496c1.s 48 49 rfl, OMA.A212496c1.v48, OMA.A212496c1.om49]; norm_num

theorem OMA.A212496c1.v50 : OeisA212496.a 50 = 8 := by
  rw [OMA.A212496c1.s 49 50 rfl, OMA.A212496c1.v49, OMA.A212496c1.om50]; norm_num

theorem OMA.A212496c1.v51 : OeisA212496.a 51 = 7 := by
  rw [OMA.A212496c1.s 50 51 rfl, OMA.A212496c1.v50, OMA.A212496c1.om51]; norm_num

theorem OMA.A212496c1.v52 : OeisA212496.a 52 = 6 := by
  rw [OMA.A212496c1.s 51 52 rfl, OMA.A212496c1.v51, OMA.A212496c1.om52]; norm_num

theorem OMA.A212496c1.v53 : OeisA212496.a 53 = 7 := by
  rw [OMA.A212496c1.s 52 53 rfl, OMA.A212496c1.v52, OMA.A212496c1.om53]; norm_num

theorem OMA.A212496c1.v54 : OeisA212496.a 54 = 8 := by
  rw [OMA.A212496c1.s 53 54 rfl, OMA.A212496c1.v53, OMA.A212496c1.om54]; norm_num

theorem OMA.A212496c1.v55 : OeisA212496.a 55 = 7 := by
  rw [OMA.A212496c1.s 54 55 rfl, OMA.A212496c1.v54, OMA.A212496c1.om55]; norm_num

theorem OMA.A212496c1.v56 : OeisA212496.a 56 = 8 := by
  rw [OMA.A212496c1.s 55 56 rfl, OMA.A212496c1.v55, OMA.A212496c1.om56]; norm_num

theorem OMA.A212496c1.v57 : OeisA212496.a 57 = 7 := by
  rw [OMA.A212496c1.s 56 57 rfl, OMA.A212496c1.v56, OMA.A212496c1.om57]; norm_num

theorem OMA.A212496c1.v58 : OeisA212496.a 58 = 8 := by
  rw [OMA.A212496c1.s 57 58 rfl, OMA.A212496c1.v57, OMA.A212496c1.om58]; norm_num

theorem OMA.A212496c1.v59 : OeisA212496.a 59 = 9 := by
  rw [OMA.A212496c1.s 58 59 rfl, OMA.A212496c1.v58, OMA.A212496c1.om59]; norm_num

theorem OMA.A212496c1.v60 : OeisA212496.a 60 = 10 := by
  rw [OMA.A212496c1.s 59 60 rfl, OMA.A212496c1.v59, OMA.A212496c1.om60]; norm_num

theorem OMA.A212496c1.v61 : OeisA212496.a 61 = 11 := by
  rw [OMA.A212496c1.s 60 61 rfl, OMA.A212496c1.v60, OMA.A212496c1.om61]; norm_num

theorem OMA.A212496c1.v62 : OeisA212496.a 62 = 12 := by
  rw [OMA.A212496c1.s 61 62 rfl, OMA.A212496c1.v61, OMA.A212496c1.om62]; norm_num

theorem OMA.A212496c1.v63 : OeisA212496.a 63 = 13 := by
  rw [OMA.A212496c1.s 62 63 rfl, OMA.A212496c1.v62, OMA.A212496c1.om63]; norm_num

theorem OMA.A212496c1.v64 : OeisA212496.a 64 = 14 := by
  rw [OMA.A212496c1.s 63 64 rfl, OMA.A212496c1.v63, OMA.A212496c1.om64]; norm_num

theorem OMA.A212496c1.v65 : OeisA212496.a 65 = 13 := by
  rw [OMA.A212496c1.s 64 65 rfl, OMA.A212496c1.v64, OMA.A212496c1.om65]; norm_num

theorem OMA.A212496c1.v66 : OeisA212496.a 66 = 12 := by
  rw [OMA.A212496c1.s 65 66 rfl, OMA.A212496c1.v65, OMA.A212496c1.om66]; norm_num

theorem OMA.A212496c1.v67 : OeisA212496.a 67 = 13 := by
  rw [OMA.A212496c1.s 66 67 rfl, OMA.A212496c1.v66, OMA.A212496c1.om67]; norm_num

theorem OMA.A212496c1.v68 : OeisA212496.a 68 = 12 := by
  rw [OMA.A212496c1.s 67 68 rfl, OMA.A212496c1.v67, OMA.A212496c1.om68]; norm_num

theorem OMA.A212496c1.v69 : OeisA212496.a 69 = 11 := by
  rw [OMA.A212496c1.s 68 69 rfl, OMA.A212496c1.v68, OMA.A212496c1.om69]; norm_num

theorem OMA.A212496c1.v70 : OeisA212496.a 70 = 10 := by
  rw [OMA.A212496c1.s 69 70 rfl, OMA.A212496c1.v69, OMA.A212496c1.om70]; norm_num

theorem OMA.A212496c1.v71 : OeisA212496.a 71 = 11 := by
  rw [OMA.A212496c1.s 70 71 rfl, OMA.A212496c1.v70, OMA.A212496c1.om71]; norm_num

theorem OMA.A212496c1.v72 : OeisA212496.a 72 = 10 := by
  rw [OMA.A212496c1.s 71 72 rfl, OMA.A212496c1.v71, OMA.A212496c1.om72]; norm_num

theorem OMA.A212496c1.v73 : OeisA212496.a 73 = 11 := by
  rw [OMA.A212496c1.s 72 73 rfl, OMA.A212496c1.v72, OMA.A212496c1.om73]; norm_num

theorem OMA.A212496c1.v74 : OeisA212496.a 74 = 12 := by
  rw [OMA.A212496c1.s 73 74 rfl, OMA.A212496c1.v73, OMA.A212496c1.om74]; norm_num

theorem OMA.A212496c1.v75 : OeisA212496.a 75 = 13 := by
  rw [OMA.A212496c1.s 74 75 rfl, OMA.A212496c1.v74, OMA.A212496c1.om75]; norm_num

theorem OMA.A212496c1.v76 : OeisA212496.a 76 = 12 := by
  rw [OMA.A212496c1.s 75 76 rfl, OMA.A212496c1.v75, OMA.A212496c1.om76]; norm_num

theorem OMA.A212496c1.v77 : OeisA212496.a 77 = 11 := by
  rw [OMA.A212496c1.s 76 77 rfl, OMA.A212496c1.v76, OMA.A212496c1.om77]; norm_num

theorem OMA.A212496c1.v78 : OeisA212496.a 78 = 10 := by
  rw [OMA.A212496c1.s 77 78 rfl, OMA.A212496c1.v77, OMA.A212496c1.om78]; norm_num

theorem OMA.A212496c1.v79 : OeisA212496.a 79 = 11 := by
  rw [OMA.A212496c1.s 78 79 rfl, OMA.A212496c1.v78, OMA.A212496c1.om79]; norm_num

theorem OMA.A212496c1.v80 : OeisA212496.a 80 = 10 := by
  rw [OMA.A212496c1.s 79 80 rfl, OMA.A212496c1.v79, OMA.A212496c1.om80]; norm_num

theorem OMA.solution : OMA.R_OeisA212496_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · rw [OMA.A212496c1.v5]; norm_num
  · rw [OMA.A212496c1.v6]; norm_num
  · rw [OMA.A212496c1.v7]; norm_num
  · rw [OMA.A212496c1.v8]; norm_num
  · rw [OMA.A212496c1.v9]; norm_num
  · rw [OMA.A212496c1.v10]; norm_num
  · rw [OMA.A212496c1.v11]; norm_num
  · rw [OMA.A212496c1.v12]; norm_num
  · rw [OMA.A212496c1.v13]; norm_num
  · rw [OMA.A212496c1.v14]; norm_num
  · rw [OMA.A212496c1.v15]; norm_num
  · rw [OMA.A212496c1.v16]; norm_num
  · rw [OMA.A212496c1.v17]; norm_num
  · rw [OMA.A212496c1.v18]; norm_num
  · rw [OMA.A212496c1.v19]; norm_num
  · rw [OMA.A212496c1.v20]; norm_num
  · rw [OMA.A212496c1.v21]; norm_num
  · rw [OMA.A212496c1.v22]; norm_num
  · rw [OMA.A212496c1.v23]; norm_num
  · rw [OMA.A212496c1.v24]; norm_num
  · rw [OMA.A212496c1.v25]; norm_num
  · rw [OMA.A212496c1.v26]; norm_num
  · rw [OMA.A212496c1.v27]; norm_num
  · rw [OMA.A212496c1.v28]; norm_num
  · rw [OMA.A212496c1.v29]; norm_num
  · rw [OMA.A212496c1.v30]; norm_num
  · rw [OMA.A212496c1.v31]; norm_num
  · rw [OMA.A212496c1.v32]; norm_num
  · rw [OMA.A212496c1.v33]; norm_num
  · rw [OMA.A212496c1.v34]; norm_num
  · rw [OMA.A212496c1.v35]; norm_num
  · rw [OMA.A212496c1.v36]; norm_num
  · rw [OMA.A212496c1.v37]; norm_num
  · rw [OMA.A212496c1.v38]; norm_num
  · rw [OMA.A212496c1.v39]; norm_num
  · rw [OMA.A212496c1.v40]; norm_num
  · rw [OMA.A212496c1.v41]; norm_num
  · rw [OMA.A212496c1.v42]; norm_num
  · rw [OMA.A212496c1.v43]; norm_num
  · rw [OMA.A212496c1.v44]; norm_num
  · rw [OMA.A212496c1.v45]; norm_num
  · rw [OMA.A212496c1.v46]; norm_num
  · rw [OMA.A212496c1.v47]; norm_num
  · rw [OMA.A212496c1.v48]; norm_num
  · rw [OMA.A212496c1.v49]; norm_num
  · rw [OMA.A212496c1.v50]; norm_num
  · rw [OMA.A212496c1.v51]; norm_num
  · rw [OMA.A212496c1.v52]; norm_num
  · rw [OMA.A212496c1.v53]; norm_num
  · rw [OMA.A212496c1.v54]; norm_num
  · rw [OMA.A212496c1.v55]; norm_num
  · rw [OMA.A212496c1.v56]; norm_num
  · rw [OMA.A212496c1.v57]; norm_num
  · rw [OMA.A212496c1.v58]; norm_num
  · rw [OMA.A212496c1.v59]; norm_num
  · rw [OMA.A212496c1.v60]; norm_num
  · rw [OMA.A212496c1.v61]; norm_num
  · rw [OMA.A212496c1.v62]; norm_num
  · rw [OMA.A212496c1.v63]; norm_num
  · rw [OMA.A212496c1.v64]; norm_num
  · rw [OMA.A212496c1.v65]; norm_num
  · rw [OMA.A212496c1.v66]; norm_num
  · rw [OMA.A212496c1.v67]; norm_num
  · rw [OMA.A212496c1.v68]; norm_num
  · rw [OMA.A212496c1.v69]; norm_num
  · rw [OMA.A212496c1.v70]; norm_num
  · rw [OMA.A212496c1.v71]; norm_num
  · rw [OMA.A212496c1.v72]; norm_num
  · rw [OMA.A212496c1.v73]; norm_num
  · rw [OMA.A212496c1.v74]; norm_num
  · rw [OMA.A212496c1.v75]; norm_num
  · rw [OMA.A212496c1.v76]; norm_num
  · rw [OMA.A212496c1.v77]; norm_num
  · rw [OMA.A212496c1.v78]; norm_num
  · rw [OMA.A212496c1.v79]; norm_num
  · rw [OMA.A212496c1.v80]; norm_num

