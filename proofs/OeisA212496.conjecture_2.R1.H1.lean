import OMAReductions.R_OeisA212496_conjecture_2_R1

-- Step OeisA212496.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA212496.conjecture_2.R1
-- Credit: @dogaozden

open scoped ArithmeticFunction.Omega

theorem OMA.A212496c2.s (k m : ℕ) (hm : m = k + 1) : OeisA212496.a m = OeisA212496.a k +
    (if (m + Ω m) % 2 = 0 then 1 else -1) := by
  subst hm; unfold OeisA212496.a; rw [Finset.sum_Icc_succ_top (by omega)]

theorem OMA.A212496c2.v0 : OeisA212496.a 0 = 0 := by simp [OeisA212496.a]

theorem OMA.A212496c2.om2 : Ω 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om3 : Ω 3 = 1 := by
  rw [show (3 : ℕ) = 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om4 : Ω 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om5 : Ω 5 = 1 := by
  rw [show (5 : ℕ) = 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om6 : Ω 6 = 2 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om7 : Ω 7 = 1 := by
  rw [show (7 : ℕ) = 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om8 : Ω 8 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om9 : Ω 9 = 2 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om10 : Ω 10 = 2 := by
  rw [show (10 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om11 : Ω 11 = 1 := by
  rw [show (11 : ℕ) = 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om12 : Ω 12 = 3 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om13 : Ω 13 = 1 := by
  rw [show (13 : ℕ) = 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om14 : Ω 14 = 2 := by
  rw [show (14 : ℕ) = 2 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om15 : Ω 15 = 2 := by
  rw [show (15 : ℕ) = 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om16 : Ω 16 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om17 : Ω 17 = 1 := by
  rw [show (17 : ℕ) = 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om18 : Ω 18 = 3 := by
  rw [show (18 : ℕ) = 2 ^ 1 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om19 : Ω 19 = 1 := by
  rw [show (19 : ℕ) = 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om20 : Ω 20 = 3 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om21 : Ω 21 = 2 := by
  rw [show (21 : ℕ) = 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om22 : Ω 22 = 2 := by
  rw [show (22 : ℕ) = 2 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om23 : Ω 23 = 1 := by
  rw [show (23 : ℕ) = 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om24 : Ω 24 = 4 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om25 : Ω 25 = 2 := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om26 : Ω 26 = 2 := by
  rw [show (26 : ℕ) = 2 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om27 : Ω 27 = 3 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om28 : Ω 28 = 3 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om29 : Ω 29 = 1 := by
  rw [show (29 : ℕ) = 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om30 : Ω 30 = 3 := by
  rw [show (30 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om31 : Ω 31 = 1 := by
  rw [show (31 : ℕ) = 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om32 : Ω 32 = 5 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om33 : Ω 33 = 2 := by
  rw [show (33 : ℕ) = 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om34 : Ω 34 = 2 := by
  rw [show (34 : ℕ) = 2 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om35 : Ω 35 = 2 := by
  rw [show (35 : ℕ) = 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om36 : Ω 36 = 4 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om37 : Ω 37 = 1 := by
  rw [show (37 : ℕ) = 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om38 : Ω 38 = 2 := by
  rw [show (38 : ℕ) = 2 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om39 : Ω 39 = 2 := by
  rw [show (39 : ℕ) = 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om40 : Ω 40 = 4 := by
  rw [show (40 : ℕ) = 2 ^ 3 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om41 : Ω 41 = 1 := by
  rw [show (41 : ℕ) = 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om42 : Ω 42 = 3 := by
  rw [show (42 : ℕ) = 2 ^ 1 * 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om43 : Ω 43 = 1 := by
  rw [show (43 : ℕ) = 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om44 : Ω 44 = 3 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om45 : Ω 45 = 3 := by
  rw [show (45 : ℕ) = 3 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om46 : Ω 46 = 2 := by
  rw [show (46 : ℕ) = 2 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om47 : Ω 47 = 1 := by
  rw [show (47 : ℕ) = 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om48 : Ω 48 = 5 := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om49 : Ω 49 = 2 := by
  rw [show (49 : ℕ) = 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om50 : Ω 50 = 3 := by
  rw [show (50 : ℕ) = 2 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om51 : Ω 51 = 2 := by
  rw [show (51 : ℕ) = 3 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om52 : Ω 52 = 3 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om53 : Ω 53 = 1 := by
  rw [show (53 : ℕ) = 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om54 : Ω 54 = 4 := by
  rw [show (54 : ℕ) = 2 ^ 1 * 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om55 : Ω 55 = 2 := by
  rw [show (55 : ℕ) = 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om56 : Ω 56 = 4 := by
  rw [show (56 : ℕ) = 2 ^ 3 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om57 : Ω 57 = 2 := by
  rw [show (57 : ℕ) = 3 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om58 : Ω 58 = 2 := by
  rw [show (58 : ℕ) = 2 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om59 : Ω 59 = 1 := by
  rw [show (59 : ℕ) = 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om60 : Ω 60 = 4 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om61 : Ω 61 = 1 := by
  rw [show (61 : ℕ) = 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om62 : Ω 62 = 2 := by
  rw [show (62 : ℕ) = 2 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om63 : Ω 63 = 3 := by
  rw [show (63 : ℕ) = 3 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om64 : Ω 64 = 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om65 : Ω 65 = 2 := by
  rw [show (65 : ℕ) = 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om66 : Ω 66 = 3 := by
  rw [show (66 : ℕ) = 2 ^ 1 * 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om67 : Ω 67 = 1 := by
  rw [show (67 : ℕ) = 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om68 : Ω 68 = 3 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om69 : Ω 69 = 2 := by
  rw [show (69 : ℕ) = 3 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om70 : Ω 70 = 3 := by
  rw [show (70 : ℕ) = 2 ^ 1 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om71 : Ω 71 = 1 := by
  rw [show (71 : ℕ) = 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om72 : Ω 72 = 5 := by
  rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om73 : Ω 73 = 1 := by
  rw [show (73 : ℕ) = 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om74 : Ω 74 = 2 := by
  rw [show (74 : ℕ) = 2 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om75 : Ω 75 = 3 := by
  rw [show (75 : ℕ) = 3 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om76 : Ω 76 = 3 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om77 : Ω 77 = 2 := by
  rw [show (77 : ℕ) = 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om78 : Ω 78 = 3 := by
  rw [show (78 : ℕ) = 2 ^ 1 * 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om79 : Ω 79 = 1 := by
  rw [show (79 : ℕ) = 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om80 : Ω 80 = 5 := by
  rw [show (80 : ℕ) = 2 ^ 4 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om81 : Ω 81 = 4 := by
  rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om82 : Ω 82 = 2 := by
  rw [show (82 : ℕ) = 2 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om83 : Ω 83 = 1 := by
  rw [show (83 : ℕ) = 83 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om84 : Ω 84 = 4 := by
  rw [show (84 : ℕ) = 2 ^ 2 * 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om85 : Ω 85 = 2 := by
  rw [show (85 : ℕ) = 5 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om86 : Ω 86 = 2 := by
  rw [show (86 : ℕ) = 2 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om87 : Ω 87 = 2 := by
  rw [show (87 : ℕ) = 3 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om88 : Ω 88 = 4 := by
  rw [show (88 : ℕ) = 2 ^ 3 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om89 : Ω 89 = 1 := by
  rw [show (89 : ℕ) = 89 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om90 : Ω 90 = 4 := by
  rw [show (90 : ℕ) = 2 ^ 1 * 3 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om91 : Ω 91 = 2 := by
  rw [show (91 : ℕ) = 7 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om92 : Ω 92 = 3 := by
  rw [show (92 : ℕ) = 2 ^ 2 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om93 : Ω 93 = 2 := by
  rw [show (93 : ℕ) = 3 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om94 : Ω 94 = 2 := by
  rw [show (94 : ℕ) = 2 ^ 1 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om95 : Ω 95 = 2 := by
  rw [show (95 : ℕ) = 5 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om96 : Ω 96 = 6 := by
  rw [show (96 : ℕ) = 2 ^ 5 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om97 : Ω 97 = 1 := by
  rw [show (97 : ℕ) = 97 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om98 : Ω 98 = 3 := by
  rw [show (98 : ℕ) = 2 ^ 1 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om99 : Ω 99 = 3 := by
  rw [show (99 : ℕ) = 3 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om100 : Ω 100 = 4 := by
  rw [show (100 : ℕ) = 2 ^ 2 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om101 : Ω 101 = 1 := by
  rw [show (101 : ℕ) = 101 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om102 : Ω 102 = 3 := by
  rw [show (102 : ℕ) = 2 ^ 1 * 3 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om103 : Ω 103 = 1 := by
  rw [show (103 : ℕ) = 103 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om104 : Ω 104 = 4 := by
  rw [show (104 : ℕ) = 2 ^ 3 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om105 : Ω 105 = 3 := by
  rw [show (105 : ℕ) = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om106 : Ω 106 = 2 := by
  rw [show (106 : ℕ) = 2 ^ 1 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om107 : Ω 107 = 1 := by
  rw [show (107 : ℕ) = 107 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om108 : Ω 108 = 5 := by
  rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om109 : Ω 109 = 1 := by
  rw [show (109 : ℕ) = 109 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om110 : Ω 110 = 3 := by
  rw [show (110 : ℕ) = 2 ^ 1 * 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om111 : Ω 111 = 2 := by
  rw [show (111 : ℕ) = 3 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om112 : Ω 112 = 5 := by
  rw [show (112 : ℕ) = 2 ^ 4 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om113 : Ω 113 = 1 := by
  rw [show (113 : ℕ) = 113 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om114 : Ω 114 = 3 := by
  rw [show (114 : ℕ) = 2 ^ 1 * 3 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om115 : Ω 115 = 2 := by
  rw [show (115 : ℕ) = 5 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om116 : Ω 116 = 3 := by
  rw [show (116 : ℕ) = 2 ^ 2 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om117 : Ω 117 = 3 := by
  rw [show (117 : ℕ) = 3 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om118 : Ω 118 = 2 := by
  rw [show (118 : ℕ) = 2 ^ 1 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om119 : Ω 119 = 2 := by
  rw [show (119 : ℕ) = 7 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om120 : Ω 120 = 5 := by
  rw [show (120 : ℕ) = 2 ^ 3 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om121 : Ω 121 = 2 := by
  rw [show (121 : ℕ) = 11 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om122 : Ω 122 = 2 := by
  rw [show (122 : ℕ) = 2 ^ 1 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om123 : Ω 123 = 2 := by
  rw [show (123 : ℕ) = 3 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om124 : Ω 124 = 3 := by
  rw [show (124 : ℕ) = 2 ^ 2 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om125 : Ω 125 = 3 := by
  rw [show (125 : ℕ) = 5 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om126 : Ω 126 = 4 := by
  rw [show (126 : ℕ) = 2 ^ 1 * 3 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om127 : Ω 127 = 1 := by
  rw [show (127 : ℕ) = 127 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om128 : Ω 128 = 7 := by
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om129 : Ω 129 = 2 := by
  rw [show (129 : ℕ) = 3 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om130 : Ω 130 = 3 := by
  rw [show (130 : ℕ) = 2 ^ 1 * 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om131 : Ω 131 = 1 := by
  rw [show (131 : ℕ) = 131 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om132 : Ω 132 = 4 := by
  rw [show (132 : ℕ) = 2 ^ 2 * 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om133 : Ω 133 = 2 := by
  rw [show (133 : ℕ) = 7 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om134 : Ω 134 = 2 := by
  rw [show (134 : ℕ) = 2 ^ 1 * 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om135 : Ω 135 = 4 := by
  rw [show (135 : ℕ) = 3 ^ 3 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om136 : Ω 136 = 4 := by
  rw [show (136 : ℕ) = 2 ^ 3 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om137 : Ω 137 = 1 := by
  rw [show (137 : ℕ) = 137 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om138 : Ω 138 = 3 := by
  rw [show (138 : ℕ) = 2 ^ 1 * 3 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om139 : Ω 139 = 1 := by
  rw [show (139 : ℕ) = 139 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om140 : Ω 140 = 4 := by
  rw [show (140 : ℕ) = 2 ^ 2 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om141 : Ω 141 = 2 := by
  rw [show (141 : ℕ) = 3 ^ 1 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om142 : Ω 142 = 2 := by
  rw [show (142 : ℕ) = 2 ^ 1 * 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om143 : Ω 143 = 2 := by
  rw [show (143 : ℕ) = 11 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om144 : Ω 144 = 6 := by
  rw [show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om145 : Ω 145 = 2 := by
  rw [show (145 : ℕ) = 5 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om146 : Ω 146 = 2 := by
  rw [show (146 : ℕ) = 2 ^ 1 * 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om147 : Ω 147 = 3 := by
  rw [show (147 : ℕ) = 3 ^ 1 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om148 : Ω 148 = 3 := by
  rw [show (148 : ℕ) = 2 ^ 2 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om149 : Ω 149 = 1 := by
  rw [show (149 : ℕ) = 149 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om150 : Ω 150 = 4 := by
  rw [show (150 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om151 : Ω 151 = 1 := by
  rw [show (151 : ℕ) = 151 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om152 : Ω 152 = 4 := by
  rw [show (152 : ℕ) = 2 ^ 3 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om153 : Ω 153 = 3 := by
  rw [show (153 : ℕ) = 3 ^ 2 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om154 : Ω 154 = 3 := by
  rw [show (154 : ℕ) = 2 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om155 : Ω 155 = 2 := by
  rw [show (155 : ℕ) = 5 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om156 : Ω 156 = 4 := by
  rw [show (156 : ℕ) = 2 ^ 2 * 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om157 : Ω 157 = 1 := by
  rw [show (157 : ℕ) = 157 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om158 : Ω 158 = 2 := by
  rw [show (158 : ℕ) = 2 ^ 1 * 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om159 : Ω 159 = 2 := by
  rw [show (159 : ℕ) = 3 ^ 1 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om160 : Ω 160 = 6 := by
  rw [show (160 : ℕ) = 2 ^ 5 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om161 : Ω 161 = 2 := by
  rw [show (161 : ℕ) = 7 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om162 : Ω 162 = 5 := by
  rw [show (162 : ℕ) = 2 ^ 1 * 3 ^ 4 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om163 : Ω 163 = 1 := by
  rw [show (163 : ℕ) = 163 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om164 : Ω 164 = 3 := by
  rw [show (164 : ℕ) = 2 ^ 2 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om165 : Ω 165 = 3 := by
  rw [show (165 : ℕ) = 3 ^ 1 * 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om166 : Ω 166 = 2 := by
  rw [show (166 : ℕ) = 2 ^ 1 * 83 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om167 : Ω 167 = 1 := by
  rw [show (167 : ℕ) = 167 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om168 : Ω 168 = 5 := by
  rw [show (168 : ℕ) = 2 ^ 3 * 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om169 : Ω 169 = 2 := by
  rw [show (169 : ℕ) = 13 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om170 : Ω 170 = 3 := by
  rw [show (170 : ℕ) = 2 ^ 1 * 5 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om171 : Ω 171 = 3 := by
  rw [show (171 : ℕ) = 3 ^ 2 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om172 : Ω 172 = 3 := by
  rw [show (172 : ℕ) = 2 ^ 2 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om173 : Ω 173 = 1 := by
  rw [show (173 : ℕ) = 173 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om174 : Ω 174 = 3 := by
  rw [show (174 : ℕ) = 2 ^ 1 * 3 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om175 : Ω 175 = 3 := by
  rw [show (175 : ℕ) = 5 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om176 : Ω 176 = 5 := by
  rw [show (176 : ℕ) = 2 ^ 4 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om177 : Ω 177 = 2 := by
  rw [show (177 : ℕ) = 3 ^ 1 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om178 : Ω 178 = 2 := by
  rw [show (178 : ℕ) = 2 ^ 1 * 89 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om179 : Ω 179 = 1 := by
  rw [show (179 : ℕ) = 179 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om180 : Ω 180 = 5 := by
  rw [show (180 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om181 : Ω 181 = 1 := by
  rw [show (181 : ℕ) = 181 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om182 : Ω 182 = 3 := by
  rw [show (182 : ℕ) = 2 ^ 1 * 7 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om183 : Ω 183 = 2 := by
  rw [show (183 : ℕ) = 3 ^ 1 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om184 : Ω 184 = 4 := by
  rw [show (184 : ℕ) = 2 ^ 3 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om185 : Ω 185 = 2 := by
  rw [show (185 : ℕ) = 5 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om186 : Ω 186 = 3 := by
  rw [show (186 : ℕ) = 2 ^ 1 * 3 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om187 : Ω 187 = 2 := by
  rw [show (187 : ℕ) = 11 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om188 : Ω 188 = 3 := by
  rw [show (188 : ℕ) = 2 ^ 2 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om189 : Ω 189 = 4 := by
  rw [show (189 : ℕ) = 3 ^ 3 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om190 : Ω 190 = 3 := by
  rw [show (190 : ℕ) = 2 ^ 1 * 5 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om191 : Ω 191 = 1 := by
  rw [show (191 : ℕ) = 191 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om192 : Ω 192 = 7 := by
  rw [show (192 : ℕ) = 2 ^ 6 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om193 : Ω 193 = 1 := by
  rw [show (193 : ℕ) = 193 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om194 : Ω 194 = 2 := by
  rw [show (194 : ℕ) = 2 ^ 1 * 97 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om195 : Ω 195 = 3 := by
  rw [show (195 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om196 : Ω 196 = 4 := by
  rw [show (196 : ℕ) = 2 ^ 2 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om197 : Ω 197 = 1 := by
  rw [show (197 : ℕ) = 197 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om198 : Ω 198 = 4 := by
  rw [show (198 : ℕ) = 2 ^ 1 * 3 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om199 : Ω 199 = 1 := by
  rw [show (199 : ℕ) = 199 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om200 : Ω 200 = 5 := by
  rw [show (200 : ℕ) = 2 ^ 3 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om201 : Ω 201 = 2 := by
  rw [show (201 : ℕ) = 3 ^ 1 * 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om202 : Ω 202 = 2 := by
  rw [show (202 : ℕ) = 2 ^ 1 * 101 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om203 : Ω 203 = 2 := by
  rw [show (203 : ℕ) = 7 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om204 : Ω 204 = 4 := by
  rw [show (204 : ℕ) = 2 ^ 2 * 3 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om205 : Ω 205 = 2 := by
  rw [show (205 : ℕ) = 5 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om206 : Ω 206 = 2 := by
  rw [show (206 : ℕ) = 2 ^ 1 * 103 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om207 : Ω 207 = 3 := by
  rw [show (207 : ℕ) = 3 ^ 2 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om208 : Ω 208 = 5 := by
  rw [show (208 : ℕ) = 2 ^ 4 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om209 : Ω 209 = 2 := by
  rw [show (209 : ℕ) = 11 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om210 : Ω 210 = 4 := by
  rw [show (210 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om211 : Ω 211 = 1 := by
  rw [show (211 : ℕ) = 211 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om212 : Ω 212 = 3 := by
  rw [show (212 : ℕ) = 2 ^ 2 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om213 : Ω 213 = 2 := by
  rw [show (213 : ℕ) = 3 ^ 1 * 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om214 : Ω 214 = 2 := by
  rw [show (214 : ℕ) = 2 ^ 1 * 107 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om215 : Ω 215 = 2 := by
  rw [show (215 : ℕ) = 5 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om216 : Ω 216 = 6 := by
  rw [show (216 : ℕ) = 2 ^ 3 * 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om217 : Ω 217 = 2 := by
  rw [show (217 : ℕ) = 7 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om218 : Ω 218 = 2 := by
  rw [show (218 : ℕ) = 2 ^ 1 * 109 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om219 : Ω 219 = 2 := by
  rw [show (219 : ℕ) = 3 ^ 1 * 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om220 : Ω 220 = 4 := by
  rw [show (220 : ℕ) = 2 ^ 2 * 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om221 : Ω 221 = 2 := by
  rw [show (221 : ℕ) = 13 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om222 : Ω 222 = 3 := by
  rw [show (222 : ℕ) = 2 ^ 1 * 3 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om223 : Ω 223 = 1 := by
  rw [show (223 : ℕ) = 223 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om224 : Ω 224 = 6 := by
  rw [show (224 : ℕ) = 2 ^ 5 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om225 : Ω 225 = 4 := by
  rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om226 : Ω 226 = 2 := by
  rw [show (226 : ℕ) = 2 ^ 1 * 113 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om227 : Ω 227 = 1 := by
  rw [show (227 : ℕ) = 227 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om228 : Ω 228 = 4 := by
  rw [show (228 : ℕ) = 2 ^ 2 * 3 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om229 : Ω 229 = 1 := by
  rw [show (229 : ℕ) = 229 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om230 : Ω 230 = 3 := by
  rw [show (230 : ℕ) = 2 ^ 1 * 5 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om231 : Ω 231 = 3 := by
  rw [show (231 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om232 : Ω 232 = 4 := by
  rw [show (232 : ℕ) = 2 ^ 3 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om233 : Ω 233 = 1 := by
  rw [show (233 : ℕ) = 233 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om234 : Ω 234 = 4 := by
  rw [show (234 : ℕ) = 2 ^ 1 * 3 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om235 : Ω 235 = 2 := by
  rw [show (235 : ℕ) = 5 ^ 1 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om236 : Ω 236 = 3 := by
  rw [show (236 : ℕ) = 2 ^ 2 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om237 : Ω 237 = 2 := by
  rw [show (237 : ℕ) = 3 ^ 1 * 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om238 : Ω 238 = 3 := by
  rw [show (238 : ℕ) = 2 ^ 1 * 7 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om239 : Ω 239 = 1 := by
  rw [show (239 : ℕ) = 239 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om240 : Ω 240 = 6 := by
  rw [show (240 : ℕ) = 2 ^ 4 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om241 : Ω 241 = 1 := by
  rw [show (241 : ℕ) = 241 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om242 : Ω 242 = 3 := by
  rw [show (242 : ℕ) = 2 ^ 1 * 11 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om243 : Ω 243 = 5 := by
  rw [show (243 : ℕ) = 3 ^ 5 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om244 : Ω 244 = 3 := by
  rw [show (244 : ℕ) = 2 ^ 2 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om245 : Ω 245 = 3 := by
  rw [show (245 : ℕ) = 5 ^ 1 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om246 : Ω 246 = 3 := by
  rw [show (246 : ℕ) = 2 ^ 1 * 3 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om247 : Ω 247 = 2 := by
  rw [show (247 : ℕ) = 13 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om248 : Ω 248 = 4 := by
  rw [show (248 : ℕ) = 2 ^ 3 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om249 : Ω 249 = 2 := by
  rw [show (249 : ℕ) = 3 ^ 1 * 83 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om250 : Ω 250 = 4 := by
  rw [show (250 : ℕ) = 2 ^ 1 * 5 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om251 : Ω 251 = 1 := by
  rw [show (251 : ℕ) = 251 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om252 : Ω 252 = 5 := by
  rw [show (252 : ℕ) = 2 ^ 2 * 3 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om253 : Ω 253 = 2 := by
  rw [show (253 : ℕ) = 11 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om254 : Ω 254 = 2 := by
  rw [show (254 : ℕ) = 2 ^ 1 * 127 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om255 : Ω 255 = 3 := by
  rw [show (255 : ℕ) = 3 ^ 1 * 5 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om256 : Ω 256 = 8 := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om257 : Ω 257 = 1 := by
  rw [show (257 : ℕ) = 257 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om258 : Ω 258 = 3 := by
  rw [show (258 : ℕ) = 2 ^ 1 * 3 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om259 : Ω 259 = 2 := by
  rw [show (259 : ℕ) = 7 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om260 : Ω 260 = 4 := by
  rw [show (260 : ℕ) = 2 ^ 2 * 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om261 : Ω 261 = 3 := by
  rw [show (261 : ℕ) = 3 ^ 2 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om262 : Ω 262 = 2 := by
  rw [show (262 : ℕ) = 2 ^ 1 * 131 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om263 : Ω 263 = 1 := by
  rw [show (263 : ℕ) = 263 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om264 : Ω 264 = 5 := by
  rw [show (264 : ℕ) = 2 ^ 3 * 3 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om265 : Ω 265 = 2 := by
  rw [show (265 : ℕ) = 5 ^ 1 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om266 : Ω 266 = 3 := by
  rw [show (266 : ℕ) = 2 ^ 1 * 7 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om267 : Ω 267 = 2 := by
  rw [show (267 : ℕ) = 3 ^ 1 * 89 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om268 : Ω 268 = 3 := by
  rw [show (268 : ℕ) = 2 ^ 2 * 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om269 : Ω 269 = 1 := by
  rw [show (269 : ℕ) = 269 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om270 : Ω 270 = 5 := by
  rw [show (270 : ℕ) = 2 ^ 1 * 3 ^ 3 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om271 : Ω 271 = 1 := by
  rw [show (271 : ℕ) = 271 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om272 : Ω 272 = 5 := by
  rw [show (272 : ℕ) = 2 ^ 4 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om273 : Ω 273 = 3 := by
  rw [show (273 : ℕ) = 3 ^ 1 * 7 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om274 : Ω 274 = 2 := by
  rw [show (274 : ℕ) = 2 ^ 1 * 137 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om275 : Ω 275 = 3 := by
  rw [show (275 : ℕ) = 5 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om276 : Ω 276 = 4 := by
  rw [show (276 : ℕ) = 2 ^ 2 * 3 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om277 : Ω 277 = 1 := by
  rw [show (277 : ℕ) = 277 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om278 : Ω 278 = 2 := by
  rw [show (278 : ℕ) = 2 ^ 1 * 139 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om279 : Ω 279 = 3 := by
  rw [show (279 : ℕ) = 3 ^ 2 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om280 : Ω 280 = 5 := by
  rw [show (280 : ℕ) = 2 ^ 3 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om281 : Ω 281 = 1 := by
  rw [show (281 : ℕ) = 281 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om282 : Ω 282 = 3 := by
  rw [show (282 : ℕ) = 2 ^ 1 * 3 ^ 1 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om283 : Ω 283 = 1 := by
  rw [show (283 : ℕ) = 283 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om284 : Ω 284 = 3 := by
  rw [show (284 : ℕ) = 2 ^ 2 * 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om285 : Ω 285 = 3 := by
  rw [show (285 : ℕ) = 3 ^ 1 * 5 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om286 : Ω 286 = 3 := by
  rw [show (286 : ℕ) = 2 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om287 : Ω 287 = 2 := by
  rw [show (287 : ℕ) = 7 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om288 : Ω 288 = 7 := by
  rw [show (288 : ℕ) = 2 ^ 5 * 3 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om289 : Ω 289 = 2 := by
  rw [show (289 : ℕ) = 17 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om290 : Ω 290 = 3 := by
  rw [show (290 : ℕ) = 2 ^ 1 * 5 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om291 : Ω 291 = 2 := by
  rw [show (291 : ℕ) = 3 ^ 1 * 97 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om292 : Ω 292 = 3 := by
  rw [show (292 : ℕ) = 2 ^ 2 * 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om293 : Ω 293 = 1 := by
  rw [show (293 : ℕ) = 293 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om294 : Ω 294 = 4 := by
  rw [show (294 : ℕ) = 2 ^ 1 * 3 ^ 1 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om295 : Ω 295 = 2 := by
  rw [show (295 : ℕ) = 5 ^ 1 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om296 : Ω 296 = 4 := by
  rw [show (296 : ℕ) = 2 ^ 3 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om297 : Ω 297 = 4 := by
  rw [show (297 : ℕ) = 3 ^ 3 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om298 : Ω 298 = 2 := by
  rw [show (298 : ℕ) = 2 ^ 1 * 149 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om299 : Ω 299 = 2 := by
  rw [show (299 : ℕ) = 13 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om300 : Ω 300 = 5 := by
  rw [show (300 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om301 : Ω 301 = 2 := by
  rw [show (301 : ℕ) = 7 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om302 : Ω 302 = 2 := by
  rw [show (302 : ℕ) = 2 ^ 1 * 151 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om303 : Ω 303 = 2 := by
  rw [show (303 : ℕ) = 3 ^ 1 * 101 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om304 : Ω 304 = 5 := by
  rw [show (304 : ℕ) = 2 ^ 4 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om305 : Ω 305 = 2 := by
  rw [show (305 : ℕ) = 5 ^ 1 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om306 : Ω 306 = 4 := by
  rw [show (306 : ℕ) = 2 ^ 1 * 3 ^ 2 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om307 : Ω 307 = 1 := by
  rw [show (307 : ℕ) = 307 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om308 : Ω 308 = 4 := by
  rw [show (308 : ℕ) = 2 ^ 2 * 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om309 : Ω 309 = 2 := by
  rw [show (309 : ℕ) = 3 ^ 1 * 103 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om310 : Ω 310 = 3 := by
  rw [show (310 : ℕ) = 2 ^ 1 * 5 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om311 : Ω 311 = 1 := by
  rw [show (311 : ℕ) = 311 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om312 : Ω 312 = 5 := by
  rw [show (312 : ℕ) = 2 ^ 3 * 3 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om313 : Ω 313 = 1 := by
  rw [show (313 : ℕ) = 313 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om314 : Ω 314 = 2 := by
  rw [show (314 : ℕ) = 2 ^ 1 * 157 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om315 : Ω 315 = 4 := by
  rw [show (315 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om316 : Ω 316 = 3 := by
  rw [show (316 : ℕ) = 2 ^ 2 * 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om317 : Ω 317 = 1 := by
  rw [show (317 : ℕ) = 317 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om318 : Ω 318 = 3 := by
  rw [show (318 : ℕ) = 2 ^ 1 * 3 ^ 1 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om319 : Ω 319 = 2 := by
  rw [show (319 : ℕ) = 11 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om320 : Ω 320 = 7 := by
  rw [show (320 : ℕ) = 2 ^ 6 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om321 : Ω 321 = 2 := by
  rw [show (321 : ℕ) = 3 ^ 1 * 107 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om322 : Ω 322 = 3 := by
  rw [show (322 : ℕ) = 2 ^ 1 * 7 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om323 : Ω 323 = 2 := by
  rw [show (323 : ℕ) = 17 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om324 : Ω 324 = 6 := by
  rw [show (324 : ℕ) = 2 ^ 2 * 3 ^ 4 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om325 : Ω 325 = 3 := by
  rw [show (325 : ℕ) = 5 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om326 : Ω 326 = 2 := by
  rw [show (326 : ℕ) = 2 ^ 1 * 163 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om327 : Ω 327 = 2 := by
  rw [show (327 : ℕ) = 3 ^ 1 * 109 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om328 : Ω 328 = 4 := by
  rw [show (328 : ℕ) = 2 ^ 3 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om329 : Ω 329 = 2 := by
  rw [show (329 : ℕ) = 7 ^ 1 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om330 : Ω 330 = 4 := by
  rw [show (330 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om331 : Ω 331 = 1 := by
  rw [show (331 : ℕ) = 331 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om332 : Ω 332 = 3 := by
  rw [show (332 : ℕ) = 2 ^ 2 * 83 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om333 : Ω 333 = 3 := by
  rw [show (333 : ℕ) = 3 ^ 2 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om334 : Ω 334 = 2 := by
  rw [show (334 : ℕ) = 2 ^ 1 * 167 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om335 : Ω 335 = 2 := by
  rw [show (335 : ℕ) = 5 ^ 1 * 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om336 : Ω 336 = 6 := by
  rw [show (336 : ℕ) = 2 ^ 4 * 3 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om337 : Ω 337 = 1 := by
  rw [show (337 : ℕ) = 337 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om338 : Ω 338 = 3 := by
  rw [show (338 : ℕ) = 2 ^ 1 * 13 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om339 : Ω 339 = 2 := by
  rw [show (339 : ℕ) = 3 ^ 1 * 113 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om340 : Ω 340 = 4 := by
  rw [show (340 : ℕ) = 2 ^ 2 * 5 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om341 : Ω 341 = 2 := by
  rw [show (341 : ℕ) = 11 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om342 : Ω 342 = 4 := by
  rw [show (342 : ℕ) = 2 ^ 1 * 3 ^ 2 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om343 : Ω 343 = 3 := by
  rw [show (343 : ℕ) = 7 ^ 3 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om344 : Ω 344 = 4 := by
  rw [show (344 : ℕ) = 2 ^ 3 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om345 : Ω 345 = 3 := by
  rw [show (345 : ℕ) = 3 ^ 1 * 5 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om346 : Ω 346 = 2 := by
  rw [show (346 : ℕ) = 2 ^ 1 * 173 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om347 : Ω 347 = 1 := by
  rw [show (347 : ℕ) = 347 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om348 : Ω 348 = 4 := by
  rw [show (348 : ℕ) = 2 ^ 2 * 3 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om349 : Ω 349 = 1 := by
  rw [show (349 : ℕ) = 349 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om350 : Ω 350 = 4 := by
  rw [show (350 : ℕ) = 2 ^ 1 * 5 ^ 2 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om351 : Ω 351 = 4 := by
  rw [show (351 : ℕ) = 3 ^ 3 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om352 : Ω 352 = 6 := by
  rw [show (352 : ℕ) = 2 ^ 5 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om353 : Ω 353 = 1 := by
  rw [show (353 : ℕ) = 353 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om354 : Ω 354 = 3 := by
  rw [show (354 : ℕ) = 2 ^ 1 * 3 ^ 1 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om355 : Ω 355 = 2 := by
  rw [show (355 : ℕ) = 5 ^ 1 * 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om356 : Ω 356 = 3 := by
  rw [show (356 : ℕ) = 2 ^ 2 * 89 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om357 : Ω 357 = 3 := by
  rw [show (357 : ℕ) = 3 ^ 1 * 7 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om358 : Ω 358 = 2 := by
  rw [show (358 : ℕ) = 2 ^ 1 * 179 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om359 : Ω 359 = 1 := by
  rw [show (359 : ℕ) = 359 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om360 : Ω 360 = 6 := by
  rw [show (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om361 : Ω 361 = 2 := by
  rw [show (361 : ℕ) = 19 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om362 : Ω 362 = 2 := by
  rw [show (362 : ℕ) = 2 ^ 1 * 181 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om363 : Ω 363 = 3 := by
  rw [show (363 : ℕ) = 3 ^ 1 * 11 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om364 : Ω 364 = 4 := by
  rw [show (364 : ℕ) = 2 ^ 2 * 7 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om365 : Ω 365 = 2 := by
  rw [show (365 : ℕ) = 5 ^ 1 * 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om366 : Ω 366 = 3 := by
  rw [show (366 : ℕ) = 2 ^ 1 * 3 ^ 1 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om367 : Ω 367 = 1 := by
  rw [show (367 : ℕ) = 367 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om368 : Ω 368 = 5 := by
  rw [show (368 : ℕ) = 2 ^ 4 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om369 : Ω 369 = 3 := by
  rw [show (369 : ℕ) = 3 ^ 2 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om370 : Ω 370 = 3 := by
  rw [show (370 : ℕ) = 2 ^ 1 * 5 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om371 : Ω 371 = 2 := by
  rw [show (371 : ℕ) = 7 ^ 1 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om372 : Ω 372 = 4 := by
  rw [show (372 : ℕ) = 2 ^ 2 * 3 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om373 : Ω 373 = 1 := by
  rw [show (373 : ℕ) = 373 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om374 : Ω 374 = 3 := by
  rw [show (374 : ℕ) = 2 ^ 1 * 11 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om375 : Ω 375 = 4 := by
  rw [show (375 : ℕ) = 3 ^ 1 * 5 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om376 : Ω 376 = 4 := by
  rw [show (376 : ℕ) = 2 ^ 3 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om377 : Ω 377 = 2 := by
  rw [show (377 : ℕ) = 13 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om378 : Ω 378 = 5 := by
  rw [show (378 : ℕ) = 2 ^ 1 * 3 ^ 3 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om379 : Ω 379 = 1 := by
  rw [show (379 : ℕ) = 379 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om380 : Ω 380 = 4 := by
  rw [show (380 : ℕ) = 2 ^ 2 * 5 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om381 : Ω 381 = 2 := by
  rw [show (381 : ℕ) = 3 ^ 1 * 127 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om382 : Ω 382 = 2 := by
  rw [show (382 : ℕ) = 2 ^ 1 * 191 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om383 : Ω 383 = 1 := by
  rw [show (383 : ℕ) = 383 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om384 : Ω 384 = 8 := by
  rw [show (384 : ℕ) = 2 ^ 7 * 3 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om385 : Ω 385 = 3 := by
  rw [show (385 : ℕ) = 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om386 : Ω 386 = 2 := by
  rw [show (386 : ℕ) = 2 ^ 1 * 193 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om387 : Ω 387 = 3 := by
  rw [show (387 : ℕ) = 3 ^ 2 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om388 : Ω 388 = 3 := by
  rw [show (388 : ℕ) = 2 ^ 2 * 97 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om389 : Ω 389 = 1 := by
  rw [show (389 : ℕ) = 389 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om390 : Ω 390 = 4 := by
  rw [show (390 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om391 : Ω 391 = 2 := by
  rw [show (391 : ℕ) = 17 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om392 : Ω 392 = 5 := by
  rw [show (392 : ℕ) = 2 ^ 3 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om393 : Ω 393 = 2 := by
  rw [show (393 : ℕ) = 3 ^ 1 * 131 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om394 : Ω 394 = 2 := by
  rw [show (394 : ℕ) = 2 ^ 1 * 197 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om395 : Ω 395 = 2 := by
  rw [show (395 : ℕ) = 5 ^ 1 * 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om396 : Ω 396 = 5 := by
  rw [show (396 : ℕ) = 2 ^ 2 * 3 ^ 2 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om397 : Ω 397 = 1 := by
  rw [show (397 : ℕ) = 397 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om398 : Ω 398 = 2 := by
  rw [show (398 : ℕ) = 2 ^ 1 * 199 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om399 : Ω 399 = 3 := by
  rw [show (399 : ℕ) = 3 ^ 1 * 7 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om400 : Ω 400 = 6 := by
  rw [show (400 : ℕ) = 2 ^ 4 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om401 : Ω 401 = 1 := by
  rw [show (401 : ℕ) = 401 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om402 : Ω 402 = 3 := by
  rw [show (402 : ℕ) = 2 ^ 1 * 3 ^ 1 * 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om403 : Ω 403 = 2 := by
  rw [show (403 : ℕ) = 13 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om404 : Ω 404 = 3 := by
  rw [show (404 : ℕ) = 2 ^ 2 * 101 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om405 : Ω 405 = 5 := by
  rw [show (405 : ℕ) = 3 ^ 4 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om406 : Ω 406 = 3 := by
  rw [show (406 : ℕ) = 2 ^ 1 * 7 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om407 : Ω 407 = 2 := by
  rw [show (407 : ℕ) = 11 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om408 : Ω 408 = 5 := by
  rw [show (408 : ℕ) = 2 ^ 3 * 3 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om409 : Ω 409 = 1 := by
  rw [show (409 : ℕ) = 409 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om410 : Ω 410 = 3 := by
  rw [show (410 : ℕ) = 2 ^ 1 * 5 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om411 : Ω 411 = 2 := by
  rw [show (411 : ℕ) = 3 ^ 1 * 137 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om412 : Ω 412 = 3 := by
  rw [show (412 : ℕ) = 2 ^ 2 * 103 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om413 : Ω 413 = 2 := by
  rw [show (413 : ℕ) = 7 ^ 1 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om414 : Ω 414 = 4 := by
  rw [show (414 : ℕ) = 2 ^ 1 * 3 ^ 2 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om415 : Ω 415 = 2 := by
  rw [show (415 : ℕ) = 5 ^ 1 * 83 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om416 : Ω 416 = 6 := by
  rw [show (416 : ℕ) = 2 ^ 5 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om417 : Ω 417 = 2 := by
  rw [show (417 : ℕ) = 3 ^ 1 * 139 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om418 : Ω 418 = 3 := by
  rw [show (418 : ℕ) = 2 ^ 1 * 11 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om419 : Ω 419 = 1 := by
  rw [show (419 : ℕ) = 419 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om420 : Ω 420 = 5 := by
  rw [show (420 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om421 : Ω 421 = 1 := by
  rw [show (421 : ℕ) = 421 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om422 : Ω 422 = 2 := by
  rw [show (422 : ℕ) = 2 ^ 1 * 211 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om423 : Ω 423 = 3 := by
  rw [show (423 : ℕ) = 3 ^ 2 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om424 : Ω 424 = 4 := by
  rw [show (424 : ℕ) = 2 ^ 3 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om425 : Ω 425 = 3 := by
  rw [show (425 : ℕ) = 5 ^ 2 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om426 : Ω 426 = 3 := by
  rw [show (426 : ℕ) = 2 ^ 1 * 3 ^ 1 * 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om427 : Ω 427 = 2 := by
  rw [show (427 : ℕ) = 7 ^ 1 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om428 : Ω 428 = 3 := by
  rw [show (428 : ℕ) = 2 ^ 2 * 107 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om429 : Ω 429 = 3 := by
  rw [show (429 : ℕ) = 3 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om430 : Ω 430 = 3 := by
  rw [show (430 : ℕ) = 2 ^ 1 * 5 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om431 : Ω 431 = 1 := by
  rw [show (431 : ℕ) = 431 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om432 : Ω 432 = 7 := by
  rw [show (432 : ℕ) = 2 ^ 4 * 3 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om433 : Ω 433 = 1 := by
  rw [show (433 : ℕ) = 433 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om434 : Ω 434 = 3 := by
  rw [show (434 : ℕ) = 2 ^ 1 * 7 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om435 : Ω 435 = 3 := by
  rw [show (435 : ℕ) = 3 ^ 1 * 5 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om436 : Ω 436 = 3 := by
  rw [show (436 : ℕ) = 2 ^ 2 * 109 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om437 : Ω 437 = 2 := by
  rw [show (437 : ℕ) = 19 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om438 : Ω 438 = 3 := by
  rw [show (438 : ℕ) = 2 ^ 1 * 3 ^ 1 * 73 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om439 : Ω 439 = 1 := by
  rw [show (439 : ℕ) = 439 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om440 : Ω 440 = 5 := by
  rw [show (440 : ℕ) = 2 ^ 3 * 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om441 : Ω 441 = 4 := by
  rw [show (441 : ℕ) = 3 ^ 2 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om442 : Ω 442 = 3 := by
  rw [show (442 : ℕ) = 2 ^ 1 * 13 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om443 : Ω 443 = 1 := by
  rw [show (443 : ℕ) = 443 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om444 : Ω 444 = 4 := by
  rw [show (444 : ℕ) = 2 ^ 2 * 3 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om445 : Ω 445 = 2 := by
  rw [show (445 : ℕ) = 5 ^ 1 * 89 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om446 : Ω 446 = 2 := by
  rw [show (446 : ℕ) = 2 ^ 1 * 223 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om447 : Ω 447 = 2 := by
  rw [show (447 : ℕ) = 3 ^ 1 * 149 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om448 : Ω 448 = 7 := by
  rw [show (448 : ℕ) = 2 ^ 6 * 7 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om449 : Ω 449 = 1 := by
  rw [show (449 : ℕ) = 449 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om450 : Ω 450 = 5 := by
  rw [show (450 : ℕ) = 2 ^ 1 * 3 ^ 2 * 5 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om451 : Ω 451 = 2 := by
  rw [show (451 : ℕ) = 11 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om452 : Ω 452 = 3 := by
  rw [show (452 : ℕ) = 2 ^ 2 * 113 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om453 : Ω 453 = 2 := by
  rw [show (453 : ℕ) = 3 ^ 1 * 151 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om454 : Ω 454 = 2 := by
  rw [show (454 : ℕ) = 2 ^ 1 * 227 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om455 : Ω 455 = 3 := by
  rw [show (455 : ℕ) = 5 ^ 1 * 7 ^ 1 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om456 : Ω 456 = 5 := by
  rw [show (456 : ℕ) = 2 ^ 3 * 3 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om457 : Ω 457 = 1 := by
  rw [show (457 : ℕ) = 457 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om458 : Ω 458 = 2 := by
  rw [show (458 : ℕ) = 2 ^ 1 * 229 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om459 : Ω 459 = 4 := by
  rw [show (459 : ℕ) = 3 ^ 3 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om460 : Ω 460 = 4 := by
  rw [show (460 : ℕ) = 2 ^ 2 * 5 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om461 : Ω 461 = 1 := by
  rw [show (461 : ℕ) = 461 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om462 : Ω 462 = 4 := by
  rw [show (462 : ℕ) = 2 ^ 1 * 3 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om463 : Ω 463 = 1 := by
  rw [show (463 : ℕ) = 463 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om464 : Ω 464 = 5 := by
  rw [show (464 : ℕ) = 2 ^ 4 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om465 : Ω 465 = 3 := by
  rw [show (465 : ℕ) = 3 ^ 1 * 5 ^ 1 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om466 : Ω 466 = 2 := by
  rw [show (466 : ℕ) = 2 ^ 1 * 233 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om467 : Ω 467 = 1 := by
  rw [show (467 : ℕ) = 467 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om468 : Ω 468 = 5 := by
  rw [show (468 : ℕ) = 2 ^ 2 * 3 ^ 2 * 13 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om469 : Ω 469 = 2 := by
  rw [show (469 : ℕ) = 7 ^ 1 * 67 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om470 : Ω 470 = 3 := by
  rw [show (470 : ℕ) = 2 ^ 1 * 5 ^ 1 * 47 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om471 : Ω 471 = 2 := by
  rw [show (471 : ℕ) = 3 ^ 1 * 157 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om472 : Ω 472 = 4 := by
  rw [show (472 : ℕ) = 2 ^ 3 * 59 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om473 : Ω 473 = 2 := by
  rw [show (473 : ℕ) = 11 ^ 1 * 43 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om474 : Ω 474 = 3 := by
  rw [show (474 : ℕ) = 2 ^ 1 * 3 ^ 1 * 79 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om475 : Ω 475 = 3 := by
  rw [show (475 : ℕ) = 5 ^ 2 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om476 : Ω 476 = 4 := by
  rw [show (476 : ℕ) = 2 ^ 2 * 7 ^ 1 * 17 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om477 : Ω 477 = 3 := by
  rw [show (477 : ℕ) = 3 ^ 2 * 53 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om478 : Ω 478 = 2 := by
  rw [show (478 : ℕ) = 2 ^ 1 * 239 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om479 : Ω 479 = 1 := by
  rw [show (479 : ℕ) = 479 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om480 : Ω 480 = 7 := by
  rw [show (480 : ℕ) = 2 ^ 5 * 3 ^ 1 * 5 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om481 : Ω 481 = 2 := by
  rw [show (481 : ℕ) = 13 ^ 1 * 37 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om482 : Ω 482 = 2 := by
  rw [show (482 : ℕ) = 2 ^ 1 * 241 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om483 : Ω 483 = 3 := by
  rw [show (483 : ℕ) = 3 ^ 1 * 7 ^ 1 * 23 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om484 : Ω 484 = 4 := by
  rw [show (484 : ℕ) = 2 ^ 2 * 11 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om485 : Ω 485 = 2 := by
  rw [show (485 : ℕ) = 5 ^ 1 * 97 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om486 : Ω 486 = 6 := by
  rw [show (486 : ℕ) = 2 ^ 1 * 3 ^ 5 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om487 : Ω 487 = 1 := by
  rw [show (487 : ℕ) = 487 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om488 : Ω 488 = 4 := by
  rw [show (488 : ℕ) = 2 ^ 3 * 61 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om489 : Ω 489 = 2 := by
  rw [show (489 : ℕ) = 3 ^ 1 * 163 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om490 : Ω 490 = 4 := by
  rw [show (490 : ℕ) = 2 ^ 1 * 5 ^ 1 * 7 ^ 2 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om491 : Ω 491 = 1 := by
  rw [show (491 : ℕ) = 491 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om492 : Ω 492 = 4 := by
  rw [show (492 : ℕ) = 2 ^ 2 * 3 ^ 1 * 41 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om493 : Ω 493 = 2 := by
  rw [show (493 : ℕ) = 17 ^ 1 * 29 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om494 : Ω 494 = 3 := by
  rw [show (494 : ℕ) = 2 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om495 : Ω 495 = 4 := by
  rw [show (495 : ℕ) = 3 ^ 2 * 5 ^ 1 * 11 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om496 : Ω 496 = 5 := by
  rw [show (496 : ℕ) = 2 ^ 4 * 31 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om497 : Ω 497 = 2 := by
  rw [show (497 : ℕ) = 7 ^ 1 * 71 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om498 : Ω 498 = 3 := by
  rw [show (498 : ℕ) = 2 ^ 1 * 3 ^ 1 * 83 ^ 1 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om499 : Ω 499 = 1 := by
  rw [show (499 : ℕ) = 499 ^ 1 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om500 : Ω 500 = 5 := by
  rw [show (500 : ℕ) = 2 ^ 2 * 5 ^ 3 by norm_num, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num), ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]

theorem OMA.A212496c2.om1 : Ω 1 = 0 := by simp

theorem OMA.A212496c2.v1 : OeisA212496.a 1 = -1 := by
  rw [OMA.A212496c2.s 0 1 rfl, OMA.A212496c2.v0, OMA.A212496c2.om1]; norm_num

theorem OMA.A212496c2.v2 : OeisA212496.a 2 = -2 := by
  rw [OMA.A212496c2.s 1 2 rfl, OMA.A212496c2.v1, OMA.A212496c2.om2]; norm_num

theorem OMA.A212496c2.v3 : OeisA212496.a 3 = -1 := by
  rw [OMA.A212496c2.s 2 3 rfl, OMA.A212496c2.v2, OMA.A212496c2.om3]; norm_num

theorem OMA.A212496c2.v4 : OeisA212496.a 4 = 0 := by
  rw [OMA.A212496c2.s 3 4 rfl, OMA.A212496c2.v3, OMA.A212496c2.om4]; norm_num

theorem OMA.A212496c2.v5 : OeisA212496.a 5 = 1 := by
  rw [OMA.A212496c2.s 4 5 rfl, OMA.A212496c2.v4, OMA.A212496c2.om5]; norm_num

theorem OMA.A212496c2.v6 : OeisA212496.a 6 = 2 := by
  rw [OMA.A212496c2.s 5 6 rfl, OMA.A212496c2.v5, OMA.A212496c2.om6]; norm_num

theorem OMA.A212496c2.v7 : OeisA212496.a 7 = 3 := by
  rw [OMA.A212496c2.s 6 7 rfl, OMA.A212496c2.v6, OMA.A212496c2.om7]; norm_num

theorem OMA.A212496c2.v8 : OeisA212496.a 8 = 2 := by
  rw [OMA.A212496c2.s 7 8 rfl, OMA.A212496c2.v7, OMA.A212496c2.om8]; norm_num

theorem OMA.A212496c2.v9 : OeisA212496.a 9 = 1 := by
  rw [OMA.A212496c2.s 8 9 rfl, OMA.A212496c2.v8, OMA.A212496c2.om9]; norm_num

theorem OMA.A212496c2.v10 : OeisA212496.a 10 = 2 := by
  rw [OMA.A212496c2.s 9 10 rfl, OMA.A212496c2.v9, OMA.A212496c2.om10]; norm_num

theorem OMA.A212496c2.v11 : OeisA212496.a 11 = 3 := by
  rw [OMA.A212496c2.s 10 11 rfl, OMA.A212496c2.v10, OMA.A212496c2.om11]; norm_num

theorem OMA.A212496c2.v12 : OeisA212496.a 12 = 2 := by
  rw [OMA.A212496c2.s 11 12 rfl, OMA.A212496c2.v11, OMA.A212496c2.om12]; norm_num

theorem OMA.A212496c2.v13 : OeisA212496.a 13 = 3 := by
  rw [OMA.A212496c2.s 12 13 rfl, OMA.A212496c2.v12, OMA.A212496c2.om13]; norm_num

theorem OMA.A212496c2.v14 : OeisA212496.a 14 = 4 := by
  rw [OMA.A212496c2.s 13 14 rfl, OMA.A212496c2.v13, OMA.A212496c2.om14]; norm_num

theorem OMA.A212496c2.v15 : OeisA212496.a 15 = 3 := by
  rw [OMA.A212496c2.s 14 15 rfl, OMA.A212496c2.v14, OMA.A212496c2.om15]; norm_num

theorem OMA.A212496c2.v16 : OeisA212496.a 16 = 4 := by
  rw [OMA.A212496c2.s 15 16 rfl, OMA.A212496c2.v15, OMA.A212496c2.om16]; norm_num

theorem OMA.A212496c2.v17 : OeisA212496.a 17 = 5 := by
  rw [OMA.A212496c2.s 16 17 rfl, OMA.A212496c2.v16, OMA.A212496c2.om17]; norm_num

theorem OMA.A212496c2.v18 : OeisA212496.a 18 = 4 := by
  rw [OMA.A212496c2.s 17 18 rfl, OMA.A212496c2.v17, OMA.A212496c2.om18]; norm_num

theorem OMA.A212496c2.v19 : OeisA212496.a 19 = 5 := by
  rw [OMA.A212496c2.s 18 19 rfl, OMA.A212496c2.v18, OMA.A212496c2.om19]; norm_num

theorem OMA.A212496c2.v20 : OeisA212496.a 20 = 4 := by
  rw [OMA.A212496c2.s 19 20 rfl, OMA.A212496c2.v19, OMA.A212496c2.om20]; norm_num

theorem OMA.A212496c2.v21 : OeisA212496.a 21 = 3 := by
  rw [OMA.A212496c2.s 20 21 rfl, OMA.A212496c2.v20, OMA.A212496c2.om21]; norm_num

theorem OMA.A212496c2.v22 : OeisA212496.a 22 = 4 := by
  rw [OMA.A212496c2.s 21 22 rfl, OMA.A212496c2.v21, OMA.A212496c2.om22]; norm_num

theorem OMA.A212496c2.v23 : OeisA212496.a 23 = 5 := by
  rw [OMA.A212496c2.s 22 23 rfl, OMA.A212496c2.v22, OMA.A212496c2.om23]; norm_num

theorem OMA.A212496c2.v24 : OeisA212496.a 24 = 6 := by
  rw [OMA.A212496c2.s 23 24 rfl, OMA.A212496c2.v23, OMA.A212496c2.om24]; norm_num

theorem OMA.A212496c2.v25 : OeisA212496.a 25 = 5 := by
  rw [OMA.A212496c2.s 24 25 rfl, OMA.A212496c2.v24, OMA.A212496c2.om25]; norm_num

theorem OMA.A212496c2.v26 : OeisA212496.a 26 = 6 := by
  rw [OMA.A212496c2.s 25 26 rfl, OMA.A212496c2.v25, OMA.A212496c2.om26]; norm_num

theorem OMA.A212496c2.v27 : OeisA212496.a 27 = 7 := by
  rw [OMA.A212496c2.s 26 27 rfl, OMA.A212496c2.v26, OMA.A212496c2.om27]; norm_num

theorem OMA.A212496c2.v28 : OeisA212496.a 28 = 6 := by
  rw [OMA.A212496c2.s 27 28 rfl, OMA.A212496c2.v27, OMA.A212496c2.om28]; norm_num

theorem OMA.A212496c2.v29 : OeisA212496.a 29 = 7 := by
  rw [OMA.A212496c2.s 28 29 rfl, OMA.A212496c2.v28, OMA.A212496c2.om29]; norm_num

theorem OMA.A212496c2.v30 : OeisA212496.a 30 = 6 := by
  rw [OMA.A212496c2.s 29 30 rfl, OMA.A212496c2.v29, OMA.A212496c2.om30]; norm_num

theorem OMA.A212496c2.v31 : OeisA212496.a 31 = 7 := by
  rw [OMA.A212496c2.s 30 31 rfl, OMA.A212496c2.v30, OMA.A212496c2.om31]; norm_num

theorem OMA.A212496c2.v32 : OeisA212496.a 32 = 6 := by
  rw [OMA.A212496c2.s 31 32 rfl, OMA.A212496c2.v31, OMA.A212496c2.om32]; norm_num

theorem OMA.A212496c2.v33 : OeisA212496.a 33 = 5 := by
  rw [OMA.A212496c2.s 32 33 rfl, OMA.A212496c2.v32, OMA.A212496c2.om33]; norm_num

theorem OMA.A212496c2.v34 : OeisA212496.a 34 = 6 := by
  rw [OMA.A212496c2.s 33 34 rfl, OMA.A212496c2.v33, OMA.A212496c2.om34]; norm_num

theorem OMA.A212496c2.v35 : OeisA212496.a 35 = 5 := by
  rw [OMA.A212496c2.s 34 35 rfl, OMA.A212496c2.v34, OMA.A212496c2.om35]; norm_num

theorem OMA.A212496c2.v36 : OeisA212496.a 36 = 6 := by
  rw [OMA.A212496c2.s 35 36 rfl, OMA.A212496c2.v35, OMA.A212496c2.om36]; norm_num

theorem OMA.A212496c2.v37 : OeisA212496.a 37 = 7 := by
  rw [OMA.A212496c2.s 36 37 rfl, OMA.A212496c2.v36, OMA.A212496c2.om37]; norm_num

theorem OMA.A212496c2.v38 : OeisA212496.a 38 = 8 := by
  rw [OMA.A212496c2.s 37 38 rfl, OMA.A212496c2.v37, OMA.A212496c2.om38]; norm_num

theorem OMA.A212496c2.v39 : OeisA212496.a 39 = 7 := by
  rw [OMA.A212496c2.s 38 39 rfl, OMA.A212496c2.v38, OMA.A212496c2.om39]; norm_num

theorem OMA.A212496c2.v40 : OeisA212496.a 40 = 8 := by
  rw [OMA.A212496c2.s 39 40 rfl, OMA.A212496c2.v39, OMA.A212496c2.om40]; norm_num

theorem OMA.A212496c2.v41 : OeisA212496.a 41 = 9 := by
  rw [OMA.A212496c2.s 40 41 rfl, OMA.A212496c2.v40, OMA.A212496c2.om41]; norm_num

theorem OMA.A212496c2.v42 : OeisA212496.a 42 = 8 := by
  rw [OMA.A212496c2.s 41 42 rfl, OMA.A212496c2.v41, OMA.A212496c2.om42]; norm_num

theorem OMA.A212496c2.v43 : OeisA212496.a 43 = 9 := by
  rw [OMA.A212496c2.s 42 43 rfl, OMA.A212496c2.v42, OMA.A212496c2.om43]; norm_num

theorem OMA.A212496c2.v44 : OeisA212496.a 44 = 8 := by
  rw [OMA.A212496c2.s 43 44 rfl, OMA.A212496c2.v43, OMA.A212496c2.om44]; norm_num

theorem OMA.A212496c2.v45 : OeisA212496.a 45 = 9 := by
  rw [OMA.A212496c2.s 44 45 rfl, OMA.A212496c2.v44, OMA.A212496c2.om45]; norm_num

theorem OMA.A212496c2.v46 : OeisA212496.a 46 = 10 := by
  rw [OMA.A212496c2.s 45 46 rfl, OMA.A212496c2.v45, OMA.A212496c2.om46]; norm_num

theorem OMA.A212496c2.v47 : OeisA212496.a 47 = 11 := by
  rw [OMA.A212496c2.s 46 47 rfl, OMA.A212496c2.v46, OMA.A212496c2.om47]; norm_num

theorem OMA.A212496c2.v48 : OeisA212496.a 48 = 10 := by
  rw [OMA.A212496c2.s 47 48 rfl, OMA.A212496c2.v47, OMA.A212496c2.om48]; norm_num

theorem OMA.A212496c2.v49 : OeisA212496.a 49 = 9 := by
  rw [OMA.A212496c2.s 48 49 rfl, OMA.A212496c2.v48, OMA.A212496c2.om49]; norm_num

theorem OMA.A212496c2.v50 : OeisA212496.a 50 = 8 := by
  rw [OMA.A212496c2.s 49 50 rfl, OMA.A212496c2.v49, OMA.A212496c2.om50]; norm_num

theorem OMA.A212496c2.v51 : OeisA212496.a 51 = 7 := by
  rw [OMA.A212496c2.s 50 51 rfl, OMA.A212496c2.v50, OMA.A212496c2.om51]; norm_num

theorem OMA.A212496c2.v52 : OeisA212496.a 52 = 6 := by
  rw [OMA.A212496c2.s 51 52 rfl, OMA.A212496c2.v51, OMA.A212496c2.om52]; norm_num

theorem OMA.A212496c2.v53 : OeisA212496.a 53 = 7 := by
  rw [OMA.A212496c2.s 52 53 rfl, OMA.A212496c2.v52, OMA.A212496c2.om53]; norm_num

theorem OMA.A212496c2.v54 : OeisA212496.a 54 = 8 := by
  rw [OMA.A212496c2.s 53 54 rfl, OMA.A212496c2.v53, OMA.A212496c2.om54]; norm_num

theorem OMA.A212496c2.v55 : OeisA212496.a 55 = 7 := by
  rw [OMA.A212496c2.s 54 55 rfl, OMA.A212496c2.v54, OMA.A212496c2.om55]; norm_num

theorem OMA.A212496c2.v56 : OeisA212496.a 56 = 8 := by
  rw [OMA.A212496c2.s 55 56 rfl, OMA.A212496c2.v55, OMA.A212496c2.om56]; norm_num

theorem OMA.A212496c2.v57 : OeisA212496.a 57 = 7 := by
  rw [OMA.A212496c2.s 56 57 rfl, OMA.A212496c2.v56, OMA.A212496c2.om57]; norm_num

theorem OMA.A212496c2.v58 : OeisA212496.a 58 = 8 := by
  rw [OMA.A212496c2.s 57 58 rfl, OMA.A212496c2.v57, OMA.A212496c2.om58]; norm_num

theorem OMA.A212496c2.v59 : OeisA212496.a 59 = 9 := by
  rw [OMA.A212496c2.s 58 59 rfl, OMA.A212496c2.v58, OMA.A212496c2.om59]; norm_num

theorem OMA.A212496c2.v60 : OeisA212496.a 60 = 10 := by
  rw [OMA.A212496c2.s 59 60 rfl, OMA.A212496c2.v59, OMA.A212496c2.om60]; norm_num

theorem OMA.A212496c2.v61 : OeisA212496.a 61 = 11 := by
  rw [OMA.A212496c2.s 60 61 rfl, OMA.A212496c2.v60, OMA.A212496c2.om61]; norm_num

theorem OMA.A212496c2.v62 : OeisA212496.a 62 = 12 := by
  rw [OMA.A212496c2.s 61 62 rfl, OMA.A212496c2.v61, OMA.A212496c2.om62]; norm_num

theorem OMA.A212496c2.v63 : OeisA212496.a 63 = 13 := by
  rw [OMA.A212496c2.s 62 63 rfl, OMA.A212496c2.v62, OMA.A212496c2.om63]; norm_num

theorem OMA.A212496c2.v64 : OeisA212496.a 64 = 14 := by
  rw [OMA.A212496c2.s 63 64 rfl, OMA.A212496c2.v63, OMA.A212496c2.om64]; norm_num

theorem OMA.A212496c2.v65 : OeisA212496.a 65 = 13 := by
  rw [OMA.A212496c2.s 64 65 rfl, OMA.A212496c2.v64, OMA.A212496c2.om65]; norm_num

theorem OMA.A212496c2.v66 : OeisA212496.a 66 = 12 := by
  rw [OMA.A212496c2.s 65 66 rfl, OMA.A212496c2.v65, OMA.A212496c2.om66]; norm_num

theorem OMA.A212496c2.v67 : OeisA212496.a 67 = 13 := by
  rw [OMA.A212496c2.s 66 67 rfl, OMA.A212496c2.v66, OMA.A212496c2.om67]; norm_num

theorem OMA.A212496c2.v68 : OeisA212496.a 68 = 12 := by
  rw [OMA.A212496c2.s 67 68 rfl, OMA.A212496c2.v67, OMA.A212496c2.om68]; norm_num

theorem OMA.A212496c2.v69 : OeisA212496.a 69 = 11 := by
  rw [OMA.A212496c2.s 68 69 rfl, OMA.A212496c2.v68, OMA.A212496c2.om69]; norm_num

theorem OMA.A212496c2.v70 : OeisA212496.a 70 = 10 := by
  rw [OMA.A212496c2.s 69 70 rfl, OMA.A212496c2.v69, OMA.A212496c2.om70]; norm_num

theorem OMA.A212496c2.v71 : OeisA212496.a 71 = 11 := by
  rw [OMA.A212496c2.s 70 71 rfl, OMA.A212496c2.v70, OMA.A212496c2.om71]; norm_num

theorem OMA.A212496c2.v72 : OeisA212496.a 72 = 10 := by
  rw [OMA.A212496c2.s 71 72 rfl, OMA.A212496c2.v71, OMA.A212496c2.om72]; norm_num

theorem OMA.A212496c2.v73 : OeisA212496.a 73 = 11 := by
  rw [OMA.A212496c2.s 72 73 rfl, OMA.A212496c2.v72, OMA.A212496c2.om73]; norm_num

theorem OMA.A212496c2.v74 : OeisA212496.a 74 = 12 := by
  rw [OMA.A212496c2.s 73 74 rfl, OMA.A212496c2.v73, OMA.A212496c2.om74]; norm_num

theorem OMA.A212496c2.v75 : OeisA212496.a 75 = 13 := by
  rw [OMA.A212496c2.s 74 75 rfl, OMA.A212496c2.v74, OMA.A212496c2.om75]; norm_num

theorem OMA.A212496c2.v76 : OeisA212496.a 76 = 12 := by
  rw [OMA.A212496c2.s 75 76 rfl, OMA.A212496c2.v75, OMA.A212496c2.om76]; norm_num

theorem OMA.A212496c2.v77 : OeisA212496.a 77 = 11 := by
  rw [OMA.A212496c2.s 76 77 rfl, OMA.A212496c2.v76, OMA.A212496c2.om77]; norm_num

theorem OMA.A212496c2.v78 : OeisA212496.a 78 = 10 := by
  rw [OMA.A212496c2.s 77 78 rfl, OMA.A212496c2.v77, OMA.A212496c2.om78]; norm_num

theorem OMA.A212496c2.v79 : OeisA212496.a 79 = 11 := by
  rw [OMA.A212496c2.s 78 79 rfl, OMA.A212496c2.v78, OMA.A212496c2.om79]; norm_num

theorem OMA.A212496c2.v80 : OeisA212496.a 80 = 10 := by
  rw [OMA.A212496c2.s 79 80 rfl, OMA.A212496c2.v79, OMA.A212496c2.om80]; norm_num

theorem OMA.A212496c2.v81 : OeisA212496.a 81 = 9 := by
  rw [OMA.A212496c2.s 80 81 rfl, OMA.A212496c2.v80, OMA.A212496c2.om81]; norm_num

theorem OMA.A212496c2.v82 : OeisA212496.a 82 = 10 := by
  rw [OMA.A212496c2.s 81 82 rfl, OMA.A212496c2.v81, OMA.A212496c2.om82]; norm_num

theorem OMA.A212496c2.v83 : OeisA212496.a 83 = 11 := by
  rw [OMA.A212496c2.s 82 83 rfl, OMA.A212496c2.v82, OMA.A212496c2.om83]; norm_num

theorem OMA.A212496c2.v84 : OeisA212496.a 84 = 12 := by
  rw [OMA.A212496c2.s 83 84 rfl, OMA.A212496c2.v83, OMA.A212496c2.om84]; norm_num

theorem OMA.A212496c2.v85 : OeisA212496.a 85 = 11 := by
  rw [OMA.A212496c2.s 84 85 rfl, OMA.A212496c2.v84, OMA.A212496c2.om85]; norm_num

theorem OMA.A212496c2.v86 : OeisA212496.a 86 = 12 := by
  rw [OMA.A212496c2.s 85 86 rfl, OMA.A212496c2.v85, OMA.A212496c2.om86]; norm_num

theorem OMA.A212496c2.v87 : OeisA212496.a 87 = 11 := by
  rw [OMA.A212496c2.s 86 87 rfl, OMA.A212496c2.v86, OMA.A212496c2.om87]; norm_num

theorem OMA.A212496c2.v88 : OeisA212496.a 88 = 12 := by
  rw [OMA.A212496c2.s 87 88 rfl, OMA.A212496c2.v87, OMA.A212496c2.om88]; norm_num

theorem OMA.A212496c2.v89 : OeisA212496.a 89 = 13 := by
  rw [OMA.A212496c2.s 88 89 rfl, OMA.A212496c2.v88, OMA.A212496c2.om89]; norm_num

theorem OMA.A212496c2.v90 : OeisA212496.a 90 = 14 := by
  rw [OMA.A212496c2.s 89 90 rfl, OMA.A212496c2.v89, OMA.A212496c2.om90]; norm_num

theorem OMA.A212496c2.v91 : OeisA212496.a 91 = 13 := by
  rw [OMA.A212496c2.s 90 91 rfl, OMA.A212496c2.v90, OMA.A212496c2.om91]; norm_num

theorem OMA.A212496c2.v92 : OeisA212496.a 92 = 12 := by
  rw [OMA.A212496c2.s 91 92 rfl, OMA.A212496c2.v91, OMA.A212496c2.om92]; norm_num

theorem OMA.A212496c2.v93 : OeisA212496.a 93 = 11 := by
  rw [OMA.A212496c2.s 92 93 rfl, OMA.A212496c2.v92, OMA.A212496c2.om93]; norm_num

theorem OMA.A212496c2.v94 : OeisA212496.a 94 = 12 := by
  rw [OMA.A212496c2.s 93 94 rfl, OMA.A212496c2.v93, OMA.A212496c2.om94]; norm_num

theorem OMA.A212496c2.v95 : OeisA212496.a 95 = 11 := by
  rw [OMA.A212496c2.s 94 95 rfl, OMA.A212496c2.v94, OMA.A212496c2.om95]; norm_num

theorem OMA.A212496c2.v96 : OeisA212496.a 96 = 12 := by
  rw [OMA.A212496c2.s 95 96 rfl, OMA.A212496c2.v95, OMA.A212496c2.om96]; norm_num

theorem OMA.A212496c2.v97 : OeisA212496.a 97 = 13 := by
  rw [OMA.A212496c2.s 96 97 rfl, OMA.A212496c2.v96, OMA.A212496c2.om97]; norm_num

theorem OMA.A212496c2.v98 : OeisA212496.a 98 = 12 := by
  rw [OMA.A212496c2.s 97 98 rfl, OMA.A212496c2.v97, OMA.A212496c2.om98]; norm_num

theorem OMA.A212496c2.v99 : OeisA212496.a 99 = 13 := by
  rw [OMA.A212496c2.s 98 99 rfl, OMA.A212496c2.v98, OMA.A212496c2.om99]; norm_num

theorem OMA.A212496c2.v100 : OeisA212496.a 100 = 14 := by
  rw [OMA.A212496c2.s 99 100 rfl, OMA.A212496c2.v99, OMA.A212496c2.om100]; norm_num

theorem OMA.A212496c2.v101 : OeisA212496.a 101 = 15 := by
  rw [OMA.A212496c2.s 100 101 rfl, OMA.A212496c2.v100, OMA.A212496c2.om101]; norm_num

theorem OMA.A212496c2.v102 : OeisA212496.a 102 = 14 := by
  rw [OMA.A212496c2.s 101 102 rfl, OMA.A212496c2.v101, OMA.A212496c2.om102]; norm_num

theorem OMA.A212496c2.v103 : OeisA212496.a 103 = 15 := by
  rw [OMA.A212496c2.s 102 103 rfl, OMA.A212496c2.v102, OMA.A212496c2.om103]; norm_num

theorem OMA.A212496c2.v104 : OeisA212496.a 104 = 16 := by
  rw [OMA.A212496c2.s 103 104 rfl, OMA.A212496c2.v103, OMA.A212496c2.om104]; norm_num

theorem OMA.A212496c2.v105 : OeisA212496.a 105 = 17 := by
  rw [OMA.A212496c2.s 104 105 rfl, OMA.A212496c2.v104, OMA.A212496c2.om105]; norm_num

theorem OMA.A212496c2.v106 : OeisA212496.a 106 = 18 := by
  rw [OMA.A212496c2.s 105 106 rfl, OMA.A212496c2.v105, OMA.A212496c2.om106]; norm_num

theorem OMA.A212496c2.v107 : OeisA212496.a 107 = 19 := by
  rw [OMA.A212496c2.s 106 107 rfl, OMA.A212496c2.v106, OMA.A212496c2.om107]; norm_num

theorem OMA.A212496c2.v108 : OeisA212496.a 108 = 18 := by
  rw [OMA.A212496c2.s 107 108 rfl, OMA.A212496c2.v107, OMA.A212496c2.om108]; norm_num

theorem OMA.A212496c2.v109 : OeisA212496.a 109 = 19 := by
  rw [OMA.A212496c2.s 108 109 rfl, OMA.A212496c2.v108, OMA.A212496c2.om109]; norm_num

theorem OMA.A212496c2.v110 : OeisA212496.a 110 = 18 := by
  rw [OMA.A212496c2.s 109 110 rfl, OMA.A212496c2.v109, OMA.A212496c2.om110]; norm_num

theorem OMA.A212496c2.v111 : OeisA212496.a 111 = 17 := by
  rw [OMA.A212496c2.s 110 111 rfl, OMA.A212496c2.v110, OMA.A212496c2.om111]; norm_num

theorem OMA.A212496c2.v112 : OeisA212496.a 112 = 16 := by
  rw [OMA.A212496c2.s 111 112 rfl, OMA.A212496c2.v111, OMA.A212496c2.om112]; norm_num

theorem OMA.A212496c2.v113 : OeisA212496.a 113 = 17 := by
  rw [OMA.A212496c2.s 112 113 rfl, OMA.A212496c2.v112, OMA.A212496c2.om113]; norm_num

theorem OMA.A212496c2.v114 : OeisA212496.a 114 = 16 := by
  rw [OMA.A212496c2.s 113 114 rfl, OMA.A212496c2.v113, OMA.A212496c2.om114]; norm_num

theorem OMA.A212496c2.v115 : OeisA212496.a 115 = 15 := by
  rw [OMA.A212496c2.s 114 115 rfl, OMA.A212496c2.v114, OMA.A212496c2.om115]; norm_num

theorem OMA.A212496c2.v116 : OeisA212496.a 116 = 14 := by
  rw [OMA.A212496c2.s 115 116 rfl, OMA.A212496c2.v115, OMA.A212496c2.om116]; norm_num

theorem OMA.A212496c2.v117 : OeisA212496.a 117 = 15 := by
  rw [OMA.A212496c2.s 116 117 rfl, OMA.A212496c2.v116, OMA.A212496c2.om117]; norm_num

theorem OMA.A212496c2.v118 : OeisA212496.a 118 = 16 := by
  rw [OMA.A212496c2.s 117 118 rfl, OMA.A212496c2.v117, OMA.A212496c2.om118]; norm_num

theorem OMA.A212496c2.v119 : OeisA212496.a 119 = 15 := by
  rw [OMA.A212496c2.s 118 119 rfl, OMA.A212496c2.v118, OMA.A212496c2.om119]; norm_num

theorem OMA.A212496c2.v120 : OeisA212496.a 120 = 14 := by
  rw [OMA.A212496c2.s 119 120 rfl, OMA.A212496c2.v119, OMA.A212496c2.om120]; norm_num

theorem OMA.A212496c2.v121 : OeisA212496.a 121 = 13 := by
  rw [OMA.A212496c2.s 120 121 rfl, OMA.A212496c2.v120, OMA.A212496c2.om121]; norm_num

theorem OMA.A212496c2.v122 : OeisA212496.a 122 = 14 := by
  rw [OMA.A212496c2.s 121 122 rfl, OMA.A212496c2.v121, OMA.A212496c2.om122]; norm_num

theorem OMA.A212496c2.v123 : OeisA212496.a 123 = 13 := by
  rw [OMA.A212496c2.s 122 123 rfl, OMA.A212496c2.v122, OMA.A212496c2.om123]; norm_num

theorem OMA.A212496c2.v124 : OeisA212496.a 124 = 12 := by
  rw [OMA.A212496c2.s 123 124 rfl, OMA.A212496c2.v123, OMA.A212496c2.om124]; norm_num

theorem OMA.A212496c2.v125 : OeisA212496.a 125 = 13 := by
  rw [OMA.A212496c2.s 124 125 rfl, OMA.A212496c2.v124, OMA.A212496c2.om125]; norm_num

theorem OMA.A212496c2.v126 : OeisA212496.a 126 = 14 := by
  rw [OMA.A212496c2.s 125 126 rfl, OMA.A212496c2.v125, OMA.A212496c2.om126]; norm_num

theorem OMA.A212496c2.v127 : OeisA212496.a 127 = 15 := by
  rw [OMA.A212496c2.s 126 127 rfl, OMA.A212496c2.v126, OMA.A212496c2.om127]; norm_num

theorem OMA.A212496c2.v128 : OeisA212496.a 128 = 14 := by
  rw [OMA.A212496c2.s 127 128 rfl, OMA.A212496c2.v127, OMA.A212496c2.om128]; norm_num

theorem OMA.A212496c2.v129 : OeisA212496.a 129 = 13 := by
  rw [OMA.A212496c2.s 128 129 rfl, OMA.A212496c2.v128, OMA.A212496c2.om129]; norm_num

theorem OMA.A212496c2.v130 : OeisA212496.a 130 = 12 := by
  rw [OMA.A212496c2.s 129 130 rfl, OMA.A212496c2.v129, OMA.A212496c2.om130]; norm_num

theorem OMA.A212496c2.v131 : OeisA212496.a 131 = 13 := by
  rw [OMA.A212496c2.s 130 131 rfl, OMA.A212496c2.v130, OMA.A212496c2.om131]; norm_num

theorem OMA.A212496c2.v132 : OeisA212496.a 132 = 14 := by
  rw [OMA.A212496c2.s 131 132 rfl, OMA.A212496c2.v131, OMA.A212496c2.om132]; norm_num

theorem OMA.A212496c2.v133 : OeisA212496.a 133 = 13 := by
  rw [OMA.A212496c2.s 132 133 rfl, OMA.A212496c2.v132, OMA.A212496c2.om133]; norm_num

theorem OMA.A212496c2.v134 : OeisA212496.a 134 = 14 := by
  rw [OMA.A212496c2.s 133 134 rfl, OMA.A212496c2.v133, OMA.A212496c2.om134]; norm_num

theorem OMA.A212496c2.v135 : OeisA212496.a 135 = 13 := by
  rw [OMA.A212496c2.s 134 135 rfl, OMA.A212496c2.v134, OMA.A212496c2.om135]; norm_num

theorem OMA.A212496c2.v136 : OeisA212496.a 136 = 14 := by
  rw [OMA.A212496c2.s 135 136 rfl, OMA.A212496c2.v135, OMA.A212496c2.om136]; norm_num

theorem OMA.A212496c2.v137 : OeisA212496.a 137 = 15 := by
  rw [OMA.A212496c2.s 136 137 rfl, OMA.A212496c2.v136, OMA.A212496c2.om137]; norm_num

theorem OMA.A212496c2.v138 : OeisA212496.a 138 = 14 := by
  rw [OMA.A212496c2.s 137 138 rfl, OMA.A212496c2.v137, OMA.A212496c2.om138]; norm_num

theorem OMA.A212496c2.v139 : OeisA212496.a 139 = 15 := by
  rw [OMA.A212496c2.s 138 139 rfl, OMA.A212496c2.v138, OMA.A212496c2.om139]; norm_num

theorem OMA.A212496c2.v140 : OeisA212496.a 140 = 16 := by
  rw [OMA.A212496c2.s 139 140 rfl, OMA.A212496c2.v139, OMA.A212496c2.om140]; norm_num

theorem OMA.A212496c2.v141 : OeisA212496.a 141 = 15 := by
  rw [OMA.A212496c2.s 140 141 rfl, OMA.A212496c2.v140, OMA.A212496c2.om141]; norm_num

theorem OMA.A212496c2.v142 : OeisA212496.a 142 = 16 := by
  rw [OMA.A212496c2.s 141 142 rfl, OMA.A212496c2.v141, OMA.A212496c2.om142]; norm_num

theorem OMA.A212496c2.v143 : OeisA212496.a 143 = 15 := by
  rw [OMA.A212496c2.s 142 143 rfl, OMA.A212496c2.v142, OMA.A212496c2.om143]; norm_num

theorem OMA.A212496c2.v144 : OeisA212496.a 144 = 16 := by
  rw [OMA.A212496c2.s 143 144 rfl, OMA.A212496c2.v143, OMA.A212496c2.om144]; norm_num

theorem OMA.A212496c2.v145 : OeisA212496.a 145 = 15 := by
  rw [OMA.A212496c2.s 144 145 rfl, OMA.A212496c2.v144, OMA.A212496c2.om145]; norm_num

theorem OMA.A212496c2.v146 : OeisA212496.a 146 = 16 := by
  rw [OMA.A212496c2.s 145 146 rfl, OMA.A212496c2.v145, OMA.A212496c2.om146]; norm_num

theorem OMA.A212496c2.v147 : OeisA212496.a 147 = 17 := by
  rw [OMA.A212496c2.s 146 147 rfl, OMA.A212496c2.v146, OMA.A212496c2.om147]; norm_num

theorem OMA.A212496c2.v148 : OeisA212496.a 148 = 16 := by
  rw [OMA.A212496c2.s 147 148 rfl, OMA.A212496c2.v147, OMA.A212496c2.om148]; norm_num

theorem OMA.A212496c2.v149 : OeisA212496.a 149 = 17 := by
  rw [OMA.A212496c2.s 148 149 rfl, OMA.A212496c2.v148, OMA.A212496c2.om149]; norm_num

theorem OMA.A212496c2.v150 : OeisA212496.a 150 = 18 := by
  rw [OMA.A212496c2.s 149 150 rfl, OMA.A212496c2.v149, OMA.A212496c2.om150]; norm_num

theorem OMA.A212496c2.v151 : OeisA212496.a 151 = 19 := by
  rw [OMA.A212496c2.s 150 151 rfl, OMA.A212496c2.v150, OMA.A212496c2.om151]; norm_num

theorem OMA.A212496c2.v152 : OeisA212496.a 152 = 20 := by
  rw [OMA.A212496c2.s 151 152 rfl, OMA.A212496c2.v151, OMA.A212496c2.om152]; norm_num

theorem OMA.A212496c2.v153 : OeisA212496.a 153 = 21 := by
  rw [OMA.A212496c2.s 152 153 rfl, OMA.A212496c2.v152, OMA.A212496c2.om153]; norm_num

theorem OMA.A212496c2.v154 : OeisA212496.a 154 = 20 := by
  rw [OMA.A212496c2.s 153 154 rfl, OMA.A212496c2.v153, OMA.A212496c2.om154]; norm_num

theorem OMA.A212496c2.v155 : OeisA212496.a 155 = 19 := by
  rw [OMA.A212496c2.s 154 155 rfl, OMA.A212496c2.v154, OMA.A212496c2.om155]; norm_num

theorem OMA.A212496c2.v156 : OeisA212496.a 156 = 20 := by
  rw [OMA.A212496c2.s 155 156 rfl, OMA.A212496c2.v155, OMA.A212496c2.om156]; norm_num

theorem OMA.A212496c2.v157 : OeisA212496.a 157 = 21 := by
  rw [OMA.A212496c2.s 156 157 rfl, OMA.A212496c2.v156, OMA.A212496c2.om157]; norm_num

theorem OMA.A212496c2.v158 : OeisA212496.a 158 = 22 := by
  rw [OMA.A212496c2.s 157 158 rfl, OMA.A212496c2.v157, OMA.A212496c2.om158]; norm_num

theorem OMA.A212496c2.v159 : OeisA212496.a 159 = 21 := by
  rw [OMA.A212496c2.s 158 159 rfl, OMA.A212496c2.v158, OMA.A212496c2.om159]; norm_num

theorem OMA.A212496c2.v160 : OeisA212496.a 160 = 22 := by
  rw [OMA.A212496c2.s 159 160 rfl, OMA.A212496c2.v159, OMA.A212496c2.om160]; norm_num

theorem OMA.A212496c2.v161 : OeisA212496.a 161 = 21 := by
  rw [OMA.A212496c2.s 160 161 rfl, OMA.A212496c2.v160, OMA.A212496c2.om161]; norm_num

theorem OMA.A212496c2.v162 : OeisA212496.a 162 = 20 := by
  rw [OMA.A212496c2.s 161 162 rfl, OMA.A212496c2.v161, OMA.A212496c2.om162]; norm_num

theorem OMA.A212496c2.v163 : OeisA212496.a 163 = 21 := by
  rw [OMA.A212496c2.s 162 163 rfl, OMA.A212496c2.v162, OMA.A212496c2.om163]; norm_num

theorem OMA.A212496c2.v164 : OeisA212496.a 164 = 20 := by
  rw [OMA.A212496c2.s 163 164 rfl, OMA.A212496c2.v163, OMA.A212496c2.om164]; norm_num

theorem OMA.A212496c2.v165 : OeisA212496.a 165 = 21 := by
  rw [OMA.A212496c2.s 164 165 rfl, OMA.A212496c2.v164, OMA.A212496c2.om165]; norm_num

theorem OMA.A212496c2.v166 : OeisA212496.a 166 = 22 := by
  rw [OMA.A212496c2.s 165 166 rfl, OMA.A212496c2.v165, OMA.A212496c2.om166]; norm_num

theorem OMA.A212496c2.v167 : OeisA212496.a 167 = 23 := by
  rw [OMA.A212496c2.s 166 167 rfl, OMA.A212496c2.v166, OMA.A212496c2.om167]; norm_num

theorem OMA.A212496c2.v168 : OeisA212496.a 168 = 22 := by
  rw [OMA.A212496c2.s 167 168 rfl, OMA.A212496c2.v167, OMA.A212496c2.om168]; norm_num

theorem OMA.A212496c2.v169 : OeisA212496.a 169 = 21 := by
  rw [OMA.A212496c2.s 168 169 rfl, OMA.A212496c2.v168, OMA.A212496c2.om169]; norm_num

theorem OMA.A212496c2.v170 : OeisA212496.a 170 = 20 := by
  rw [OMA.A212496c2.s 169 170 rfl, OMA.A212496c2.v169, OMA.A212496c2.om170]; norm_num

theorem OMA.A212496c2.v171 : OeisA212496.a 171 = 21 := by
  rw [OMA.A212496c2.s 170 171 rfl, OMA.A212496c2.v170, OMA.A212496c2.om171]; norm_num

theorem OMA.A212496c2.v172 : OeisA212496.a 172 = 20 := by
  rw [OMA.A212496c2.s 171 172 rfl, OMA.A212496c2.v171, OMA.A212496c2.om172]; norm_num

theorem OMA.A212496c2.v173 : OeisA212496.a 173 = 21 := by
  rw [OMA.A212496c2.s 172 173 rfl, OMA.A212496c2.v172, OMA.A212496c2.om173]; norm_num

theorem OMA.A212496c2.v174 : OeisA212496.a 174 = 20 := by
  rw [OMA.A212496c2.s 173 174 rfl, OMA.A212496c2.v173, OMA.A212496c2.om174]; norm_num

theorem OMA.A212496c2.v175 : OeisA212496.a 175 = 21 := by
  rw [OMA.A212496c2.s 174 175 rfl, OMA.A212496c2.v174, OMA.A212496c2.om175]; norm_num

theorem OMA.A212496c2.v176 : OeisA212496.a 176 = 20 := by
  rw [OMA.A212496c2.s 175 176 rfl, OMA.A212496c2.v175, OMA.A212496c2.om176]; norm_num

theorem OMA.A212496c2.v177 : OeisA212496.a 177 = 19 := by
  rw [OMA.A212496c2.s 176 177 rfl, OMA.A212496c2.v176, OMA.A212496c2.om177]; norm_num

theorem OMA.A212496c2.v178 : OeisA212496.a 178 = 20 := by
  rw [OMA.A212496c2.s 177 178 rfl, OMA.A212496c2.v177, OMA.A212496c2.om178]; norm_num

theorem OMA.A212496c2.v179 : OeisA212496.a 179 = 21 := by
  rw [OMA.A212496c2.s 178 179 rfl, OMA.A212496c2.v178, OMA.A212496c2.om179]; norm_num

theorem OMA.A212496c2.v180 : OeisA212496.a 180 = 20 := by
  rw [OMA.A212496c2.s 179 180 rfl, OMA.A212496c2.v179, OMA.A212496c2.om180]; norm_num

theorem OMA.A212496c2.v181 : OeisA212496.a 181 = 21 := by
  rw [OMA.A212496c2.s 180 181 rfl, OMA.A212496c2.v180, OMA.A212496c2.om181]; norm_num

theorem OMA.A212496c2.v182 : OeisA212496.a 182 = 20 := by
  rw [OMA.A212496c2.s 181 182 rfl, OMA.A212496c2.v181, OMA.A212496c2.om182]; norm_num

theorem OMA.A212496c2.v183 : OeisA212496.a 183 = 19 := by
  rw [OMA.A212496c2.s 182 183 rfl, OMA.A212496c2.v182, OMA.A212496c2.om183]; norm_num

theorem OMA.A212496c2.v184 : OeisA212496.a 184 = 20 := by
  rw [OMA.A212496c2.s 183 184 rfl, OMA.A212496c2.v183, OMA.A212496c2.om184]; norm_num

theorem OMA.A212496c2.v185 : OeisA212496.a 185 = 19 := by
  rw [OMA.A212496c2.s 184 185 rfl, OMA.A212496c2.v184, OMA.A212496c2.om185]; norm_num

theorem OMA.A212496c2.v186 : OeisA212496.a 186 = 18 := by
  rw [OMA.A212496c2.s 185 186 rfl, OMA.A212496c2.v185, OMA.A212496c2.om186]; norm_num

theorem OMA.A212496c2.v187 : OeisA212496.a 187 = 17 := by
  rw [OMA.A212496c2.s 186 187 rfl, OMA.A212496c2.v186, OMA.A212496c2.om187]; norm_num

theorem OMA.A212496c2.v188 : OeisA212496.a 188 = 16 := by
  rw [OMA.A212496c2.s 187 188 rfl, OMA.A212496c2.v187, OMA.A212496c2.om188]; norm_num

theorem OMA.A212496c2.v189 : OeisA212496.a 189 = 15 := by
  rw [OMA.A212496c2.s 188 189 rfl, OMA.A212496c2.v188, OMA.A212496c2.om189]; norm_num

theorem OMA.A212496c2.v190 : OeisA212496.a 190 = 14 := by
  rw [OMA.A212496c2.s 189 190 rfl, OMA.A212496c2.v189, OMA.A212496c2.om190]; norm_num

theorem OMA.A212496c2.v191 : OeisA212496.a 191 = 15 := by
  rw [OMA.A212496c2.s 190 191 rfl, OMA.A212496c2.v190, OMA.A212496c2.om191]; norm_num

theorem OMA.A212496c2.v192 : OeisA212496.a 192 = 14 := by
  rw [OMA.A212496c2.s 191 192 rfl, OMA.A212496c2.v191, OMA.A212496c2.om192]; norm_num

theorem OMA.A212496c2.v193 : OeisA212496.a 193 = 15 := by
  rw [OMA.A212496c2.s 192 193 rfl, OMA.A212496c2.v192, OMA.A212496c2.om193]; norm_num

theorem OMA.A212496c2.v194 : OeisA212496.a 194 = 16 := by
  rw [OMA.A212496c2.s 193 194 rfl, OMA.A212496c2.v193, OMA.A212496c2.om194]; norm_num

theorem OMA.A212496c2.v195 : OeisA212496.a 195 = 17 := by
  rw [OMA.A212496c2.s 194 195 rfl, OMA.A212496c2.v194, OMA.A212496c2.om195]; norm_num

theorem OMA.A212496c2.v196 : OeisA212496.a 196 = 18 := by
  rw [OMA.A212496c2.s 195 196 rfl, OMA.A212496c2.v195, OMA.A212496c2.om196]; norm_num

theorem OMA.A212496c2.v197 : OeisA212496.a 197 = 19 := by
  rw [OMA.A212496c2.s 196 197 rfl, OMA.A212496c2.v196, OMA.A212496c2.om197]; norm_num

theorem OMA.A212496c2.v198 : OeisA212496.a 198 = 20 := by
  rw [OMA.A212496c2.s 197 198 rfl, OMA.A212496c2.v197, OMA.A212496c2.om198]; norm_num

theorem OMA.A212496c2.v199 : OeisA212496.a 199 = 21 := by
  rw [OMA.A212496c2.s 198 199 rfl, OMA.A212496c2.v198, OMA.A212496c2.om199]; norm_num

theorem OMA.A212496c2.v200 : OeisA212496.a 200 = 20 := by
  rw [OMA.A212496c2.s 199 200 rfl, OMA.A212496c2.v199, OMA.A212496c2.om200]; norm_num

theorem OMA.A212496c2.v201 : OeisA212496.a 201 = 19 := by
  rw [OMA.A212496c2.s 200 201 rfl, OMA.A212496c2.v200, OMA.A212496c2.om201]; norm_num

theorem OMA.A212496c2.v202 : OeisA212496.a 202 = 20 := by
  rw [OMA.A212496c2.s 201 202 rfl, OMA.A212496c2.v201, OMA.A212496c2.om202]; norm_num

theorem OMA.A212496c2.v203 : OeisA212496.a 203 = 19 := by
  rw [OMA.A212496c2.s 202 203 rfl, OMA.A212496c2.v202, OMA.A212496c2.om203]; norm_num

theorem OMA.A212496c2.v204 : OeisA212496.a 204 = 20 := by
  rw [OMA.A212496c2.s 203 204 rfl, OMA.A212496c2.v203, OMA.A212496c2.om204]; norm_num

theorem OMA.A212496c2.v205 : OeisA212496.a 205 = 19 := by
  rw [OMA.A212496c2.s 204 205 rfl, OMA.A212496c2.v204, OMA.A212496c2.om205]; norm_num

theorem OMA.A212496c2.v206 : OeisA212496.a 206 = 20 := by
  rw [OMA.A212496c2.s 205 206 rfl, OMA.A212496c2.v205, OMA.A212496c2.om206]; norm_num

theorem OMA.A212496c2.v207 : OeisA212496.a 207 = 21 := by
  rw [OMA.A212496c2.s 206 207 rfl, OMA.A212496c2.v206, OMA.A212496c2.om207]; norm_num

theorem OMA.A212496c2.v208 : OeisA212496.a 208 = 20 := by
  rw [OMA.A212496c2.s 207 208 rfl, OMA.A212496c2.v207, OMA.A212496c2.om208]; norm_num

theorem OMA.A212496c2.v209 : OeisA212496.a 209 = 19 := by
  rw [OMA.A212496c2.s 208 209 rfl, OMA.A212496c2.v208, OMA.A212496c2.om209]; norm_num

theorem OMA.A212496c2.v210 : OeisA212496.a 210 = 20 := by
  rw [OMA.A212496c2.s 209 210 rfl, OMA.A212496c2.v209, OMA.A212496c2.om210]; norm_num

theorem OMA.A212496c2.v211 : OeisA212496.a 211 = 21 := by
  rw [OMA.A212496c2.s 210 211 rfl, OMA.A212496c2.v210, OMA.A212496c2.om211]; norm_num

theorem OMA.A212496c2.v212 : OeisA212496.a 212 = 20 := by
  rw [OMA.A212496c2.s 211 212 rfl, OMA.A212496c2.v211, OMA.A212496c2.om212]; norm_num

theorem OMA.A212496c2.v213 : OeisA212496.a 213 = 19 := by
  rw [OMA.A212496c2.s 212 213 rfl, OMA.A212496c2.v212, OMA.A212496c2.om213]; norm_num

theorem OMA.A212496c2.v214 : OeisA212496.a 214 = 20 := by
  rw [OMA.A212496c2.s 213 214 rfl, OMA.A212496c2.v213, OMA.A212496c2.om214]; norm_num

theorem OMA.A212496c2.v215 : OeisA212496.a 215 = 19 := by
  rw [OMA.A212496c2.s 214 215 rfl, OMA.A212496c2.v214, OMA.A212496c2.om215]; norm_num

theorem OMA.A212496c2.v216 : OeisA212496.a 216 = 20 := by
  rw [OMA.A212496c2.s 215 216 rfl, OMA.A212496c2.v215, OMA.A212496c2.om216]; norm_num

theorem OMA.A212496c2.v217 : OeisA212496.a 217 = 19 := by
  rw [OMA.A212496c2.s 216 217 rfl, OMA.A212496c2.v216, OMA.A212496c2.om217]; norm_num

theorem OMA.A212496c2.v218 : OeisA212496.a 218 = 20 := by
  rw [OMA.A212496c2.s 217 218 rfl, OMA.A212496c2.v217, OMA.A212496c2.om218]; norm_num

theorem OMA.A212496c2.v219 : OeisA212496.a 219 = 19 := by
  rw [OMA.A212496c2.s 218 219 rfl, OMA.A212496c2.v218, OMA.A212496c2.om219]; norm_num

theorem OMA.A212496c2.v220 : OeisA212496.a 220 = 20 := by
  rw [OMA.A212496c2.s 219 220 rfl, OMA.A212496c2.v219, OMA.A212496c2.om220]; norm_num

theorem OMA.A212496c2.v221 : OeisA212496.a 221 = 19 := by
  rw [OMA.A212496c2.s 220 221 rfl, OMA.A212496c2.v220, OMA.A212496c2.om221]; norm_num

theorem OMA.A212496c2.v222 : OeisA212496.a 222 = 18 := by
  rw [OMA.A212496c2.s 221 222 rfl, OMA.A212496c2.v221, OMA.A212496c2.om222]; norm_num

theorem OMA.A212496c2.v223 : OeisA212496.a 223 = 19 := by
  rw [OMA.A212496c2.s 222 223 rfl, OMA.A212496c2.v222, OMA.A212496c2.om223]; norm_num

theorem OMA.A212496c2.v224 : OeisA212496.a 224 = 20 := by
  rw [OMA.A212496c2.s 223 224 rfl, OMA.A212496c2.v223, OMA.A212496c2.om224]; norm_num

theorem OMA.A212496c2.v225 : OeisA212496.a 225 = 19 := by
  rw [OMA.A212496c2.s 224 225 rfl, OMA.A212496c2.v224, OMA.A212496c2.om225]; norm_num

theorem OMA.A212496c2.v226 : OeisA212496.a 226 = 20 := by
  rw [OMA.A212496c2.s 225 226 rfl, OMA.A212496c2.v225, OMA.A212496c2.om226]; norm_num

theorem OMA.A212496c2.v227 : OeisA212496.a 227 = 21 := by
  rw [OMA.A212496c2.s 226 227 rfl, OMA.A212496c2.v226, OMA.A212496c2.om227]; norm_num

theorem OMA.A212496c2.v228 : OeisA212496.a 228 = 22 := by
  rw [OMA.A212496c2.s 227 228 rfl, OMA.A212496c2.v227, OMA.A212496c2.om228]; norm_num

theorem OMA.A212496c2.v229 : OeisA212496.a 229 = 23 := by
  rw [OMA.A212496c2.s 228 229 rfl, OMA.A212496c2.v228, OMA.A212496c2.om229]; norm_num

theorem OMA.A212496c2.v230 : OeisA212496.a 230 = 22 := by
  rw [OMA.A212496c2.s 229 230 rfl, OMA.A212496c2.v229, OMA.A212496c2.om230]; norm_num

theorem OMA.A212496c2.v231 : OeisA212496.a 231 = 23 := by
  rw [OMA.A212496c2.s 230 231 rfl, OMA.A212496c2.v230, OMA.A212496c2.om231]; norm_num

theorem OMA.A212496c2.v232 : OeisA212496.a 232 = 24 := by
  rw [OMA.A212496c2.s 231 232 rfl, OMA.A212496c2.v231, OMA.A212496c2.om232]; norm_num

theorem OMA.A212496c2.v233 : OeisA212496.a 233 = 25 := by
  rw [OMA.A212496c2.s 232 233 rfl, OMA.A212496c2.v232, OMA.A212496c2.om233]; norm_num

theorem OMA.A212496c2.v234 : OeisA212496.a 234 = 26 := by
  rw [OMA.A212496c2.s 233 234 rfl, OMA.A212496c2.v233, OMA.A212496c2.om234]; norm_num

theorem OMA.A212496c2.v235 : OeisA212496.a 235 = 25 := by
  rw [OMA.A212496c2.s 234 235 rfl, OMA.A212496c2.v234, OMA.A212496c2.om235]; norm_num

theorem OMA.A212496c2.v236 : OeisA212496.a 236 = 24 := by
  rw [OMA.A212496c2.s 235 236 rfl, OMA.A212496c2.v235, OMA.A212496c2.om236]; norm_num

theorem OMA.A212496c2.v237 : OeisA212496.a 237 = 23 := by
  rw [OMA.A212496c2.s 236 237 rfl, OMA.A212496c2.v236, OMA.A212496c2.om237]; norm_num

theorem OMA.A212496c2.v238 : OeisA212496.a 238 = 22 := by
  rw [OMA.A212496c2.s 237 238 rfl, OMA.A212496c2.v237, OMA.A212496c2.om238]; norm_num

theorem OMA.A212496c2.v239 : OeisA212496.a 239 = 23 := by
  rw [OMA.A212496c2.s 238 239 rfl, OMA.A212496c2.v238, OMA.A212496c2.om239]; norm_num

theorem OMA.A212496c2.v240 : OeisA212496.a 240 = 24 := by
  rw [OMA.A212496c2.s 239 240 rfl, OMA.A212496c2.v239, OMA.A212496c2.om240]; norm_num

theorem OMA.A212496c2.v241 : OeisA212496.a 241 = 25 := by
  rw [OMA.A212496c2.s 240 241 rfl, OMA.A212496c2.v240, OMA.A212496c2.om241]; norm_num

theorem OMA.A212496c2.v242 : OeisA212496.a 242 = 24 := by
  rw [OMA.A212496c2.s 241 242 rfl, OMA.A212496c2.v241, OMA.A212496c2.om242]; norm_num

theorem OMA.A212496c2.v243 : OeisA212496.a 243 = 25 := by
  rw [OMA.A212496c2.s 242 243 rfl, OMA.A212496c2.v242, OMA.A212496c2.om243]; norm_num

theorem OMA.A212496c2.v244 : OeisA212496.a 244 = 24 := by
  rw [OMA.A212496c2.s 243 244 rfl, OMA.A212496c2.v243, OMA.A212496c2.om244]; norm_num

theorem OMA.A212496c2.v245 : OeisA212496.a 245 = 25 := by
  rw [OMA.A212496c2.s 244 245 rfl, OMA.A212496c2.v244, OMA.A212496c2.om245]; norm_num

theorem OMA.A212496c2.v246 : OeisA212496.a 246 = 24 := by
  rw [OMA.A212496c2.s 245 246 rfl, OMA.A212496c2.v245, OMA.A212496c2.om246]; norm_num

theorem OMA.A212496c2.v247 : OeisA212496.a 247 = 23 := by
  rw [OMA.A212496c2.s 246 247 rfl, OMA.A212496c2.v246, OMA.A212496c2.om247]; norm_num

theorem OMA.A212496c2.v248 : OeisA212496.a 248 = 24 := by
  rw [OMA.A212496c2.s 247 248 rfl, OMA.A212496c2.v247, OMA.A212496c2.om248]; norm_num

theorem OMA.A212496c2.v249 : OeisA212496.a 249 = 23 := by
  rw [OMA.A212496c2.s 248 249 rfl, OMA.A212496c2.v248, OMA.A212496c2.om249]; norm_num

theorem OMA.A212496c2.v250 : OeisA212496.a 250 = 24 := by
  rw [OMA.A212496c2.s 249 250 rfl, OMA.A212496c2.v249, OMA.A212496c2.om250]; norm_num

theorem OMA.A212496c2.v251 : OeisA212496.a 251 = 25 := by
  rw [OMA.A212496c2.s 250 251 rfl, OMA.A212496c2.v250, OMA.A212496c2.om251]; norm_num

theorem OMA.A212496c2.v252 : OeisA212496.a 252 = 24 := by
  rw [OMA.A212496c2.s 251 252 rfl, OMA.A212496c2.v251, OMA.A212496c2.om252]; norm_num

theorem OMA.A212496c2.v253 : OeisA212496.a 253 = 23 := by
  rw [OMA.A212496c2.s 252 253 rfl, OMA.A212496c2.v252, OMA.A212496c2.om253]; norm_num

theorem OMA.A212496c2.v254 : OeisA212496.a 254 = 24 := by
  rw [OMA.A212496c2.s 253 254 rfl, OMA.A212496c2.v253, OMA.A212496c2.om254]; norm_num

theorem OMA.A212496c2.v255 : OeisA212496.a 255 = 25 := by
  rw [OMA.A212496c2.s 254 255 rfl, OMA.A212496c2.v254, OMA.A212496c2.om255]; norm_num

theorem OMA.A212496c2.v256 : OeisA212496.a 256 = 26 := by
  rw [OMA.A212496c2.s 255 256 rfl, OMA.A212496c2.v255, OMA.A212496c2.om256]; norm_num

theorem OMA.A212496c2.v257 : OeisA212496.a 257 = 27 := by
  rw [OMA.A212496c2.s 256 257 rfl, OMA.A212496c2.v256, OMA.A212496c2.om257]; norm_num

theorem OMA.A212496c2.v258 : OeisA212496.a 258 = 26 := by
  rw [OMA.A212496c2.s 257 258 rfl, OMA.A212496c2.v257, OMA.A212496c2.om258]; norm_num

theorem OMA.A212496c2.v259 : OeisA212496.a 259 = 25 := by
  rw [OMA.A212496c2.s 258 259 rfl, OMA.A212496c2.v258, OMA.A212496c2.om259]; norm_num

theorem OMA.A212496c2.v260 : OeisA212496.a 260 = 26 := by
  rw [OMA.A212496c2.s 259 260 rfl, OMA.A212496c2.v259, OMA.A212496c2.om260]; norm_num

theorem OMA.A212496c2.v261 : OeisA212496.a 261 = 27 := by
  rw [OMA.A212496c2.s 260 261 rfl, OMA.A212496c2.v260, OMA.A212496c2.om261]; norm_num

theorem OMA.A212496c2.v262 : OeisA212496.a 262 = 28 := by
  rw [OMA.A212496c2.s 261 262 rfl, OMA.A212496c2.v261, OMA.A212496c2.om262]; norm_num

theorem OMA.A212496c2.v263 : OeisA212496.a 263 = 29 := by
  rw [OMA.A212496c2.s 262 263 rfl, OMA.A212496c2.v262, OMA.A212496c2.om263]; norm_num

theorem OMA.A212496c2.v264 : OeisA212496.a 264 = 28 := by
  rw [OMA.A212496c2.s 263 264 rfl, OMA.A212496c2.v263, OMA.A212496c2.om264]; norm_num

theorem OMA.A212496c2.v265 : OeisA212496.a 265 = 27 := by
  rw [OMA.A212496c2.s 264 265 rfl, OMA.A212496c2.v264, OMA.A212496c2.om265]; norm_num

theorem OMA.A212496c2.v266 : OeisA212496.a 266 = 26 := by
  rw [OMA.A212496c2.s 265 266 rfl, OMA.A212496c2.v265, OMA.A212496c2.om266]; norm_num

theorem OMA.A212496c2.v267 : OeisA212496.a 267 = 25 := by
  rw [OMA.A212496c2.s 266 267 rfl, OMA.A212496c2.v266, OMA.A212496c2.om267]; norm_num

theorem OMA.A212496c2.v268 : OeisA212496.a 268 = 24 := by
  rw [OMA.A212496c2.s 267 268 rfl, OMA.A212496c2.v267, OMA.A212496c2.om268]; norm_num

theorem OMA.A212496c2.v269 : OeisA212496.a 269 = 25 := by
  rw [OMA.A212496c2.s 268 269 rfl, OMA.A212496c2.v268, OMA.A212496c2.om269]; norm_num

theorem OMA.A212496c2.v270 : OeisA212496.a 270 = 24 := by
  rw [OMA.A212496c2.s 269 270 rfl, OMA.A212496c2.v269, OMA.A212496c2.om270]; norm_num

theorem OMA.A212496c2.v271 : OeisA212496.a 271 = 25 := by
  rw [OMA.A212496c2.s 270 271 rfl, OMA.A212496c2.v270, OMA.A212496c2.om271]; norm_num

theorem OMA.A212496c2.v272 : OeisA212496.a 272 = 24 := by
  rw [OMA.A212496c2.s 271 272 rfl, OMA.A212496c2.v271, OMA.A212496c2.om272]; norm_num

theorem OMA.A212496c2.v273 : OeisA212496.a 273 = 25 := by
  rw [OMA.A212496c2.s 272 273 rfl, OMA.A212496c2.v272, OMA.A212496c2.om273]; norm_num

theorem OMA.A212496c2.v274 : OeisA212496.a 274 = 26 := by
  rw [OMA.A212496c2.s 273 274 rfl, OMA.A212496c2.v273, OMA.A212496c2.om274]; norm_num

theorem OMA.A212496c2.v275 : OeisA212496.a 275 = 27 := by
  rw [OMA.A212496c2.s 274 275 rfl, OMA.A212496c2.v274, OMA.A212496c2.om275]; norm_num

theorem OMA.A212496c2.v276 : OeisA212496.a 276 = 28 := by
  rw [OMA.A212496c2.s 275 276 rfl, OMA.A212496c2.v275, OMA.A212496c2.om276]; norm_num

theorem OMA.A212496c2.v277 : OeisA212496.a 277 = 29 := by
  rw [OMA.A212496c2.s 276 277 rfl, OMA.A212496c2.v276, OMA.A212496c2.om277]; norm_num

theorem OMA.A212496c2.v278 : OeisA212496.a 278 = 30 := by
  rw [OMA.A212496c2.s 277 278 rfl, OMA.A212496c2.v277, OMA.A212496c2.om278]; norm_num

theorem OMA.A212496c2.v279 : OeisA212496.a 279 = 31 := by
  rw [OMA.A212496c2.s 278 279 rfl, OMA.A212496c2.v278, OMA.A212496c2.om279]; norm_num

theorem OMA.A212496c2.v280 : OeisA212496.a 280 = 30 := by
  rw [OMA.A212496c2.s 279 280 rfl, OMA.A212496c2.v279, OMA.A212496c2.om280]; norm_num

theorem OMA.A212496c2.v281 : OeisA212496.a 281 = 31 := by
  rw [OMA.A212496c2.s 280 281 rfl, OMA.A212496c2.v280, OMA.A212496c2.om281]; norm_num

theorem OMA.A212496c2.v282 : OeisA212496.a 282 = 30 := by
  rw [OMA.A212496c2.s 281 282 rfl, OMA.A212496c2.v281, OMA.A212496c2.om282]; norm_num

theorem OMA.A212496c2.v283 : OeisA212496.a 283 = 31 := by
  rw [OMA.A212496c2.s 282 283 rfl, OMA.A212496c2.v282, OMA.A212496c2.om283]; norm_num

theorem OMA.A212496c2.v284 : OeisA212496.a 284 = 30 := by
  rw [OMA.A212496c2.s 283 284 rfl, OMA.A212496c2.v283, OMA.A212496c2.om284]; norm_num

theorem OMA.A212496c2.v285 : OeisA212496.a 285 = 31 := by
  rw [OMA.A212496c2.s 284 285 rfl, OMA.A212496c2.v284, OMA.A212496c2.om285]; norm_num

theorem OMA.A212496c2.v286 : OeisA212496.a 286 = 30 := by
  rw [OMA.A212496c2.s 285 286 rfl, OMA.A212496c2.v285, OMA.A212496c2.om286]; norm_num

theorem OMA.A212496c2.v287 : OeisA212496.a 287 = 29 := by
  rw [OMA.A212496c2.s 286 287 rfl, OMA.A212496c2.v286, OMA.A212496c2.om287]; norm_num

theorem OMA.A212496c2.v288 : OeisA212496.a 288 = 28 := by
  rw [OMA.A212496c2.s 287 288 rfl, OMA.A212496c2.v287, OMA.A212496c2.om288]; norm_num

theorem OMA.A212496c2.v289 : OeisA212496.a 289 = 27 := by
  rw [OMA.A212496c2.s 288 289 rfl, OMA.A212496c2.v288, OMA.A212496c2.om289]; norm_num

theorem OMA.A212496c2.v290 : OeisA212496.a 290 = 26 := by
  rw [OMA.A212496c2.s 289 290 rfl, OMA.A212496c2.v289, OMA.A212496c2.om290]; norm_num

theorem OMA.A212496c2.v291 : OeisA212496.a 291 = 25 := by
  rw [OMA.A212496c2.s 290 291 rfl, OMA.A212496c2.v290, OMA.A212496c2.om291]; norm_num

theorem OMA.A212496c2.v292 : OeisA212496.a 292 = 24 := by
  rw [OMA.A212496c2.s 291 292 rfl, OMA.A212496c2.v291, OMA.A212496c2.om292]; norm_num

theorem OMA.A212496c2.v293 : OeisA212496.a 293 = 25 := by
  rw [OMA.A212496c2.s 292 293 rfl, OMA.A212496c2.v292, OMA.A212496c2.om293]; norm_num

theorem OMA.A212496c2.v294 : OeisA212496.a 294 = 26 := by
  rw [OMA.A212496c2.s 293 294 rfl, OMA.A212496c2.v293, OMA.A212496c2.om294]; norm_num

theorem OMA.A212496c2.v295 : OeisA212496.a 295 = 25 := by
  rw [OMA.A212496c2.s 294 295 rfl, OMA.A212496c2.v294, OMA.A212496c2.om295]; norm_num

theorem OMA.A212496c2.v296 : OeisA212496.a 296 = 26 := by
  rw [OMA.A212496c2.s 295 296 rfl, OMA.A212496c2.v295, OMA.A212496c2.om296]; norm_num

theorem OMA.A212496c2.v297 : OeisA212496.a 297 = 25 := by
  rw [OMA.A212496c2.s 296 297 rfl, OMA.A212496c2.v296, OMA.A212496c2.om297]; norm_num

theorem OMA.A212496c2.v298 : OeisA212496.a 298 = 26 := by
  rw [OMA.A212496c2.s 297 298 rfl, OMA.A212496c2.v297, OMA.A212496c2.om298]; norm_num

theorem OMA.A212496c2.v299 : OeisA212496.a 299 = 25 := by
  rw [OMA.A212496c2.s 298 299 rfl, OMA.A212496c2.v298, OMA.A212496c2.om299]; norm_num

theorem OMA.A212496c2.v300 : OeisA212496.a 300 = 24 := by
  rw [OMA.A212496c2.s 299 300 rfl, OMA.A212496c2.v299, OMA.A212496c2.om300]; norm_num

theorem OMA.A212496c2.v301 : OeisA212496.a 301 = 23 := by
  rw [OMA.A212496c2.s 300 301 rfl, OMA.A212496c2.v300, OMA.A212496c2.om301]; norm_num

theorem OMA.A212496c2.v302 : OeisA212496.a 302 = 24 := by
  rw [OMA.A212496c2.s 301 302 rfl, OMA.A212496c2.v301, OMA.A212496c2.om302]; norm_num

theorem OMA.A212496c2.v303 : OeisA212496.a 303 = 23 := by
  rw [OMA.A212496c2.s 302 303 rfl, OMA.A212496c2.v302, OMA.A212496c2.om303]; norm_num

theorem OMA.A212496c2.v304 : OeisA212496.a 304 = 22 := by
  rw [OMA.A212496c2.s 303 304 rfl, OMA.A212496c2.v303, OMA.A212496c2.om304]; norm_num

theorem OMA.A212496c2.v305 : OeisA212496.a 305 = 21 := by
  rw [OMA.A212496c2.s 304 305 rfl, OMA.A212496c2.v304, OMA.A212496c2.om305]; norm_num

theorem OMA.A212496c2.v306 : OeisA212496.a 306 = 22 := by
  rw [OMA.A212496c2.s 305 306 rfl, OMA.A212496c2.v305, OMA.A212496c2.om306]; norm_num

theorem OMA.A212496c2.v307 : OeisA212496.a 307 = 23 := by
  rw [OMA.A212496c2.s 306 307 rfl, OMA.A212496c2.v306, OMA.A212496c2.om307]; norm_num

theorem OMA.A212496c2.v308 : OeisA212496.a 308 = 24 := by
  rw [OMA.A212496c2.s 307 308 rfl, OMA.A212496c2.v307, OMA.A212496c2.om308]; norm_num

theorem OMA.A212496c2.v309 : OeisA212496.a 309 = 23 := by
  rw [OMA.A212496c2.s 308 309 rfl, OMA.A212496c2.v308, OMA.A212496c2.om309]; norm_num

theorem OMA.A212496c2.v310 : OeisA212496.a 310 = 22 := by
  rw [OMA.A212496c2.s 309 310 rfl, OMA.A212496c2.v309, OMA.A212496c2.om310]; norm_num

theorem OMA.A212496c2.v311 : OeisA212496.a 311 = 23 := by
  rw [OMA.A212496c2.s 310 311 rfl, OMA.A212496c2.v310, OMA.A212496c2.om311]; norm_num

theorem OMA.A212496c2.v312 : OeisA212496.a 312 = 22 := by
  rw [OMA.A212496c2.s 311 312 rfl, OMA.A212496c2.v311, OMA.A212496c2.om312]; norm_num

theorem OMA.A212496c2.v313 : OeisA212496.a 313 = 23 := by
  rw [OMA.A212496c2.s 312 313 rfl, OMA.A212496c2.v312, OMA.A212496c2.om313]; norm_num

theorem OMA.A212496c2.v314 : OeisA212496.a 314 = 24 := by
  rw [OMA.A212496c2.s 313 314 rfl, OMA.A212496c2.v313, OMA.A212496c2.om314]; norm_num

theorem OMA.A212496c2.v315 : OeisA212496.a 315 = 23 := by
  rw [OMA.A212496c2.s 314 315 rfl, OMA.A212496c2.v314, OMA.A212496c2.om315]; norm_num

theorem OMA.A212496c2.v316 : OeisA212496.a 316 = 22 := by
  rw [OMA.A212496c2.s 315 316 rfl, OMA.A212496c2.v315, OMA.A212496c2.om316]; norm_num

theorem OMA.A212496c2.v317 : OeisA212496.a 317 = 23 := by
  rw [OMA.A212496c2.s 316 317 rfl, OMA.A212496c2.v316, OMA.A212496c2.om317]; norm_num

theorem OMA.A212496c2.v318 : OeisA212496.a 318 = 22 := by
  rw [OMA.A212496c2.s 317 318 rfl, OMA.A212496c2.v317, OMA.A212496c2.om318]; norm_num

theorem OMA.A212496c2.v319 : OeisA212496.a 319 = 21 := by
  rw [OMA.A212496c2.s 318 319 rfl, OMA.A212496c2.v318, OMA.A212496c2.om319]; norm_num

theorem OMA.A212496c2.v320 : OeisA212496.a 320 = 20 := by
  rw [OMA.A212496c2.s 319 320 rfl, OMA.A212496c2.v319, OMA.A212496c2.om320]; norm_num

theorem OMA.A212496c2.v321 : OeisA212496.a 321 = 19 := by
  rw [OMA.A212496c2.s 320 321 rfl, OMA.A212496c2.v320, OMA.A212496c2.om321]; norm_num

theorem OMA.A212496c2.v322 : OeisA212496.a 322 = 18 := by
  rw [OMA.A212496c2.s 321 322 rfl, OMA.A212496c2.v321, OMA.A212496c2.om322]; norm_num

theorem OMA.A212496c2.v323 : OeisA212496.a 323 = 17 := by
  rw [OMA.A212496c2.s 322 323 rfl, OMA.A212496c2.v322, OMA.A212496c2.om323]; norm_num

theorem OMA.A212496c2.v324 : OeisA212496.a 324 = 18 := by
  rw [OMA.A212496c2.s 323 324 rfl, OMA.A212496c2.v323, OMA.A212496c2.om324]; norm_num

theorem OMA.A212496c2.v325 : OeisA212496.a 325 = 19 := by
  rw [OMA.A212496c2.s 324 325 rfl, OMA.A212496c2.v324, OMA.A212496c2.om325]; norm_num

theorem OMA.A212496c2.v326 : OeisA212496.a 326 = 20 := by
  rw [OMA.A212496c2.s 325 326 rfl, OMA.A212496c2.v325, OMA.A212496c2.om326]; norm_num

theorem OMA.A212496c2.v327 : OeisA212496.a 327 = 19 := by
  rw [OMA.A212496c2.s 326 327 rfl, OMA.A212496c2.v326, OMA.A212496c2.om327]; norm_num

theorem OMA.A212496c2.v328 : OeisA212496.a 328 = 20 := by
  rw [OMA.A212496c2.s 327 328 rfl, OMA.A212496c2.v327, OMA.A212496c2.om328]; norm_num

theorem OMA.A212496c2.v329 : OeisA212496.a 329 = 19 := by
  rw [OMA.A212496c2.s 328 329 rfl, OMA.A212496c2.v328, OMA.A212496c2.om329]; norm_num

theorem OMA.A212496c2.v330 : OeisA212496.a 330 = 20 := by
  rw [OMA.A212496c2.s 329 330 rfl, OMA.A212496c2.v329, OMA.A212496c2.om330]; norm_num

theorem OMA.A212496c2.v331 : OeisA212496.a 331 = 21 := by
  rw [OMA.A212496c2.s 330 331 rfl, OMA.A212496c2.v330, OMA.A212496c2.om331]; norm_num

theorem OMA.A212496c2.v332 : OeisA212496.a 332 = 20 := by
  rw [OMA.A212496c2.s 331 332 rfl, OMA.A212496c2.v331, OMA.A212496c2.om332]; norm_num

theorem OMA.A212496c2.v333 : OeisA212496.a 333 = 21 := by
  rw [OMA.A212496c2.s 332 333 rfl, OMA.A212496c2.v332, OMA.A212496c2.om333]; norm_num

theorem OMA.A212496c2.v334 : OeisA212496.a 334 = 22 := by
  rw [OMA.A212496c2.s 333 334 rfl, OMA.A212496c2.v333, OMA.A212496c2.om334]; norm_num

theorem OMA.A212496c2.v335 : OeisA212496.a 335 = 21 := by
  rw [OMA.A212496c2.s 334 335 rfl, OMA.A212496c2.v334, OMA.A212496c2.om335]; norm_num

theorem OMA.A212496c2.v336 : OeisA212496.a 336 = 22 := by
  rw [OMA.A212496c2.s 335 336 rfl, OMA.A212496c2.v335, OMA.A212496c2.om336]; norm_num

theorem OMA.A212496c2.v337 : OeisA212496.a 337 = 23 := by
  rw [OMA.A212496c2.s 336 337 rfl, OMA.A212496c2.v336, OMA.A212496c2.om337]; norm_num

theorem OMA.A212496c2.v338 : OeisA212496.a 338 = 22 := by
  rw [OMA.A212496c2.s 337 338 rfl, OMA.A212496c2.v337, OMA.A212496c2.om338]; norm_num

theorem OMA.A212496c2.v339 : OeisA212496.a 339 = 21 := by
  rw [OMA.A212496c2.s 338 339 rfl, OMA.A212496c2.v338, OMA.A212496c2.om339]; norm_num

theorem OMA.A212496c2.v340 : OeisA212496.a 340 = 22 := by
  rw [OMA.A212496c2.s 339 340 rfl, OMA.A212496c2.v339, OMA.A212496c2.om340]; norm_num

theorem OMA.A212496c2.v341 : OeisA212496.a 341 = 21 := by
  rw [OMA.A212496c2.s 340 341 rfl, OMA.A212496c2.v340, OMA.A212496c2.om341]; norm_num

theorem OMA.A212496c2.v342 : OeisA212496.a 342 = 22 := by
  rw [OMA.A212496c2.s 341 342 rfl, OMA.A212496c2.v341, OMA.A212496c2.om342]; norm_num

theorem OMA.A212496c2.v343 : OeisA212496.a 343 = 23 := by
  rw [OMA.A212496c2.s 342 343 rfl, OMA.A212496c2.v342, OMA.A212496c2.om343]; norm_num

theorem OMA.A212496c2.v344 : OeisA212496.a 344 = 24 := by
  rw [OMA.A212496c2.s 343 344 rfl, OMA.A212496c2.v343, OMA.A212496c2.om344]; norm_num

theorem OMA.A212496c2.v345 : OeisA212496.a 345 = 25 := by
  rw [OMA.A212496c2.s 344 345 rfl, OMA.A212496c2.v344, OMA.A212496c2.om345]; norm_num

theorem OMA.A212496c2.v346 : OeisA212496.a 346 = 26 := by
  rw [OMA.A212496c2.s 345 346 rfl, OMA.A212496c2.v345, OMA.A212496c2.om346]; norm_num

theorem OMA.A212496c2.v347 : OeisA212496.a 347 = 27 := by
  rw [OMA.A212496c2.s 346 347 rfl, OMA.A212496c2.v346, OMA.A212496c2.om347]; norm_num

theorem OMA.A212496c2.v348 : OeisA212496.a 348 = 28 := by
  rw [OMA.A212496c2.s 347 348 rfl, OMA.A212496c2.v347, OMA.A212496c2.om348]; norm_num

theorem OMA.A212496c2.v349 : OeisA212496.a 349 = 29 := by
  rw [OMA.A212496c2.s 348 349 rfl, OMA.A212496c2.v348, OMA.A212496c2.om349]; norm_num

theorem OMA.A212496c2.v350 : OeisA212496.a 350 = 30 := by
  rw [OMA.A212496c2.s 349 350 rfl, OMA.A212496c2.v349, OMA.A212496c2.om350]; norm_num

theorem OMA.A212496c2.v351 : OeisA212496.a 351 = 29 := by
  rw [OMA.A212496c2.s 350 351 rfl, OMA.A212496c2.v350, OMA.A212496c2.om351]; norm_num

theorem OMA.A212496c2.v352 : OeisA212496.a 352 = 30 := by
  rw [OMA.A212496c2.s 351 352 rfl, OMA.A212496c2.v351, OMA.A212496c2.om352]; norm_num

theorem OMA.A212496c2.v353 : OeisA212496.a 353 = 31 := by
  rw [OMA.A212496c2.s 352 353 rfl, OMA.A212496c2.v352, OMA.A212496c2.om353]; norm_num

theorem OMA.A212496c2.v354 : OeisA212496.a 354 = 30 := by
  rw [OMA.A212496c2.s 353 354 rfl, OMA.A212496c2.v353, OMA.A212496c2.om354]; norm_num

theorem OMA.A212496c2.v355 : OeisA212496.a 355 = 29 := by
  rw [OMA.A212496c2.s 354 355 rfl, OMA.A212496c2.v354, OMA.A212496c2.om355]; norm_num

theorem OMA.A212496c2.v356 : OeisA212496.a 356 = 28 := by
  rw [OMA.A212496c2.s 355 356 rfl, OMA.A212496c2.v355, OMA.A212496c2.om356]; norm_num

theorem OMA.A212496c2.v357 : OeisA212496.a 357 = 29 := by
  rw [OMA.A212496c2.s 356 357 rfl, OMA.A212496c2.v356, OMA.A212496c2.om357]; norm_num

theorem OMA.A212496c2.v358 : OeisA212496.a 358 = 30 := by
  rw [OMA.A212496c2.s 357 358 rfl, OMA.A212496c2.v357, OMA.A212496c2.om358]; norm_num

theorem OMA.A212496c2.v359 : OeisA212496.a 359 = 31 := by
  rw [OMA.A212496c2.s 358 359 rfl, OMA.A212496c2.v358, OMA.A212496c2.om359]; norm_num

theorem OMA.A212496c2.v360 : OeisA212496.a 360 = 32 := by
  rw [OMA.A212496c2.s 359 360 rfl, OMA.A212496c2.v359, OMA.A212496c2.om360]; norm_num

theorem OMA.A212496c2.v361 : OeisA212496.a 361 = 31 := by
  rw [OMA.A212496c2.s 360 361 rfl, OMA.A212496c2.v360, OMA.A212496c2.om361]; norm_num

theorem OMA.A212496c2.v362 : OeisA212496.a 362 = 32 := by
  rw [OMA.A212496c2.s 361 362 rfl, OMA.A212496c2.v361, OMA.A212496c2.om362]; norm_num

theorem OMA.A212496c2.v363 : OeisA212496.a 363 = 33 := by
  rw [OMA.A212496c2.s 362 363 rfl, OMA.A212496c2.v362, OMA.A212496c2.om363]; norm_num

theorem OMA.A212496c2.v364 : OeisA212496.a 364 = 34 := by
  rw [OMA.A212496c2.s 363 364 rfl, OMA.A212496c2.v363, OMA.A212496c2.om364]; norm_num

theorem OMA.A212496c2.v365 : OeisA212496.a 365 = 33 := by
  rw [OMA.A212496c2.s 364 365 rfl, OMA.A212496c2.v364, OMA.A212496c2.om365]; norm_num

theorem OMA.A212496c2.v366 : OeisA212496.a 366 = 32 := by
  rw [OMA.A212496c2.s 365 366 rfl, OMA.A212496c2.v365, OMA.A212496c2.om366]; norm_num

theorem OMA.A212496c2.v367 : OeisA212496.a 367 = 33 := by
  rw [OMA.A212496c2.s 366 367 rfl, OMA.A212496c2.v366, OMA.A212496c2.om367]; norm_num

theorem OMA.A212496c2.v368 : OeisA212496.a 368 = 32 := by
  rw [OMA.A212496c2.s 367 368 rfl, OMA.A212496c2.v367, OMA.A212496c2.om368]; norm_num

theorem OMA.A212496c2.v369 : OeisA212496.a 369 = 33 := by
  rw [OMA.A212496c2.s 368 369 rfl, OMA.A212496c2.v368, OMA.A212496c2.om369]; norm_num

theorem OMA.A212496c2.v370 : OeisA212496.a 370 = 32 := by
  rw [OMA.A212496c2.s 369 370 rfl, OMA.A212496c2.v369, OMA.A212496c2.om370]; norm_num

theorem OMA.A212496c2.v371 : OeisA212496.a 371 = 31 := by
  rw [OMA.A212496c2.s 370 371 rfl, OMA.A212496c2.v370, OMA.A212496c2.om371]; norm_num

theorem OMA.A212496c2.v372 : OeisA212496.a 372 = 32 := by
  rw [OMA.A212496c2.s 371 372 rfl, OMA.A212496c2.v371, OMA.A212496c2.om372]; norm_num

theorem OMA.A212496c2.v373 : OeisA212496.a 373 = 33 := by
  rw [OMA.A212496c2.s 372 373 rfl, OMA.A212496c2.v372, OMA.A212496c2.om373]; norm_num

theorem OMA.A212496c2.v374 : OeisA212496.a 374 = 32 := by
  rw [OMA.A212496c2.s 373 374 rfl, OMA.A212496c2.v373, OMA.A212496c2.om374]; norm_num

theorem OMA.A212496c2.v375 : OeisA212496.a 375 = 31 := by
  rw [OMA.A212496c2.s 374 375 rfl, OMA.A212496c2.v374, OMA.A212496c2.om375]; norm_num

theorem OMA.A212496c2.v376 : OeisA212496.a 376 = 32 := by
  rw [OMA.A212496c2.s 375 376 rfl, OMA.A212496c2.v375, OMA.A212496c2.om376]; norm_num

theorem OMA.A212496c2.v377 : OeisA212496.a 377 = 31 := by
  rw [OMA.A212496c2.s 376 377 rfl, OMA.A212496c2.v376, OMA.A212496c2.om377]; norm_num

theorem OMA.A212496c2.v378 : OeisA212496.a 378 = 30 := by
  rw [OMA.A212496c2.s 377 378 rfl, OMA.A212496c2.v377, OMA.A212496c2.om378]; norm_num

theorem OMA.A212496c2.v379 : OeisA212496.a 379 = 31 := by
  rw [OMA.A212496c2.s 378 379 rfl, OMA.A212496c2.v378, OMA.A212496c2.om379]; norm_num

theorem OMA.A212496c2.v380 : OeisA212496.a 380 = 32 := by
  rw [OMA.A212496c2.s 379 380 rfl, OMA.A212496c2.v379, OMA.A212496c2.om380]; norm_num

theorem OMA.A212496c2.v381 : OeisA212496.a 381 = 31 := by
  rw [OMA.A212496c2.s 380 381 rfl, OMA.A212496c2.v380, OMA.A212496c2.om381]; norm_num

theorem OMA.A212496c2.v382 : OeisA212496.a 382 = 32 := by
  rw [OMA.A212496c2.s 381 382 rfl, OMA.A212496c2.v381, OMA.A212496c2.om382]; norm_num

theorem OMA.A212496c2.v383 : OeisA212496.a 383 = 33 := by
  rw [OMA.A212496c2.s 382 383 rfl, OMA.A212496c2.v382, OMA.A212496c2.om383]; norm_num

theorem OMA.A212496c2.v384 : OeisA212496.a 384 = 34 := by
  rw [OMA.A212496c2.s 383 384 rfl, OMA.A212496c2.v383, OMA.A212496c2.om384]; norm_num

theorem OMA.A212496c2.v385 : OeisA212496.a 385 = 35 := by
  rw [OMA.A212496c2.s 384 385 rfl, OMA.A212496c2.v384, OMA.A212496c2.om385]; norm_num

theorem OMA.A212496c2.v386 : OeisA212496.a 386 = 36 := by
  rw [OMA.A212496c2.s 385 386 rfl, OMA.A212496c2.v385, OMA.A212496c2.om386]; norm_num

theorem OMA.A212496c2.v387 : OeisA212496.a 387 = 37 := by
  rw [OMA.A212496c2.s 386 387 rfl, OMA.A212496c2.v386, OMA.A212496c2.om387]; norm_num

theorem OMA.A212496c2.v388 : OeisA212496.a 388 = 36 := by
  rw [OMA.A212496c2.s 387 388 rfl, OMA.A212496c2.v387, OMA.A212496c2.om388]; norm_num

theorem OMA.A212496c2.v389 : OeisA212496.a 389 = 37 := by
  rw [OMA.A212496c2.s 388 389 rfl, OMA.A212496c2.v388, OMA.A212496c2.om389]; norm_num

theorem OMA.A212496c2.v390 : OeisA212496.a 390 = 38 := by
  rw [OMA.A212496c2.s 389 390 rfl, OMA.A212496c2.v389, OMA.A212496c2.om390]; norm_num

theorem OMA.A212496c2.v391 : OeisA212496.a 391 = 37 := by
  rw [OMA.A212496c2.s 390 391 rfl, OMA.A212496c2.v390, OMA.A212496c2.om391]; norm_num

theorem OMA.A212496c2.v392 : OeisA212496.a 392 = 36 := by
  rw [OMA.A212496c2.s 391 392 rfl, OMA.A212496c2.v391, OMA.A212496c2.om392]; norm_num

theorem OMA.A212496c2.v393 : OeisA212496.a 393 = 35 := by
  rw [OMA.A212496c2.s 392 393 rfl, OMA.A212496c2.v392, OMA.A212496c2.om393]; norm_num

theorem OMA.A212496c2.v394 : OeisA212496.a 394 = 36 := by
  rw [OMA.A212496c2.s 393 394 rfl, OMA.A212496c2.v393, OMA.A212496c2.om394]; norm_num

theorem OMA.A212496c2.v395 : OeisA212496.a 395 = 35 := by
  rw [OMA.A212496c2.s 394 395 rfl, OMA.A212496c2.v394, OMA.A212496c2.om395]; norm_num

theorem OMA.A212496c2.v396 : OeisA212496.a 396 = 34 := by
  rw [OMA.A212496c2.s 395 396 rfl, OMA.A212496c2.v395, OMA.A212496c2.om396]; norm_num

theorem OMA.A212496c2.v397 : OeisA212496.a 397 = 35 := by
  rw [OMA.A212496c2.s 396 397 rfl, OMA.A212496c2.v396, OMA.A212496c2.om397]; norm_num

theorem OMA.A212496c2.v398 : OeisA212496.a 398 = 36 := by
  rw [OMA.A212496c2.s 397 398 rfl, OMA.A212496c2.v397, OMA.A212496c2.om398]; norm_num

theorem OMA.A212496c2.v399 : OeisA212496.a 399 = 37 := by
  rw [OMA.A212496c2.s 398 399 rfl, OMA.A212496c2.v398, OMA.A212496c2.om399]; norm_num

theorem OMA.A212496c2.v400 : OeisA212496.a 400 = 38 := by
  rw [OMA.A212496c2.s 399 400 rfl, OMA.A212496c2.v399, OMA.A212496c2.om400]; norm_num

theorem OMA.A212496c2.v401 : OeisA212496.a 401 = 39 := by
  rw [OMA.A212496c2.s 400 401 rfl, OMA.A212496c2.v400, OMA.A212496c2.om401]; norm_num

theorem OMA.A212496c2.v402 : OeisA212496.a 402 = 38 := by
  rw [OMA.A212496c2.s 401 402 rfl, OMA.A212496c2.v401, OMA.A212496c2.om402]; norm_num

theorem OMA.A212496c2.v403 : OeisA212496.a 403 = 37 := by
  rw [OMA.A212496c2.s 402 403 rfl, OMA.A212496c2.v402, OMA.A212496c2.om403]; norm_num

theorem OMA.A212496c2.v404 : OeisA212496.a 404 = 36 := by
  rw [OMA.A212496c2.s 403 404 rfl, OMA.A212496c2.v403, OMA.A212496c2.om404]; norm_num

theorem OMA.A212496c2.v405 : OeisA212496.a 405 = 37 := by
  rw [OMA.A212496c2.s 404 405 rfl, OMA.A212496c2.v404, OMA.A212496c2.om405]; norm_num

theorem OMA.A212496c2.v406 : OeisA212496.a 406 = 36 := by
  rw [OMA.A212496c2.s 405 406 rfl, OMA.A212496c2.v405, OMA.A212496c2.om406]; norm_num

theorem OMA.A212496c2.v407 : OeisA212496.a 407 = 35 := by
  rw [OMA.A212496c2.s 406 407 rfl, OMA.A212496c2.v406, OMA.A212496c2.om407]; norm_num

theorem OMA.A212496c2.v408 : OeisA212496.a 408 = 34 := by
  rw [OMA.A212496c2.s 407 408 rfl, OMA.A212496c2.v407, OMA.A212496c2.om408]; norm_num

theorem OMA.A212496c2.v409 : OeisA212496.a 409 = 35 := by
  rw [OMA.A212496c2.s 408 409 rfl, OMA.A212496c2.v408, OMA.A212496c2.om409]; norm_num

theorem OMA.A212496c2.v410 : OeisA212496.a 410 = 34 := by
  rw [OMA.A212496c2.s 409 410 rfl, OMA.A212496c2.v409, OMA.A212496c2.om410]; norm_num

theorem OMA.A212496c2.v411 : OeisA212496.a 411 = 33 := by
  rw [OMA.A212496c2.s 410 411 rfl, OMA.A212496c2.v410, OMA.A212496c2.om411]; norm_num

theorem OMA.A212496c2.v412 : OeisA212496.a 412 = 32 := by
  rw [OMA.A212496c2.s 411 412 rfl, OMA.A212496c2.v411, OMA.A212496c2.om412]; norm_num

theorem OMA.A212496c2.v413 : OeisA212496.a 413 = 31 := by
  rw [OMA.A212496c2.s 412 413 rfl, OMA.A212496c2.v412, OMA.A212496c2.om413]; norm_num

theorem OMA.A212496c2.v414 : OeisA212496.a 414 = 32 := by
  rw [OMA.A212496c2.s 413 414 rfl, OMA.A212496c2.v413, OMA.A212496c2.om414]; norm_num

theorem OMA.A212496c2.v415 : OeisA212496.a 415 = 31 := by
  rw [OMA.A212496c2.s 414 415 rfl, OMA.A212496c2.v414, OMA.A212496c2.om415]; norm_num

theorem OMA.A212496c2.v416 : OeisA212496.a 416 = 32 := by
  rw [OMA.A212496c2.s 415 416 rfl, OMA.A212496c2.v415, OMA.A212496c2.om416]; norm_num

theorem OMA.A212496c2.v417 : OeisA212496.a 417 = 31 := by
  rw [OMA.A212496c2.s 416 417 rfl, OMA.A212496c2.v416, OMA.A212496c2.om417]; norm_num

theorem OMA.A212496c2.v418 : OeisA212496.a 418 = 30 := by
  rw [OMA.A212496c2.s 417 418 rfl, OMA.A212496c2.v417, OMA.A212496c2.om418]; norm_num

theorem OMA.A212496c2.v419 : OeisA212496.a 419 = 31 := by
  rw [OMA.A212496c2.s 418 419 rfl, OMA.A212496c2.v418, OMA.A212496c2.om419]; norm_num

theorem OMA.A212496c2.v420 : OeisA212496.a 420 = 30 := by
  rw [OMA.A212496c2.s 419 420 rfl, OMA.A212496c2.v419, OMA.A212496c2.om420]; norm_num

theorem OMA.A212496c2.v421 : OeisA212496.a 421 = 31 := by
  rw [OMA.A212496c2.s 420 421 rfl, OMA.A212496c2.v420, OMA.A212496c2.om421]; norm_num

theorem OMA.A212496c2.v422 : OeisA212496.a 422 = 32 := by
  rw [OMA.A212496c2.s 421 422 rfl, OMA.A212496c2.v421, OMA.A212496c2.om422]; norm_num

theorem OMA.A212496c2.v423 : OeisA212496.a 423 = 33 := by
  rw [OMA.A212496c2.s 422 423 rfl, OMA.A212496c2.v422, OMA.A212496c2.om423]; norm_num

theorem OMA.A212496c2.v424 : OeisA212496.a 424 = 34 := by
  rw [OMA.A212496c2.s 423 424 rfl, OMA.A212496c2.v423, OMA.A212496c2.om424]; norm_num

theorem OMA.A212496c2.v425 : OeisA212496.a 425 = 35 := by
  rw [OMA.A212496c2.s 424 425 rfl, OMA.A212496c2.v424, OMA.A212496c2.om425]; norm_num

theorem OMA.A212496c2.v426 : OeisA212496.a 426 = 34 := by
  rw [OMA.A212496c2.s 425 426 rfl, OMA.A212496c2.v425, OMA.A212496c2.om426]; norm_num

theorem OMA.A212496c2.v427 : OeisA212496.a 427 = 33 := by
  rw [OMA.A212496c2.s 426 427 rfl, OMA.A212496c2.v426, OMA.A212496c2.om427]; norm_num

theorem OMA.A212496c2.v428 : OeisA212496.a 428 = 32 := by
  rw [OMA.A212496c2.s 427 428 rfl, OMA.A212496c2.v427, OMA.A212496c2.om428]; norm_num

theorem OMA.A212496c2.v429 : OeisA212496.a 429 = 33 := by
  rw [OMA.A212496c2.s 428 429 rfl, OMA.A212496c2.v428, OMA.A212496c2.om429]; norm_num

theorem OMA.A212496c2.v430 : OeisA212496.a 430 = 32 := by
  rw [OMA.A212496c2.s 429 430 rfl, OMA.A212496c2.v429, OMA.A212496c2.om430]; norm_num

theorem OMA.A212496c2.v431 : OeisA212496.a 431 = 33 := by
  rw [OMA.A212496c2.s 430 431 rfl, OMA.A212496c2.v430, OMA.A212496c2.om431]; norm_num

theorem OMA.A212496c2.v432 : OeisA212496.a 432 = 32 := by
  rw [OMA.A212496c2.s 431 432 rfl, OMA.A212496c2.v431, OMA.A212496c2.om432]; norm_num

theorem OMA.A212496c2.v433 : OeisA212496.a 433 = 33 := by
  rw [OMA.A212496c2.s 432 433 rfl, OMA.A212496c2.v432, OMA.A212496c2.om433]; norm_num

theorem OMA.A212496c2.v434 : OeisA212496.a 434 = 32 := by
  rw [OMA.A212496c2.s 433 434 rfl, OMA.A212496c2.v433, OMA.A212496c2.om434]; norm_num

theorem OMA.A212496c2.v435 : OeisA212496.a 435 = 33 := by
  rw [OMA.A212496c2.s 434 435 rfl, OMA.A212496c2.v434, OMA.A212496c2.om435]; norm_num

theorem OMA.A212496c2.v436 : OeisA212496.a 436 = 32 := by
  rw [OMA.A212496c2.s 435 436 rfl, OMA.A212496c2.v435, OMA.A212496c2.om436]; norm_num

theorem OMA.A212496c2.v437 : OeisA212496.a 437 = 31 := by
  rw [OMA.A212496c2.s 436 437 rfl, OMA.A212496c2.v436, OMA.A212496c2.om437]; norm_num

theorem OMA.A212496c2.v438 : OeisA212496.a 438 = 30 := by
  rw [OMA.A212496c2.s 437 438 rfl, OMA.A212496c2.v437, OMA.A212496c2.om438]; norm_num

theorem OMA.A212496c2.v439 : OeisA212496.a 439 = 31 := by
  rw [OMA.A212496c2.s 438 439 rfl, OMA.A212496c2.v438, OMA.A212496c2.om439]; norm_num

theorem OMA.A212496c2.v440 : OeisA212496.a 440 = 30 := by
  rw [OMA.A212496c2.s 439 440 rfl, OMA.A212496c2.v439, OMA.A212496c2.om440]; norm_num

theorem OMA.A212496c2.v441 : OeisA212496.a 441 = 29 := by
  rw [OMA.A212496c2.s 440 441 rfl, OMA.A212496c2.v440, OMA.A212496c2.om441]; norm_num

theorem OMA.A212496c2.v442 : OeisA212496.a 442 = 28 := by
  rw [OMA.A212496c2.s 441 442 rfl, OMA.A212496c2.v441, OMA.A212496c2.om442]; norm_num

theorem OMA.A212496c2.v443 : OeisA212496.a 443 = 29 := by
  rw [OMA.A212496c2.s 442 443 rfl, OMA.A212496c2.v442, OMA.A212496c2.om443]; norm_num

theorem OMA.A212496c2.v444 : OeisA212496.a 444 = 30 := by
  rw [OMA.A212496c2.s 443 444 rfl, OMA.A212496c2.v443, OMA.A212496c2.om444]; norm_num

theorem OMA.A212496c2.v445 : OeisA212496.a 445 = 29 := by
  rw [OMA.A212496c2.s 444 445 rfl, OMA.A212496c2.v444, OMA.A212496c2.om445]; norm_num

theorem OMA.A212496c2.v446 : OeisA212496.a 446 = 30 := by
  rw [OMA.A212496c2.s 445 446 rfl, OMA.A212496c2.v445, OMA.A212496c2.om446]; norm_num

theorem OMA.A212496c2.v447 : OeisA212496.a 447 = 29 := by
  rw [OMA.A212496c2.s 446 447 rfl, OMA.A212496c2.v446, OMA.A212496c2.om447]; norm_num

theorem OMA.A212496c2.v448 : OeisA212496.a 448 = 28 := by
  rw [OMA.A212496c2.s 447 448 rfl, OMA.A212496c2.v447, OMA.A212496c2.om448]; norm_num

theorem OMA.A212496c2.v449 : OeisA212496.a 449 = 29 := by
  rw [OMA.A212496c2.s 448 449 rfl, OMA.A212496c2.v448, OMA.A212496c2.om449]; norm_num

theorem OMA.A212496c2.v450 : OeisA212496.a 450 = 28 := by
  rw [OMA.A212496c2.s 449 450 rfl, OMA.A212496c2.v449, OMA.A212496c2.om450]; norm_num

theorem OMA.A212496c2.v451 : OeisA212496.a 451 = 27 := by
  rw [OMA.A212496c2.s 450 451 rfl, OMA.A212496c2.v450, OMA.A212496c2.om451]; norm_num

theorem OMA.A212496c2.v452 : OeisA212496.a 452 = 26 := by
  rw [OMA.A212496c2.s 451 452 rfl, OMA.A212496c2.v451, OMA.A212496c2.om452]; norm_num

theorem OMA.A212496c2.v453 : OeisA212496.a 453 = 25 := by
  rw [OMA.A212496c2.s 452 453 rfl, OMA.A212496c2.v452, OMA.A212496c2.om453]; norm_num

theorem OMA.A212496c2.v454 : OeisA212496.a 454 = 26 := by
  rw [OMA.A212496c2.s 453 454 rfl, OMA.A212496c2.v453, OMA.A212496c2.om454]; norm_num

theorem OMA.A212496c2.v455 : OeisA212496.a 455 = 27 := by
  rw [OMA.A212496c2.s 454 455 rfl, OMA.A212496c2.v454, OMA.A212496c2.om455]; norm_num

theorem OMA.A212496c2.v456 : OeisA212496.a 456 = 26 := by
  rw [OMA.A212496c2.s 455 456 rfl, OMA.A212496c2.v455, OMA.A212496c2.om456]; norm_num

theorem OMA.A212496c2.v457 : OeisA212496.a 457 = 27 := by
  rw [OMA.A212496c2.s 456 457 rfl, OMA.A212496c2.v456, OMA.A212496c2.om457]; norm_num

theorem OMA.A212496c2.v458 : OeisA212496.a 458 = 28 := by
  rw [OMA.A212496c2.s 457 458 rfl, OMA.A212496c2.v457, OMA.A212496c2.om458]; norm_num

theorem OMA.A212496c2.v459 : OeisA212496.a 459 = 27 := by
  rw [OMA.A212496c2.s 458 459 rfl, OMA.A212496c2.v458, OMA.A212496c2.om459]; norm_num

theorem OMA.A212496c2.v460 : OeisA212496.a 460 = 28 := by
  rw [OMA.A212496c2.s 459 460 rfl, OMA.A212496c2.v459, OMA.A212496c2.om460]; norm_num

theorem OMA.A212496c2.v461 : OeisA212496.a 461 = 29 := by
  rw [OMA.A212496c2.s 460 461 rfl, OMA.A212496c2.v460, OMA.A212496c2.om461]; norm_num

theorem OMA.A212496c2.v462 : OeisA212496.a 462 = 30 := by
  rw [OMA.A212496c2.s 461 462 rfl, OMA.A212496c2.v461, OMA.A212496c2.om462]; norm_num

theorem OMA.A212496c2.v463 : OeisA212496.a 463 = 31 := by
  rw [OMA.A212496c2.s 462 463 rfl, OMA.A212496c2.v462, OMA.A212496c2.om463]; norm_num

theorem OMA.A212496c2.v464 : OeisA212496.a 464 = 30 := by
  rw [OMA.A212496c2.s 463 464 rfl, OMA.A212496c2.v463, OMA.A212496c2.om464]; norm_num

theorem OMA.A212496c2.v465 : OeisA212496.a 465 = 31 := by
  rw [OMA.A212496c2.s 464 465 rfl, OMA.A212496c2.v464, OMA.A212496c2.om465]; norm_num

theorem OMA.A212496c2.v466 : OeisA212496.a 466 = 32 := by
  rw [OMA.A212496c2.s 465 466 rfl, OMA.A212496c2.v465, OMA.A212496c2.om466]; norm_num

theorem OMA.A212496c2.v467 : OeisA212496.a 467 = 33 := by
  rw [OMA.A212496c2.s 466 467 rfl, OMA.A212496c2.v466, OMA.A212496c2.om467]; norm_num

theorem OMA.A212496c2.v468 : OeisA212496.a 468 = 32 := by
  rw [OMA.A212496c2.s 467 468 rfl, OMA.A212496c2.v467, OMA.A212496c2.om468]; norm_num

theorem OMA.A212496c2.v469 : OeisA212496.a 469 = 31 := by
  rw [OMA.A212496c2.s 468 469 rfl, OMA.A212496c2.v468, OMA.A212496c2.om469]; norm_num

theorem OMA.A212496c2.v470 : OeisA212496.a 470 = 30 := by
  rw [OMA.A212496c2.s 469 470 rfl, OMA.A212496c2.v469, OMA.A212496c2.om470]; norm_num

theorem OMA.A212496c2.v471 : OeisA212496.a 471 = 29 := by
  rw [OMA.A212496c2.s 470 471 rfl, OMA.A212496c2.v470, OMA.A212496c2.om471]; norm_num

theorem OMA.A212496c2.v472 : OeisA212496.a 472 = 30 := by
  rw [OMA.A212496c2.s 471 472 rfl, OMA.A212496c2.v471, OMA.A212496c2.om472]; norm_num

theorem OMA.A212496c2.v473 : OeisA212496.a 473 = 29 := by
  rw [OMA.A212496c2.s 472 473 rfl, OMA.A212496c2.v472, OMA.A212496c2.om473]; norm_num

theorem OMA.A212496c2.v474 : OeisA212496.a 474 = 28 := by
  rw [OMA.A212496c2.s 473 474 rfl, OMA.A212496c2.v473, OMA.A212496c2.om474]; norm_num

theorem OMA.A212496c2.v475 : OeisA212496.a 475 = 29 := by
  rw [OMA.A212496c2.s 474 475 rfl, OMA.A212496c2.v474, OMA.A212496c2.om475]; norm_num

theorem OMA.A212496c2.v476 : OeisA212496.a 476 = 30 := by
  rw [OMA.A212496c2.s 475 476 rfl, OMA.A212496c2.v475, OMA.A212496c2.om476]; norm_num

theorem OMA.A212496c2.v477 : OeisA212496.a 477 = 31 := by
  rw [OMA.A212496c2.s 476 477 rfl, OMA.A212496c2.v476, OMA.A212496c2.om477]; norm_num

theorem OMA.A212496c2.v478 : OeisA212496.a 478 = 32 := by
  rw [OMA.A212496c2.s 477 478 rfl, OMA.A212496c2.v477, OMA.A212496c2.om478]; norm_num

theorem OMA.A212496c2.v479 : OeisA212496.a 479 = 33 := by
  rw [OMA.A212496c2.s 478 479 rfl, OMA.A212496c2.v478, OMA.A212496c2.om479]; norm_num

theorem OMA.A212496c2.v480 : OeisA212496.a 480 = 32 := by
  rw [OMA.A212496c2.s 479 480 rfl, OMA.A212496c2.v479, OMA.A212496c2.om480]; norm_num

theorem OMA.A212496c2.v481 : OeisA212496.a 481 = 31 := by
  rw [OMA.A212496c2.s 480 481 rfl, OMA.A212496c2.v480, OMA.A212496c2.om481]; norm_num

theorem OMA.A212496c2.v482 : OeisA212496.a 482 = 32 := by
  rw [OMA.A212496c2.s 481 482 rfl, OMA.A212496c2.v481, OMA.A212496c2.om482]; norm_num

theorem OMA.A212496c2.v483 : OeisA212496.a 483 = 33 := by
  rw [OMA.A212496c2.s 482 483 rfl, OMA.A212496c2.v482, OMA.A212496c2.om483]; norm_num

theorem OMA.A212496c2.v484 : OeisA212496.a 484 = 34 := by
  rw [OMA.A212496c2.s 483 484 rfl, OMA.A212496c2.v483, OMA.A212496c2.om484]; norm_num

theorem OMA.A212496c2.v485 : OeisA212496.a 485 = 33 := by
  rw [OMA.A212496c2.s 484 485 rfl, OMA.A212496c2.v484, OMA.A212496c2.om485]; norm_num

theorem OMA.A212496c2.v486 : OeisA212496.a 486 = 34 := by
  rw [OMA.A212496c2.s 485 486 rfl, OMA.A212496c2.v485, OMA.A212496c2.om486]; norm_num

theorem OMA.A212496c2.v487 : OeisA212496.a 487 = 35 := by
  rw [OMA.A212496c2.s 486 487 rfl, OMA.A212496c2.v486, OMA.A212496c2.om487]; norm_num

theorem OMA.A212496c2.v488 : OeisA212496.a 488 = 36 := by
  rw [OMA.A212496c2.s 487 488 rfl, OMA.A212496c2.v487, OMA.A212496c2.om488]; norm_num

theorem OMA.A212496c2.v489 : OeisA212496.a 489 = 35 := by
  rw [OMA.A212496c2.s 488 489 rfl, OMA.A212496c2.v488, OMA.A212496c2.om489]; norm_num

theorem OMA.A212496c2.v490 : OeisA212496.a 490 = 36 := by
  rw [OMA.A212496c2.s 489 490 rfl, OMA.A212496c2.v489, OMA.A212496c2.om490]; norm_num

theorem OMA.A212496c2.v491 : OeisA212496.a 491 = 37 := by
  rw [OMA.A212496c2.s 490 491 rfl, OMA.A212496c2.v490, OMA.A212496c2.om491]; norm_num

theorem OMA.A212496c2.v492 : OeisA212496.a 492 = 38 := by
  rw [OMA.A212496c2.s 491 492 rfl, OMA.A212496c2.v491, OMA.A212496c2.om492]; norm_num

theorem OMA.A212496c2.v493 : OeisA212496.a 493 = 37 := by
  rw [OMA.A212496c2.s 492 493 rfl, OMA.A212496c2.v492, OMA.A212496c2.om493]; norm_num

theorem OMA.A212496c2.v494 : OeisA212496.a 494 = 36 := by
  rw [OMA.A212496c2.s 493 494 rfl, OMA.A212496c2.v493, OMA.A212496c2.om494]; norm_num

theorem OMA.A212496c2.v495 : OeisA212496.a 495 = 35 := by
  rw [OMA.A212496c2.s 494 495 rfl, OMA.A212496c2.v494, OMA.A212496c2.om495]; norm_num

theorem OMA.A212496c2.v496 : OeisA212496.a 496 = 34 := by
  rw [OMA.A212496c2.s 495 496 rfl, OMA.A212496c2.v495, OMA.A212496c2.om496]; norm_num

theorem OMA.A212496c2.v497 : OeisA212496.a 497 = 33 := by
  rw [OMA.A212496c2.s 496 497 rfl, OMA.A212496c2.v496, OMA.A212496c2.om497]; norm_num

theorem OMA.A212496c2.v498 : OeisA212496.a 498 = 32 := by
  rw [OMA.A212496c2.s 497 498 rfl, OMA.A212496c2.v497, OMA.A212496c2.om498]; norm_num

theorem OMA.A212496c2.v499 : OeisA212496.a 499 = 33 := by
  rw [OMA.A212496c2.s 498 499 rfl, OMA.A212496c2.v498, OMA.A212496c2.om499]; norm_num

theorem OMA.A212496c2.v500 : OeisA212496.a 500 = 32 := by
  rw [OMA.A212496c2.s 499 500 rfl, OMA.A212496c2.v499, OMA.A212496c2.om500]; norm_num

theorem OMA.A212496c2.key (n : ℕ) (z : ℤ) (hb : OeisA212496.a n = z) (hz : 0 < z) (h : (n : ℤ) < z ^ 2) :
    Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ) := by
  rw [hb, Real.sqrt_lt' (by exact_mod_cast hz)]
  exact_mod_cast h

theorem OMA.solution : OMA.R_OeisA212496_conjecture_2_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A212496c2.key 325 19 OMA.A212496c2.v325 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 326 20 OMA.A212496c2.v326 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 327 19 OMA.A212496c2.v327 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 328 20 OMA.A212496c2.v328 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 329 19 OMA.A212496c2.v329 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 330 20 OMA.A212496c2.v330 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 331 21 OMA.A212496c2.v331 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 332 20 OMA.A212496c2.v332 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 333 21 OMA.A212496c2.v333 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 334 22 OMA.A212496c2.v334 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 335 21 OMA.A212496c2.v335 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 336 22 OMA.A212496c2.v336 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 337 23 OMA.A212496c2.v337 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 338 22 OMA.A212496c2.v338 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 339 21 OMA.A212496c2.v339 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 340 22 OMA.A212496c2.v340 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 341 21 OMA.A212496c2.v341 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 342 22 OMA.A212496c2.v342 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 343 23 OMA.A212496c2.v343 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 344 24 OMA.A212496c2.v344 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 345 25 OMA.A212496c2.v345 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 346 26 OMA.A212496c2.v346 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 347 27 OMA.A212496c2.v347 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 348 28 OMA.A212496c2.v348 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 349 29 OMA.A212496c2.v349 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 350 30 OMA.A212496c2.v350 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 351 29 OMA.A212496c2.v351 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 352 30 OMA.A212496c2.v352 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 353 31 OMA.A212496c2.v353 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 354 30 OMA.A212496c2.v354 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 355 29 OMA.A212496c2.v355 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 356 28 OMA.A212496c2.v356 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 357 29 OMA.A212496c2.v357 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 358 30 OMA.A212496c2.v358 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 359 31 OMA.A212496c2.v359 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 360 32 OMA.A212496c2.v360 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 361 31 OMA.A212496c2.v361 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 362 32 OMA.A212496c2.v362 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 363 33 OMA.A212496c2.v363 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 364 34 OMA.A212496c2.v364 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 365 33 OMA.A212496c2.v365 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 366 32 OMA.A212496c2.v366 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 367 33 OMA.A212496c2.v367 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 368 32 OMA.A212496c2.v368 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 369 33 OMA.A212496c2.v369 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 370 32 OMA.A212496c2.v370 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 371 31 OMA.A212496c2.v371 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 372 32 OMA.A212496c2.v372 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 373 33 OMA.A212496c2.v373 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 374 32 OMA.A212496c2.v374 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 375 31 OMA.A212496c2.v375 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 376 32 OMA.A212496c2.v376 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 377 31 OMA.A212496c2.v377 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 378 30 OMA.A212496c2.v378 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 379 31 OMA.A212496c2.v379 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 380 32 OMA.A212496c2.v380 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 381 31 OMA.A212496c2.v381 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 382 32 OMA.A212496c2.v382 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 383 33 OMA.A212496c2.v383 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 384 34 OMA.A212496c2.v384 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 385 35 OMA.A212496c2.v385 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 386 36 OMA.A212496c2.v386 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 387 37 OMA.A212496c2.v387 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 388 36 OMA.A212496c2.v388 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 389 37 OMA.A212496c2.v389 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 390 38 OMA.A212496c2.v390 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 391 37 OMA.A212496c2.v391 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 392 36 OMA.A212496c2.v392 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 393 35 OMA.A212496c2.v393 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 394 36 OMA.A212496c2.v394 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 395 35 OMA.A212496c2.v395 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 396 34 OMA.A212496c2.v396 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 397 35 OMA.A212496c2.v397 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 398 36 OMA.A212496c2.v398 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 399 37 OMA.A212496c2.v399 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 400 38 OMA.A212496c2.v400 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 401 39 OMA.A212496c2.v401 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 402 38 OMA.A212496c2.v402 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 403 37 OMA.A212496c2.v403 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 404 36 OMA.A212496c2.v404 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 405 37 OMA.A212496c2.v405 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 406 36 OMA.A212496c2.v406 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 407 35 OMA.A212496c2.v407 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 408 34 OMA.A212496c2.v408 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 409 35 OMA.A212496c2.v409 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 410 34 OMA.A212496c2.v410 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 411 33 OMA.A212496c2.v411 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 412 32 OMA.A212496c2.v412 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 413 31 OMA.A212496c2.v413 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 414 32 OMA.A212496c2.v414 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 415 31 OMA.A212496c2.v415 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 416 32 OMA.A212496c2.v416 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 417 31 OMA.A212496c2.v417 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 418 30 OMA.A212496c2.v418 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 419 31 OMA.A212496c2.v419 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 420 30 OMA.A212496c2.v420 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 421 31 OMA.A212496c2.v421 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 422 32 OMA.A212496c2.v422 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 423 33 OMA.A212496c2.v423 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 424 34 OMA.A212496c2.v424 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 425 35 OMA.A212496c2.v425 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 426 34 OMA.A212496c2.v426 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 427 33 OMA.A212496c2.v427 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 428 32 OMA.A212496c2.v428 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 429 33 OMA.A212496c2.v429 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 430 32 OMA.A212496c2.v430 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 431 33 OMA.A212496c2.v431 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 432 32 OMA.A212496c2.v432 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 433 33 OMA.A212496c2.v433 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 434 32 OMA.A212496c2.v434 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 435 33 OMA.A212496c2.v435 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 436 32 OMA.A212496c2.v436 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 437 31 OMA.A212496c2.v437 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 438 30 OMA.A212496c2.v438 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 439 31 OMA.A212496c2.v439 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 440 30 OMA.A212496c2.v440 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 441 29 OMA.A212496c2.v441 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 442 28 OMA.A212496c2.v442 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 443 29 OMA.A212496c2.v443 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 444 30 OMA.A212496c2.v444 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 445 29 OMA.A212496c2.v445 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 446 30 OMA.A212496c2.v446 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 447 29 OMA.A212496c2.v447 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 448 28 OMA.A212496c2.v448 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 449 29 OMA.A212496c2.v449 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 450 28 OMA.A212496c2.v450 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 451 27 OMA.A212496c2.v451 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 452 26 OMA.A212496c2.v452 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 453 25 OMA.A212496c2.v453 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 454 26 OMA.A212496c2.v454 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 455 27 OMA.A212496c2.v455 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 456 26 OMA.A212496c2.v456 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 457 27 OMA.A212496c2.v457 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 458 28 OMA.A212496c2.v458 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 459 27 OMA.A212496c2.v459 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 460 28 OMA.A212496c2.v460 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 461 29 OMA.A212496c2.v461 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 462 30 OMA.A212496c2.v462 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 463 31 OMA.A212496c2.v463 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 464 30 OMA.A212496c2.v464 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 465 31 OMA.A212496c2.v465 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 466 32 OMA.A212496c2.v466 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 467 33 OMA.A212496c2.v467 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 468 32 OMA.A212496c2.v468 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 469 31 OMA.A212496c2.v469 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 470 30 OMA.A212496c2.v470 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 471 29 OMA.A212496c2.v471 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 472 30 OMA.A212496c2.v472 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 473 29 OMA.A212496c2.v473 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 474 28 OMA.A212496c2.v474 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 475 29 OMA.A212496c2.v475 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 476 30 OMA.A212496c2.v476 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 477 31 OMA.A212496c2.v477 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 478 32 OMA.A212496c2.v478 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 479 33 OMA.A212496c2.v479 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 480 32 OMA.A212496c2.v480 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 481 31 OMA.A212496c2.v481 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 482 32 OMA.A212496c2.v482 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 483 33 OMA.A212496c2.v483 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 484 34 OMA.A212496c2.v484 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 485 33 OMA.A212496c2.v485 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 486 34 OMA.A212496c2.v486 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 487 35 OMA.A212496c2.v487 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 488 36 OMA.A212496c2.v488 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 489 35 OMA.A212496c2.v489 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 490 36 OMA.A212496c2.v490 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 491 37 OMA.A212496c2.v491 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 492 38 OMA.A212496c2.v492 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 493 37 OMA.A212496c2.v493 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 494 36 OMA.A212496c2.v494 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 495 35 OMA.A212496c2.v495 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 496 34 OMA.A212496c2.v496 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 497 33 OMA.A212496c2.v497 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 498 32 OMA.A212496c2.v498 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 499 33 OMA.A212496c2.v499 (by norm_num) (by norm_num)
  · exact OMA.A212496c2.key 500 32 OMA.A212496c2.v500 (by norm_num) (by norm_num)

