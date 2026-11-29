import OMAStatements.S_arxiv_1807_00908
import Mathlib

/-!
Reduction arxiv-1807.00908.R1 (the map 7n + 1 for n = 1 mod 4, 7n - 1 for n = 3 mod 4,
n / 2 for even n, reaching 1).

By strong induction it suffices that every n at least 2 has an iterate below n.  Writing
n = 128 t + r, the branches taken along the first steps depend only on r and the iterates are
affine in t.  For 104 of the 128 classes the orbit drops below n within at most 8 steps,
uniformly in t (the class of 1 for t at least 1).  The 24 classes left all lie in
n = 3 or 5 (mod 8); they are grouped into two hypotheses by n mod 8.
-/

namespace OMA.R_arxiv_1807_00908_R1

open OMA.S_arxiv_1807_00908

/-- The remaining classes with n = 3 (mod 8) have an iterate below n. -/
def H1 : Prop := ∀ n : ℕ, n % 128 ∈ ({3, 11, 19, 27, 35, 43, 67, 75, 83, 91, 99, 107} : Finset ℕ) →
  ∃ k : ℕ, f^[k] n < n

/-- The remaining classes with n = 5 (mod 8) have an iterate below n. -/
def H2 : Prop := ∀ n : ℕ, n % 128 ∈ ({21, 29, 37, 45, 53, 61, 85, 93, 101, 109, 117, 125} : Finset ℕ) →
  ∃ k : ℕ, f^[k] n < n

lemma st (x y : ℕ)
    (h : (x % 4 = 1 ∧ y = 7 * x + 1) ∨ (x % 4 = 3 ∧ y = 7 * x - 1) ∨ (x % 2 = 0 ∧ y = x / 2)) :
    f x = y := by
  unfold f
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [if_pos h]
  · rw [if_neg (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg (by omega)]

lemma pos_iter (j m : ℕ) (hm : 0 < m) : 0 < f^[j] m := by
  induction j with
  | zero => exact hm
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize f^[j] m = y at ih ⊢
    unfold f
    split_ifs <;> omega

set_option maxHeartbeats 1600000 in
lemma descent (h1 : H1) (h2 : H2) (n : ℕ) (hn : 2 ≤ n) : ∃ k : ℕ, f^[k] n < n := by
  have hr : n % 128 < 128 := Nat.mod_lt _ (by norm_num)
  generalize hs : n % 128 = s at hr
  interval_cases s
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 0 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 0) (64 * t + 0) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 1 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 1) (896 * t + 8) (by omega)]
    rw [st (896 * t + 8) (448 * t + 4) (by omega)]
    rw [st (448 * t + 4) (224 * t + 2) (by omega)]
    rw [st (224 * t + 2) (112 * t + 1) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 2 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 2) (64 * t + 1) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 4 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 4) (64 * t + 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 5 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 5) (896 * t + 36) (by omega)]
    rw [st (896 * t + 36) (448 * t + 18) (by omega)]
    rw [st (448 * t + 18) (224 * t + 9) (by omega)]
    rw [st (224 * t + 9) (1568 * t + 64) (by omega)]
    rw [st (1568 * t + 64) (784 * t + 32) (by omega)]
    rw [st (784 * t + 32) (392 * t + 16) (by omega)]
    rw [st (392 * t + 16) (196 * t + 8) (by omega)]
    rw [st (196 * t + 8) (98 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 6 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 6) (64 * t + 3) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 7 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 7) (896 * t + 48) (by omega)]
    rw [st (896 * t + 48) (448 * t + 24) (by omega)]
    rw [st (448 * t + 24) (224 * t + 12) (by omega)]
    rw [st (224 * t + 12) (112 * t + 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 8 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 8) (64 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 9 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 9) (896 * t + 64) (by omega)]
    rw [st (896 * t + 64) (448 * t + 32) (by omega)]
    rw [st (448 * t + 32) (224 * t + 16) (by omega)]
    rw [st (224 * t + 16) (112 * t + 8) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 10 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 10) (64 * t + 5) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 12 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 12) (64 * t + 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 13 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 13) (896 * t + 92) (by omega)]
    rw [st (896 * t + 92) (448 * t + 46) (by omega)]
    rw [st (448 * t + 46) (224 * t + 23) (by omega)]
    rw [st (224 * t + 23) (1568 * t + 160) (by omega)]
    rw [st (1568 * t + 160) (784 * t + 80) (by omega)]
    rw [st (784 * t + 80) (392 * t + 40) (by omega)]
    rw [st (392 * t + 40) (196 * t + 20) (by omega)]
    rw [st (196 * t + 20) (98 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 14 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 14) (64 * t + 7) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 15 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 15) (896 * t + 104) (by omega)]
    rw [st (896 * t + 104) (448 * t + 52) (by omega)]
    rw [st (448 * t + 52) (224 * t + 26) (by omega)]
    rw [st (224 * t + 26) (112 * t + 13) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 16 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 16) (64 * t + 8) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 17 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 17) (896 * t + 120) (by omega)]
    rw [st (896 * t + 120) (448 * t + 60) (by omega)]
    rw [st (448 * t + 60) (224 * t + 30) (by omega)]
    rw [st (224 * t + 30) (112 * t + 15) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 18 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 18) (64 * t + 9) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 20 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 20) (64 * t + 10) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 22 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 22) (64 * t + 11) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 23 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 23) (896 * t + 160) (by omega)]
    rw [st (896 * t + 160) (448 * t + 80) (by omega)]
    rw [st (448 * t + 80) (224 * t + 40) (by omega)]
    rw [st (224 * t + 40) (112 * t + 20) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 24 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 24) (64 * t + 12) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 25 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 25) (896 * t + 176) (by omega)]
    rw [st (896 * t + 176) (448 * t + 88) (by omega)]
    rw [st (448 * t + 88) (224 * t + 44) (by omega)]
    rw [st (224 * t + 44) (112 * t + 22) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 26 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 26) (64 * t + 13) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 28 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 28) (64 * t + 14) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 30 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 30) (64 * t + 15) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 31 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 31) (896 * t + 216) (by omega)]
    rw [st (896 * t + 216) (448 * t + 108) (by omega)]
    rw [st (448 * t + 108) (224 * t + 54) (by omega)]
    rw [st (224 * t + 54) (112 * t + 27) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 32 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 32) (64 * t + 16) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 33 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 33) (896 * t + 232) (by omega)]
    rw [st (896 * t + 232) (448 * t + 116) (by omega)]
    rw [st (448 * t + 116) (224 * t + 58) (by omega)]
    rw [st (224 * t + 58) (112 * t + 29) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 34 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 34) (64 * t + 17) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 36 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 36) (64 * t + 18) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 38 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 38) (64 * t + 19) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 39 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 39) (896 * t + 272) (by omega)]
    rw [st (896 * t + 272) (448 * t + 136) (by omega)]
    rw [st (448 * t + 136) (224 * t + 68) (by omega)]
    rw [st (224 * t + 68) (112 * t + 34) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 40 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 40) (64 * t + 20) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 41 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 41) (896 * t + 288) (by omega)]
    rw [st (896 * t + 288) (448 * t + 144) (by omega)]
    rw [st (448 * t + 144) (224 * t + 72) (by omega)]
    rw [st (224 * t + 72) (112 * t + 36) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 42 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 42) (64 * t + 21) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 44 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 44) (64 * t + 22) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 46 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 46) (64 * t + 23) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 47 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 47) (896 * t + 328) (by omega)]
    rw [st (896 * t + 328) (448 * t + 164) (by omega)]
    rw [st (448 * t + 164) (224 * t + 82) (by omega)]
    rw [st (224 * t + 82) (112 * t + 41) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 48 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 48) (64 * t + 24) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 49 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 49) (896 * t + 344) (by omega)]
    rw [st (896 * t + 344) (448 * t + 172) (by omega)]
    rw [st (448 * t + 172) (224 * t + 86) (by omega)]
    rw [st (224 * t + 86) (112 * t + 43) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 50 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 50) (64 * t + 25) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 51 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 51) (896 * t + 356) (by omega)]
    rw [st (896 * t + 356) (448 * t + 178) (by omega)]
    rw [st (448 * t + 178) (224 * t + 89) (by omega)]
    rw [st (224 * t + 89) (1568 * t + 624) (by omega)]
    rw [st (1568 * t + 624) (784 * t + 312) (by omega)]
    rw [st (784 * t + 312) (392 * t + 156) (by omega)]
    rw [st (392 * t + 156) (196 * t + 78) (by omega)]
    rw [st (196 * t + 78) (98 * t + 39) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 52 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 52) (64 * t + 26) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 54 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 54) (64 * t + 27) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 55 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 55) (896 * t + 384) (by omega)]
    rw [st (896 * t + 384) (448 * t + 192) (by omega)]
    rw [st (448 * t + 192) (224 * t + 96) (by omega)]
    rw [st (224 * t + 96) (112 * t + 48) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 56 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 56) (64 * t + 28) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 57 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 57) (896 * t + 400) (by omega)]
    rw [st (896 * t + 400) (448 * t + 200) (by omega)]
    rw [st (448 * t + 200) (224 * t + 100) (by omega)]
    rw [st (224 * t + 100) (112 * t + 50) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 58 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 58) (64 * t + 29) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 59 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 59) (896 * t + 412) (by omega)]
    rw [st (896 * t + 412) (448 * t + 206) (by omega)]
    rw [st (448 * t + 206) (224 * t + 103) (by omega)]
    rw [st (224 * t + 103) (1568 * t + 720) (by omega)]
    rw [st (1568 * t + 720) (784 * t + 360) (by omega)]
    rw [st (784 * t + 360) (392 * t + 180) (by omega)]
    rw [st (392 * t + 180) (196 * t + 90) (by omega)]
    rw [st (196 * t + 90) (98 * t + 45) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 60 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 60) (64 * t + 30) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 62 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 62) (64 * t + 31) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 63 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 63) (896 * t + 440) (by omega)]
    rw [st (896 * t + 440) (448 * t + 220) (by omega)]
    rw [st (448 * t + 220) (224 * t + 110) (by omega)]
    rw [st (224 * t + 110) (112 * t + 55) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 64 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 64) (64 * t + 32) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 65 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 65) (896 * t + 456) (by omega)]
    rw [st (896 * t + 456) (448 * t + 228) (by omega)]
    rw [st (448 * t + 228) (224 * t + 114) (by omega)]
    rw [st (224 * t + 114) (112 * t + 57) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 66 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 66) (64 * t + 33) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 68 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 68) (64 * t + 34) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 69 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 69) (896 * t + 484) (by omega)]
    rw [st (896 * t + 484) (448 * t + 242) (by omega)]
    rw [st (448 * t + 242) (224 * t + 121) (by omega)]
    rw [st (224 * t + 121) (1568 * t + 848) (by omega)]
    rw [st (1568 * t + 848) (784 * t + 424) (by omega)]
    rw [st (784 * t + 424) (392 * t + 212) (by omega)]
    rw [st (392 * t + 212) (196 * t + 106) (by omega)]
    rw [st (196 * t + 106) (98 * t + 53) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 70 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 70) (64 * t + 35) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 71 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 71) (896 * t + 496) (by omega)]
    rw [st (896 * t + 496) (448 * t + 248) (by omega)]
    rw [st (448 * t + 248) (224 * t + 124) (by omega)]
    rw [st (224 * t + 124) (112 * t + 62) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 72 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 72) (64 * t + 36) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 73 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 73) (896 * t + 512) (by omega)]
    rw [st (896 * t + 512) (448 * t + 256) (by omega)]
    rw [st (448 * t + 256) (224 * t + 128) (by omega)]
    rw [st (224 * t + 128) (112 * t + 64) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 74 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 74) (64 * t + 37) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 76 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 76) (64 * t + 38) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 77 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 77) (896 * t + 540) (by omega)]
    rw [st (896 * t + 540) (448 * t + 270) (by omega)]
    rw [st (448 * t + 270) (224 * t + 135) (by omega)]
    rw [st (224 * t + 135) (1568 * t + 944) (by omega)]
    rw [st (1568 * t + 944) (784 * t + 472) (by omega)]
    rw [st (784 * t + 472) (392 * t + 236) (by omega)]
    rw [st (392 * t + 236) (196 * t + 118) (by omega)]
    rw [st (196 * t + 118) (98 * t + 59) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 78 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 78) (64 * t + 39) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 79 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 79) (896 * t + 552) (by omega)]
    rw [st (896 * t + 552) (448 * t + 276) (by omega)]
    rw [st (448 * t + 276) (224 * t + 138) (by omega)]
    rw [st (224 * t + 138) (112 * t + 69) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 80 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 80) (64 * t + 40) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 81 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 81) (896 * t + 568) (by omega)]
    rw [st (896 * t + 568) (448 * t + 284) (by omega)]
    rw [st (448 * t + 284) (224 * t + 142) (by omega)]
    rw [st (224 * t + 142) (112 * t + 71) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 82 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 82) (64 * t + 41) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 84 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 84) (64 * t + 42) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 86 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 86) (64 * t + 43) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 87 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 87) (896 * t + 608) (by omega)]
    rw [st (896 * t + 608) (448 * t + 304) (by omega)]
    rw [st (448 * t + 304) (224 * t + 152) (by omega)]
    rw [st (224 * t + 152) (112 * t + 76) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 88 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 88) (64 * t + 44) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 89 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 89) (896 * t + 624) (by omega)]
    rw [st (896 * t + 624) (448 * t + 312) (by omega)]
    rw [st (448 * t + 312) (224 * t + 156) (by omega)]
    rw [st (224 * t + 156) (112 * t + 78) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 90 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 90) (64 * t + 45) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 92 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 92) (64 * t + 46) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 94 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 94) (64 * t + 47) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 95 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 95) (896 * t + 664) (by omega)]
    rw [st (896 * t + 664) (448 * t + 332) (by omega)]
    rw [st (448 * t + 332) (224 * t + 166) (by omega)]
    rw [st (224 * t + 166) (112 * t + 83) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 96 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 96) (64 * t + 48) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 97 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 97) (896 * t + 680) (by omega)]
    rw [st (896 * t + 680) (448 * t + 340) (by omega)]
    rw [st (448 * t + 340) (224 * t + 170) (by omega)]
    rw [st (224 * t + 170) (112 * t + 85) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 98 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 98) (64 * t + 49) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 100 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 100) (64 * t + 50) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 102 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 102) (64 * t + 51) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 103 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 103) (896 * t + 720) (by omega)]
    rw [st (896 * t + 720) (448 * t + 360) (by omega)]
    rw [st (448 * t + 360) (224 * t + 180) (by omega)]
    rw [st (224 * t + 180) (112 * t + 90) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 104 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 104) (64 * t + 52) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 105 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 105) (896 * t + 736) (by omega)]
    rw [st (896 * t + 736) (448 * t + 368) (by omega)]
    rw [st (448 * t + 368) (224 * t + 184) (by omega)]
    rw [st (224 * t + 184) (112 * t + 92) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 106 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 106) (64 * t + 53) (by omega)]
    omega
  · exact h1 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 108 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 108) (64 * t + 54) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 110 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 110) (64 * t + 55) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 111 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 111) (896 * t + 776) (by omega)]
    rw [st (896 * t + 776) (448 * t + 388) (by omega)]
    rw [st (448 * t + 388) (224 * t + 194) (by omega)]
    rw [st (224 * t + 194) (112 * t + 97) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 112 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 112) (64 * t + 56) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 113 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 113) (896 * t + 792) (by omega)]
    rw [st (896 * t + 792) (448 * t + 396) (by omega)]
    rw [st (448 * t + 396) (224 * t + 198) (by omega)]
    rw [st (224 * t + 198) (112 * t + 99) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 114 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 114) (64 * t + 57) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 115 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 115) (896 * t + 804) (by omega)]
    rw [st (896 * t + 804) (448 * t + 402) (by omega)]
    rw [st (448 * t + 402) (224 * t + 201) (by omega)]
    rw [st (224 * t + 201) (1568 * t + 1408) (by omega)]
    rw [st (1568 * t + 1408) (784 * t + 704) (by omega)]
    rw [st (784 * t + 704) (392 * t + 352) (by omega)]
    rw [st (392 * t + 352) (196 * t + 176) (by omega)]
    rw [st (196 * t + 176) (98 * t + 88) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 116 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 116) (64 * t + 58) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 118 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 118) (64 * t + 59) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 119 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 119) (896 * t + 832) (by omega)]
    rw [st (896 * t + 832) (448 * t + 416) (by omega)]
    rw [st (448 * t + 416) (224 * t + 208) (by omega)]
    rw [st (224 * t + 208) (112 * t + 104) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 120 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 120) (64 * t + 60) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 121 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 121) (896 * t + 848) (by omega)]
    rw [st (896 * t + 848) (448 * t + 424) (by omega)]
    rw [st (448 * t + 424) (224 * t + 212) (by omega)]
    rw [st (224 * t + 212) (112 * t + 106) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 122 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 122) (64 * t + 61) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 123 := ⟨n / 128, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 123) (896 * t + 860) (by omega)]
    rw [st (896 * t + 860) (448 * t + 430) (by omega)]
    rw [st (448 * t + 430) (224 * t + 215) (by omega)]
    rw [st (224 * t + 215) (1568 * t + 1504) (by omega)]
    rw [st (1568 * t + 1504) (784 * t + 752) (by omega)]
    rw [st (784 * t + 752) (392 * t + 376) (by omega)]
    rw [st (392 * t + 376) (196 * t + 188) (by omega)]
    rw [st (196 * t + 188) (98 * t + 94) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 124 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 124) (64 * t + 62) (by omega)]
    omega
  · exact h2 n (by rw [hs]; decide)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 126 := ⟨n / 128, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 126) (64 * t + 63) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 127 := ⟨n / 128, by omega⟩
    refine ⟨4, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (128 * t + 127) (896 * t + 888) (by omega)]
    rw [st (896 * t + 888) (448 * t + 444) (by omega)]
    rw [st (448 * t + 444) (224 * t + 222) (by omega)]
    rw [st (224 * t + 222) (112 * t + 111) (by omega)]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_00908.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases e : n = 1
    · exact ⟨0, by rw [e]; rfl⟩
    obtain ⟨k, hk⟩ := descent h1 h2 n (by omega)
    obtain ⟨j, hj⟩ := ih _ hk (pos_iter k n hn)
    exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_arxiv_1807_00908_R1
