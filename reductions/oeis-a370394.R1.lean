import OMAStatements.S_oeis_a370394

/-!
Reduction oeis-a370394.R1 of A370394 (iterate f(x) = 5x + 1 for odd x, floor(x/3) for even x).

By strong induction it suffices that every positive n has an iterate below n.  Writing
n = 54 t + r, the parities along the first few steps depend only on r, and the iterates are
affine in t.  For 51 of the 54 classes the orbit drops below n within at most five steps,
uniformly in t.  The three classes left, n = 9, 27, 45 (mod 54), are exactly n = 9 (mod 18),
where every early step is odd and the orbit grows by about 5/3 per pair of steps; each is
one hypothesis.
-/

namespace OMA.R_oeis_a370394_R1

open OMA.S_oeis_a370394

/-- The class n = 9 (mod 54) has an iterate below n. -/
def H1 : Prop := ∀ n : ℕ, n % 54 = 9 → ∃ k : ℕ, f^[k] n < n

/-- The class n = 27 (mod 54) has an iterate below n. -/
def H2 : Prop := ∀ n : ℕ, n % 54 = 27 → ∃ k : ℕ, f^[k] n < n

/-- The class n = 45 (mod 54) has an iterate below n. -/
def H3 : Prop := ∀ n : ℕ, n % 54 = 45 → ∃ k : ℕ, f^[k] n < n

lemma st (x y : ℕ) (h : (x % 2 = 1 ∧ y = 5 * x + 1) ∨ (x % 2 = 0 ∧ y = x / 3)) : f x = y := by
  unfold f
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [if_pos h]
  · rw [if_neg (by omega)]

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, f^[k] n < n := by
  have hr : n % 54 < 54 := Nat.mod_lt _ (by norm_num)
  generalize hs : n % 54 = s at hr
  interval_cases s
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 0 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 0) (18 * t + 0) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 1 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 1) (270 * t + 6) (by omega)]
    rw [st (270 * t + 6) (90 * t + 2) (by omega)]
    rw [st (90 * t + 2) (30 * t + 0) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 2 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 2) (18 * t + 0) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 3 := ⟨n / 54, by omega⟩
    refine ⟨5, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 3) (270 * t + 16) (by omega)]
    rw [st (270 * t + 16) (90 * t + 5) (by omega)]
    rw [st (90 * t + 5) (450 * t + 26) (by omega)]
    rw [st (450 * t + 26) (150 * t + 8) (by omega)]
    rw [st (150 * t + 8) (50 * t + 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 4 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 4) (18 * t + 1) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 5 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 5) (270 * t + 26) (by omega)]
    rw [st (270 * t + 26) (90 * t + 8) (by omega)]
    rw [st (90 * t + 8) (30 * t + 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 6 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 6) (18 * t + 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 7 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 7) (270 * t + 36) (by omega)]
    rw [st (270 * t + 36) (90 * t + 12) (by omega)]
    rw [st (90 * t + 12) (30 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 8 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 8) (18 * t + 2) (by omega)]
    omega
  · exact h1 n hs
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 10 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 10) (18 * t + 3) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 11 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 11) (270 * t + 56) (by omega)]
    rw [st (270 * t + 56) (90 * t + 18) (by omega)]
    rw [st (90 * t + 18) (30 * t + 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 12 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 12) (18 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 13 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 13) (270 * t + 66) (by omega)]
    rw [st (270 * t + 66) (90 * t + 22) (by omega)]
    rw [st (90 * t + 22) (30 * t + 7) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 14 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 14) (18 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 15 := ⟨n / 54, by omega⟩
    refine ⟨5, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 15) (270 * t + 76) (by omega)]
    rw [st (270 * t + 76) (90 * t + 25) (by omega)]
    rw [st (90 * t + 25) (450 * t + 126) (by omega)]
    rw [st (450 * t + 126) (150 * t + 42) (by omega)]
    rw [st (150 * t + 42) (50 * t + 14) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 16 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 16) (18 * t + 5) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 17 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 17) (270 * t + 86) (by omega)]
    rw [st (270 * t + 86) (90 * t + 28) (by omega)]
    rw [st (90 * t + 28) (30 * t + 9) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 18 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 18) (18 * t + 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 19 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 19) (270 * t + 96) (by omega)]
    rw [st (270 * t + 96) (90 * t + 32) (by omega)]
    rw [st (90 * t + 32) (30 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 20 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 20) (18 * t + 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 21 := ⟨n / 54, by omega⟩
    refine ⟨5, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 21) (270 * t + 106) (by omega)]
    rw [st (270 * t + 106) (90 * t + 35) (by omega)]
    rw [st (90 * t + 35) (450 * t + 176) (by omega)]
    rw [st (450 * t + 176) (150 * t + 58) (by omega)]
    rw [st (150 * t + 58) (50 * t + 19) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 22 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 22) (18 * t + 7) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 23 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 23) (270 * t + 116) (by omega)]
    rw [st (270 * t + 116) (90 * t + 38) (by omega)]
    rw [st (90 * t + 38) (30 * t + 12) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 24 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 24) (18 * t + 8) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 25 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 25) (270 * t + 126) (by omega)]
    rw [st (270 * t + 126) (90 * t + 42) (by omega)]
    rw [st (90 * t + 42) (30 * t + 14) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 26 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 26) (18 * t + 8) (by omega)]
    omega
  · exact h2 n hs
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 28 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 28) (18 * t + 9) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 29 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 29) (270 * t + 146) (by omega)]
    rw [st (270 * t + 146) (90 * t + 48) (by omega)]
    rw [st (90 * t + 48) (30 * t + 16) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 30 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 30) (18 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 31 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 31) (270 * t + 156) (by omega)]
    rw [st (270 * t + 156) (90 * t + 52) (by omega)]
    rw [st (90 * t + 52) (30 * t + 17) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 32 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 32) (18 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 33 := ⟨n / 54, by omega⟩
    refine ⟨5, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 33) (270 * t + 166) (by omega)]
    rw [st (270 * t + 166) (90 * t + 55) (by omega)]
    rw [st (90 * t + 55) (450 * t + 276) (by omega)]
    rw [st (450 * t + 276) (150 * t + 92) (by omega)]
    rw [st (150 * t + 92) (50 * t + 30) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 34 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 34) (18 * t + 11) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 35 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 35) (270 * t + 176) (by omega)]
    rw [st (270 * t + 176) (90 * t + 58) (by omega)]
    rw [st (90 * t + 58) (30 * t + 19) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 36 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 36) (18 * t + 12) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 37 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 37) (270 * t + 186) (by omega)]
    rw [st (270 * t + 186) (90 * t + 62) (by omega)]
    rw [st (90 * t + 62) (30 * t + 20) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 38 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 38) (18 * t + 12) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 39 := ⟨n / 54, by omega⟩
    refine ⟨5, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 39) (270 * t + 196) (by omega)]
    rw [st (270 * t + 196) (90 * t + 65) (by omega)]
    rw [st (90 * t + 65) (450 * t + 326) (by omega)]
    rw [st (450 * t + 326) (150 * t + 108) (by omega)]
    rw [st (150 * t + 108) (50 * t + 36) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 40 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 40) (18 * t + 13) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 41 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 41) (270 * t + 206) (by omega)]
    rw [st (270 * t + 206) (90 * t + 68) (by omega)]
    rw [st (90 * t + 68) (30 * t + 22) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 42 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 42) (18 * t + 14) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 43 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 43) (270 * t + 216) (by omega)]
    rw [st (270 * t + 216) (90 * t + 72) (by omega)]
    rw [st (90 * t + 72) (30 * t + 24) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 44 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 44) (18 * t + 14) (by omega)]
    omega
  · exact h3 n hs
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 46 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 46) (18 * t + 15) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 47 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 47) (270 * t + 236) (by omega)]
    rw [st (270 * t + 236) (90 * t + 78) (by omega)]
    rw [st (90 * t + 78) (30 * t + 26) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 48 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 48) (18 * t + 16) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 49 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 49) (270 * t + 246) (by omega)]
    rw [st (270 * t + 246) (90 * t + 82) (by omega)]
    rw [st (90 * t + 82) (30 * t + 27) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 50 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 50) (18 * t + 16) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 51 := ⟨n / 54, by omega⟩
    refine ⟨5, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 51) (270 * t + 256) (by omega)]
    rw [st (270 * t + 256) (90 * t + 85) (by omega)]
    rw [st (90 * t + 85) (450 * t + 426) (by omega)]
    rw [st (450 * t + 426) (150 * t + 142) (by omega)]
    rw [st (150 * t + 142) (50 * t + 47) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 52 := ⟨n / 54, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 52) (18 * t + 17) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54 * t + 53 := ⟨n / 54, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (54 * t + 53) (270 * t + 266) (by omega)]
    rw [st (270 * t + 266) (90 * t + 88) (by omega)]
    rw [st (90 * t + 88) (30 * t + 29) (by omega)]
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a370394.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := descent h1 h2 h3 n hn
    obtain ⟨j, hj⟩ := ih _ hk
    exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩

end OMA.R_oeis_a370394_R1
