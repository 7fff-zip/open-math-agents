import OMAStatements.S_oeis_a386885
import Mathlib

/-!
Reduction oeis-a386885.R1 (iterate x to -(x/2) for even x, 3x + 1 for odd x, on the nonzero integers).

The orbit of a nonzero integer stays nonzero, so by strong induction on the absolute value it
suffices that every x other than 1 and -1 has an iterate of smaller absolute value (1 is the
target and -1 reaches it in two steps).  Writing x = 32 t + c with t any integer, the parities
along the first steps depend only on c and the iterates are affine in t.  For 28 of the 32
classes the absolute value drops below that of x within a few steps, uniformly in t (splitting
on the sign of t where needed).  The four classes left, x = 3, 11, 15, 19 (mod 32), are one
hypothesis each.
-/

namespace OMA.R_oeis_a386885_R1

open OMA.S_oeis_a386885

/-- The class x = 3 (mod 32) has an iterate of smaller absolute value. -/
def H1 : Prop := ∀ x : ℤ, x % 32 = 3 → ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs

/-- The class x = 11 (mod 32) has an iterate of smaller absolute value. -/
def H2 : Prop := ∀ x : ℤ, x % 32 = 11 → ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs

/-- The class x = 15 (mod 32) has an iterate of smaller absolute value. -/
def H3 : Prop := ∀ x : ℤ, x % 32 = 15 → ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs

/-- The class x = 19 (mod 32) has an iterate of smaller absolute value. -/
def H4 : Prop := ∀ x : ℤ, x % 32 = 19 → ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs

lemma st (x y : ℤ) (h : (x % 2 = 0 ∧ y = -(x / 2)) ∨ (x % 2 = 1 ∧ y = 3 * x + 1)) : step x = y := by
  unfold step
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [if_pos h]
  · rw [if_neg (by omega)]

lemma ne_zero_step (x : ℤ) (h : x ≠ 0) : step x ≠ 0 := by
  unfold step
  split_ifs <;> omega

lemma iter_ne_zero (k : ℕ) (x : ℤ) (h : x ≠ 0) : step^[k] x ≠ 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ne_zero_step _ ih

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (x : ℤ) (h0 : x ≠ 0) (h1' : x ≠ 1)
    (h2' : x ≠ -1) : ∃ k : ℕ, (step^[k] x).natAbs < x.natAbs := by
  have hr : 0 ≤ x % 32 := Int.emod_nonneg _ (by norm_num)
  have hr' : x % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨s, hs0⟩ : ∃ s : ℕ, x % 32 = s := ⟨(x % 32).toNat, by omega⟩
  have hs32 : s < 32 := by omega
  have hs : x % 32 = s := hs0
  interval_cases s
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 0 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 0) (-16 * t + 0) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 1 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 1) (96 * t + 4) (by omega)]
    rw [st (96 * t + 4) (-48 * t - 2) (by omega)]
    rw [st (-48 * t - 2) (24 * t + 1) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 2 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 2) (-16 * t - 1) (by omega)]
    omega
  · exact h1 x hs
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 4 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 4) (-16 * t - 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 5 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 5) (96 * t + 16) (by omega)]
    rw [st (96 * t + 16) (-48 * t - 8) (by omega)]
    rw [st (-48 * t - 8) (24 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 6 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 6) (-16 * t - 3) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 7 := ⟨x / 32, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 7) (96 * t + 22) (by omega)]
    rw [st (96 * t + 22) (-48 * t - 11) (by omega)]
    rw [st (-48 * t - 11) (-144 * t - 32) (by omega)]
    rw [st (-144 * t - 32) (72 * t + 16) (by omega)]
    rw [st (72 * t + 16) (-36 * t - 8) (by omega)]
    rw [st (-36 * t - 8) (18 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 8 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 8) (-16 * t - 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 9 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 9) (96 * t + 28) (by omega)]
    rw [st (96 * t + 28) (-48 * t - 14) (by omega)]
    rw [st (-48 * t - 14) (24 * t + 7) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 10 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 10) (-16 * t - 5) (by omega)]
    omega
  · exact h2 x hs
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 12 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 12) (-16 * t - 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 13 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 13) (96 * t + 40) (by omega)]
    rw [st (96 * t + 40) (-48 * t - 20) (by omega)]
    rw [st (-48 * t - 20) (24 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 14 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 14) (-16 * t - 7) (by omega)]
    omega
  · exact h3 x hs
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 16 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 16) (-16 * t - 8) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 17 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 17) (96 * t + 52) (by omega)]
    rw [st (96 * t + 52) (-48 * t - 26) (by omega)]
    rw [st (-48 * t - 26) (24 * t + 13) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 18 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 18) (-16 * t - 9) (by omega)]
    omega
  · exact h4 x hs
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 20 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 20) (-16 * t - 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 21 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 21) (96 * t + 64) (by omega)]
    rw [st (96 * t + 64) (-48 * t - 32) (by omega)]
    rw [st (-48 * t - 32) (24 * t + 16) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 22 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 22) (-16 * t - 11) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 23 := ⟨x / 32, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 23) (96 * t + 70) (by omega)]
    rw [st (96 * t + 70) (-48 * t - 35) (by omega)]
    rw [st (-48 * t - 35) (-144 * t - 104) (by omega)]
    rw [st (-144 * t - 104) (72 * t + 52) (by omega)]
    rw [st (72 * t + 52) (-36 * t - 26) (by omega)]
    rw [st (-36 * t - 26) (18 * t + 13) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 24 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 24) (-16 * t - 12) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 25 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 25) (96 * t + 76) (by omega)]
    rw [st (96 * t + 76) (-48 * t - 38) (by omega)]
    rw [st (-48 * t - 38) (24 * t + 19) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 26 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 26) (-16 * t - 13) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 27 := ⟨x / 32, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 27) (96 * t + 82) (by omega)]
    rw [st (96 * t + 82) (-48 * t - 41) (by omega)]
    rw [st (-48 * t - 41) (-144 * t - 122) (by omega)]
    rw [st (-144 * t - 122) (72 * t + 61) (by omega)]
    rw [st (72 * t + 61) (216 * t + 184) (by omega)]
    rw [st (216 * t + 184) (-108 * t - 92) (by omega)]
    rw [st (-108 * t - 92) (54 * t + 46) (by omega)]
    rw [st (54 * t + 46) (-27 * t - 23) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 28 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 28) (-16 * t - 14) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 29 := ⟨x / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 29) (96 * t + 88) (by omega)]
    rw [st (96 * t + 88) (-48 * t - 44) (by omega)]
    rw [st (-48 * t - 44) (24 * t + 22) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 30 := ⟨x / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 30) (-16 * t - 15) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 32 * t + 31 := ⟨x / 32, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 31) (96 * t + 94) (by omega)]
    rw [st (96 * t + 94) (-48 * t - 47) (by omega)]
    rw [st (-48 * t - 47) (-144 * t - 140) (by omega)]
    rw [st (-144 * t - 140) (72 * t + 70) (by omega)]
    rw [st (72 * t + 70) (-36 * t - 35) (by omega)]
    rw [st (-36 * t - 35) (-108 * t - 104) (by omega)]
    rw [st (-108 * t - 104) (54 * t + 52) (by omega)]
    rw [st (54 * t + 52) (-27 * t - 26) (by omega)]
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a386885.main := by
  intro h1 h2 h3 h4 x
  induction hn : x.natAbs using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h0
    by_cases e1 : x = 1
    · exact ⟨0, by rw [e1]; rfl⟩
    by_cases e2 : x = -1
    · exact ⟨2, by rw [e2]; decide⟩
    obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 x h0 e1 e2
    obtain ⟨j, hj⟩ := ih _ (hn ▸ hk) _ rfl (iter_ne_zero k x h0)
    exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_oeis_a386885_R1
