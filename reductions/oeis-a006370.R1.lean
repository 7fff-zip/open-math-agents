import OMAStatements.S_oeis_a006370
import Mathlib

/-!
Reduction oeis-a006370.R1 of A006370 (the Collatz map, reaching 1).

By strong induction it suffices that every n at least 2 has an iterate below n.  Writing
n = 32 t + r, the parities along the first steps depend only on r and the iterates are affine
in t.  For 28 of the 32 classes the orbit drops below n within at most eight steps, uniformly
in t (the class of 1 for t at least 1).  The four classes left, n = 7, 15, 27, 31 (mod 32),
are one hypothesis each.
-/

namespace OMA.R_oeis_a006370_R1

open OMA.S_oeis_a006370

/-- The class n = 7 (mod 32) has an iterate below n. -/
def H1 : Prop := ∀ n : ℕ, n % 32 = 7 → ∃ k : ℕ, collatzStep^[k] n < n

/-- The class n = 15 (mod 32) has an iterate below n. -/
def H2 : Prop := ∀ n : ℕ, n % 32 = 15 → ∃ k : ℕ, collatzStep^[k] n < n

/-- The class n = 27 (mod 32) has an iterate below n. -/
def H3 : Prop := ∀ n : ℕ, n % 32 = 27 → ∃ k : ℕ, collatzStep^[k] n < n

/-- The class n = 31 (mod 32) has an iterate below n. -/
def H4 : Prop := ∀ n : ℕ, n % 32 = 31 → ∃ k : ℕ, collatzStep^[k] n < n

lemma st (x y : ℕ) (h : (x % 2 = 0 ∧ y = x / 2) ∨ (x % 2 = 1 ∧ y = 3 * x + 1)) :
    collatzStep x = y := by
  unfold collatzStep
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg (by rw [Nat.even_iff]; omega)]

lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  have hr : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  generalize hs : n % 32 = s at hr
  interval_cases s
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 0 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 0) (16 * t + 0) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 1 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 1) (96 * t + 4) (by omega)]
    rw [st (96 * t + 4) (48 * t + 2) (by omega)]
    rw [st (48 * t + 2) (24 * t + 1) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 2 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 2) (16 * t + 1) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 3 := ⟨n / 32, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 3) (96 * t + 10) (by omega)]
    rw [st (96 * t + 10) (48 * t + 5) (by omega)]
    rw [st (48 * t + 5) (144 * t + 16) (by omega)]
    rw [st (144 * t + 16) (72 * t + 8) (by omega)]
    rw [st (72 * t + 8) (36 * t + 4) (by omega)]
    rw [st (36 * t + 4) (18 * t + 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 4 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 4) (16 * t + 2) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 5 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 5) (96 * t + 16) (by omega)]
    rw [st (96 * t + 16) (48 * t + 8) (by omega)]
    rw [st (48 * t + 8) (24 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 6 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 6) (16 * t + 3) (by omega)]
    omega
  · exact h1 n hs
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 8 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 8) (16 * t + 4) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 9 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 9) (96 * t + 28) (by omega)]
    rw [st (96 * t + 28) (48 * t + 14) (by omega)]
    rw [st (48 * t + 14) (24 * t + 7) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 10 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 10) (16 * t + 5) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 11 := ⟨n / 32, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 11) (96 * t + 34) (by omega)]
    rw [st (96 * t + 34) (48 * t + 17) (by omega)]
    rw [st (48 * t + 17) (144 * t + 52) (by omega)]
    rw [st (144 * t + 52) (72 * t + 26) (by omega)]
    rw [st (72 * t + 26) (36 * t + 13) (by omega)]
    rw [st (36 * t + 13) (108 * t + 40) (by omega)]
    rw [st (108 * t + 40) (54 * t + 20) (by omega)]
    rw [st (54 * t + 20) (27 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 12 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 12) (16 * t + 6) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 13 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 13) (96 * t + 40) (by omega)]
    rw [st (96 * t + 40) (48 * t + 20) (by omega)]
    rw [st (48 * t + 20) (24 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 14 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 14) (16 * t + 7) (by omega)]
    omega
  · exact h2 n hs
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 16 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 16) (16 * t + 8) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 17 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 17) (96 * t + 52) (by omega)]
    rw [st (96 * t + 52) (48 * t + 26) (by omega)]
    rw [st (48 * t + 26) (24 * t + 13) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 18 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 18) (16 * t + 9) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 19 := ⟨n / 32, by omega⟩
    refine ⟨6, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 19) (96 * t + 58) (by omega)]
    rw [st (96 * t + 58) (48 * t + 29) (by omega)]
    rw [st (48 * t + 29) (144 * t + 88) (by omega)]
    rw [st (144 * t + 88) (72 * t + 44) (by omega)]
    rw [st (72 * t + 44) (36 * t + 22) (by omega)]
    rw [st (36 * t + 22) (18 * t + 11) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 20 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 20) (16 * t + 10) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 21 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 21) (96 * t + 64) (by omega)]
    rw [st (96 * t + 64) (48 * t + 32) (by omega)]
    rw [st (48 * t + 32) (24 * t + 16) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 22 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 22) (16 * t + 11) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 23 := ⟨n / 32, by omega⟩
    refine ⟨8, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 23) (96 * t + 70) (by omega)]
    rw [st (96 * t + 70) (48 * t + 35) (by omega)]
    rw [st (48 * t + 35) (144 * t + 106) (by omega)]
    rw [st (144 * t + 106) (72 * t + 53) (by omega)]
    rw [st (72 * t + 53) (216 * t + 160) (by omega)]
    rw [st (216 * t + 160) (108 * t + 80) (by omega)]
    rw [st (108 * t + 80) (54 * t + 40) (by omega)]
    rw [st (54 * t + 40) (27 * t + 20) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 24 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 24) (16 * t + 12) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 25 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 25) (96 * t + 76) (by omega)]
    rw [st (96 * t + 76) (48 * t + 38) (by omega)]
    rw [st (48 * t + 38) (24 * t + 19) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 26 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 26) (16 * t + 13) (by omega)]
    omega
  · exact h3 n hs
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 28 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 28) (16 * t + 14) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 29 := ⟨n / 32, by omega⟩
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 29) (96 * t + 88) (by omega)]
    rw [st (96 * t + 88) (48 * t + 44) (by omega)]
    rw [st (48 * t + 44) (24 * t + 22) (by omega)]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 30 := ⟨n / 32, by omega⟩
    refine ⟨1, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [st (32 * t + 30) (16 * t + 15) (by omega)]
    omega
  · exact h4 n hs

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a006370.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases e : n = 1
    · exact ⟨0, by rw [e]; rfl⟩
    obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 n (by omega)
    have hpos : 0 < collatzStep^[k] n := by
      rcases Nat.eq_zero_or_pos (collatzStep^[k] n) with h0 | h0
      · exfalso
        have key : ∀ j m, 0 < m → 0 < collatzStep^[j] m := by
          intro j
          induction j with
          | zero => intro m hm; exact hm
          | succ j ihj =>
            intro m hm
            rw [Function.iterate_succ_apply']
            have := ihj m hm
            generalize collatzStep^[j] m = y at this ⊢
            unfold collatzStep
            split_ifs with he
            · rw [Nat.even_iff] at he; omega
            · omega
        have := key k n hn
        omega
      · exact h0
    obtain ⟨j, hj⟩ := ih _ hk hpos
    exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_oeis_a006370_R1
