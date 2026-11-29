import OMAStatements.S_oeis_a332843
import Mathlib

-- OEIS A332843 (Angelini and Duff): if n = a + b + c with a, b, c positive decimal substrings of n,
-- then two of the summands are equal.
-- Idea: a substring of n other than n itself is either at most n / 10, or it is the block of all
-- digits after the leading one, n % 10 ^ w with 10 ^ w ≤ n < 10 ^ (w + 1). Three distinct summands
-- can use that block at most once, and the other two are then too small to make up the difference.

open OMA.S_oeis_a332843

lemma OMA.substr_cases {n x : ℕ} (h : IsDecimalSubstring n x) :
    10 * x ≤ n ∨ x = n ∨ ∃ w : ℕ, 10 ^ w ≤ n ∧ n < 10 ^ (w + 1) ∧ x = n % 10 ^ w := by
  obtain ⟨skip, width, hw, hb, rfl⟩ := h
  rcases Nat.eq_zero_or_pos skip with hs | hs
  · subst hs
    simp only [pow_zero, Nat.div_one] at hb ⊢
    by_cases h1 : n < 10 ^ width
    · right; left; exact Nat.mod_eq_of_lt h1
    · by_cases h2 : n < 10 ^ (width + 1)
      · right; right; exact ⟨width, not_lt.mp h1, h2, rfl⟩
      · left
        have hm : n % 10 ^ width < 10 ^ width := Nat.mod_lt _ (by positivity)
        calc 10 * (n % 10 ^ width) ≤ 10 * 10 ^ width := Nat.mul_le_mul_left _ hm.le
          _ = 10 ^ (width + 1) := by ring
          _ ≤ n := not_lt.mp h2
  · left
    have h10 : 10 ≤ 10 ^ skip := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hs) 10
    calc 10 * (n / 10 ^ skip % 10 ^ width) ≤ 10 * (n / 10 ^ skip) :=
          Nat.mul_le_mul_left _ (Nat.mod_le _ _)
      _ ≤ 10 * (n / 10) := Nat.mul_le_mul_left _ (Nat.div_le_div_left h10 (by norm_num))
      _ ≤ n := Nat.mul_div_le n 10

lemma OMA.width_unique {n w v : ℕ} (h1 : 10 ^ w ≤ n) (h2 : n < 10 ^ (w + 1))
    (h3 : 10 ^ v ≤ n) (h4 : n < 10 ^ (v + 1)) : w = v := by
  have a : w < v + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp (lt_of_le_of_lt h1 h4)
  have b : v < w + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp (lt_of_le_of_lt h3 h2)
  omega

lemma OMA.tail_too_big {n x y z w : ℕ} (h1 : 10 ^ w ≤ n) (hx : x = n % 10 ^ w)
    (hy : 10 * y ≤ n) (hz : 10 * z ≤ n) (hs : x + y + z = n) : False := by
  have hM : 0 < 10 ^ w := by positivity
  have hdm := Nat.div_add_mod n (10 ^ w)
  have hxlt : n % 10 ^ w < 10 ^ w := Nat.mod_lt _ hM
  have hL : 0 < n / 10 ^ w := Nat.div_pos h1 hM
  have hP : 10 ^ w ≤ 10 ^ w * (n / 10 ^ w) := Nat.le_mul_of_pos_right _ hL
  generalize 10 ^ w * (n / 10 ^ w) = P at hdm hP
  generalize n % 10 ^ w = r at hx hdm hxlt
  generalize 10 ^ w = M at hxlt hP hM
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a332843.main := by
  intro n a b c ha hb hc sa sb sc hsum
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hab, hac, hbc⟩ := hne
  rcases OMA.substr_cases sa with a1 | a1 | ⟨wa, a1, a2, a3⟩ <;>
  rcases OMA.substr_cases sb with b1 | b1 | ⟨wb, b1, b2, b3⟩ <;>
  rcases OMA.substr_cases sc with c1 | c1 | ⟨wc, c1, c2, c3⟩ <;>
  first
    | omega
    | exact OMA.tail_too_big a1 a3 b1 c1 (by omega)
    | exact OMA.tail_too_big b1 b3 a1 c1 (by omega)
    | exact OMA.tail_too_big c1 c3 a1 b1 (by omega)
    | exact hab (by have := OMA.width_unique a1 a2 b1 b2; subst this; rw [a3, b3])
    | exact hac (by have := OMA.width_unique a1 a2 c1 c2; subst this; rw [a3, c3])
    | exact hbc (by have := OMA.width_unique b1 b2 c1 c2; subst this; rw [b3, c3])
