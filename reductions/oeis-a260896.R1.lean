import OMAStatements.S_oeis_a260896
import Mathlib

namespace OMA.R_oeis_a260896_R1

open OMA.S_oeis_a260896

/-- Boundary values of the first kind: `n = 2 h^2 + h k` for a solution of `k^2 = 2 h^2 + 1`
(`n = 14, 492, 16730, ...`). -/
def H1 : Prop := ∀ h k n : ℕ, k ^ 2 = 2 * h ^ 2 + 1 → n = 2 * h ^ 2 + h * k → 14 < n →
  0 < OMA.S_oeis_a260896.a n

/-- Boundary values of the second kind: `n = k^2 + h k` for a solution of `k^2 + 1 = 2 h^2`
(`n = 2, 84, 2870, ...`). -/
def H2 : Prop := ∀ h k n : ℕ, k ^ 2 + 1 = 2 * h ^ 2 → n = k ^ 2 + h * k → 14 < n →
  0 < OMA.S_oeis_a260896.a n

-- A witness `m` with its `k` and `h` makes `a n` positive: the range bounds of the definition
-- follow from the four inequalities.
lemma pos_of_witness (n m h k : ℕ) (h1 : 2 * n ^ 2 < m * k ^ 2) (h2 : m * k ^ 2 < 2 * (n + 1) ^ 2)
    (h3 : 2 * n ^ 2 < 2 * m * h ^ 2) (h4 : 2 * m * h ^ 2 < 2 * (n + 1) ^ 2) : 0 < a n := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h1
    · exact h0
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at h1
    · exact h0
  unfold a
  refine Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
    ⟨k, Finset.mem_range.mpr ?_, h1, h2⟩, ⟨h, Finset.mem_range.mpr ?_, h3, h4⟩⟩⟩
  · have hk2 : 0 < k ^ 2 := by positivity
    have : m ≤ m * k ^ 2 := Nat.le_mul_of_pos_right m hk2
    omega
  · by_contra hc
    have hc' : 2 * (n + 1) ≤ k := by omega
    have h5 : (2 * (n + 1)) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hc' 2
    have h6 : k ^ 2 ≤ m * k ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h7 : (2 * (n + 1)) ^ 2 = 4 * (n + 1) ^ 2 := by ring
    have h8 : 0 < (n + 1) ^ 2 := by positivity
    omega
  · by_contra hc
    have hc' : n + 2 ≤ h := by omega
    have h5 : (n + 2) ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hc' 2
    have h6 : h ^ 2 ≤ m * h ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h7 : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    have h8 : 2 * m * h ^ 2 = 2 * (m * h ^ 2) := by ring
    omega

-- Inside the range of a pair with `k^2 = 2 h^2 + 1`: any `m` with `n^2 < m h^2 ≤ n^2 + h^2` is a witness.
lemma plus_aux (h k n m : ℕ) (hh : 0 < h) (hk : k ^ 2 = 2 * h ^ 2 + 1)
    (h1 : 2 * h ^ 2 < n + h * k) (h2 : n < 2 * h ^ 2 + h * k)
    (e1 : n ^ 2 < m * h ^ 2) (e2 : m * h ^ 2 ≤ n ^ 2 + h ^ 2) : 0 < a n := by
  have hh2 : 0 < h ^ 2 := by positivity
  have key : (n ^ 2 + h ^ 2) * k ^ 2 < 2 * (n + 1) ^ 2 * h ^ 2 := by
    zify at hk h1 h2 ⊢
    have d1 : (0 : ℤ) < (h : ℤ) * k - ((n : ℤ) - 2 * (h : ℤ) ^ 2) := by linarith
    have d2 : (0 : ℤ) < (h : ℤ) * k + ((n : ℤ) - 2 * (h : ℤ) ^ 2) := by linarith
    have d3 := mul_pos d1 d2
    have d4 : (h : ℤ) ^ 2 * (k : ℤ) ^ 2 = (h : ℤ) ^ 2 * (2 * (h : ℤ) ^ 2 + 1) := by rw [hk]
    rw [hk]
    nlinarith [d3, d4]
  have e3 : m * k ^ 2 < 2 * (n + 1) ^ 2 := by
    have hlt : m * k ^ 2 * h ^ 2 < 2 * (n + 1) ^ 2 * h ^ 2 := by
      calc m * k ^ 2 * h ^ 2 = (m * h ^ 2) * k ^ 2 := by ring
        _ ≤ (n ^ 2 + h ^ 2) * k ^ 2 := Nat.mul_le_mul_right _ e2
        _ < 2 * (n + 1) ^ 2 * h ^ 2 := key
    exact Nat.lt_of_mul_lt_mul_right hlt
  have e4 : m * k ^ 2 = 2 * (m * h ^ 2) + m := by rw [hk]; ring
  have e5 : 2 * m * h ^ 2 = 2 * (m * h ^ 2) := by ring
  refine pos_of_witness n m h k ?_ e3 ?_ ?_
  · rw [e4]; omega
  · rw [e5]; omega
  · rw [e5]; omega

lemma plus_int (h k n : ℕ) (hh : 0 < h) (hk : k ^ 2 = 2 * h ^ 2 + 1)
    (h1 : 2 * h ^ 2 < n + h * k) (h2 : n < 2 * h ^ 2 + h * k) : 0 < a n := by
  have hh2 : 0 < h ^ 2 := by positivity
  refine plus_aux h k n (n ^ 2 / h ^ 2 + 1) hh hk h1 h2 ?_ ?_
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add hh2
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

-- Inside the range of a pair with `k^2 + 1 = 2 h^2`: any `m` with `2 n^2 < m k^2 ≤ 2 n^2 + k^2` is a witness.
lemma minus_aux (h k n m : ℕ) (hh : 0 < h) (hk : k ^ 2 + 1 = 2 * h ^ 2)
    (h1 : k ^ 2 < n + h * k) (h2 : n < k ^ 2 + h * k)
    (e1 : 2 * n ^ 2 < m * k ^ 2) (e2 : m * k ^ 2 ≤ 2 * n ^ 2 + k ^ 2) : 0 < a n := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hk2 : 0 < k ^ 2 := by omega
  have key : (2 * n ^ 2 + k ^ 2) * (k ^ 2 + 1) < 2 * (n + 1) ^ 2 * k ^ 2 := by
    zify at hk h1 h2 ⊢
    have d1 : (0 : ℤ) < (h : ℤ) * k - ((n : ℤ) - (k : ℤ) ^ 2) := by linarith
    have d2 : (0 : ℤ) < (h : ℤ) * k + ((n : ℤ) - (k : ℤ) ^ 2) := by linarith
    have d3 := mul_pos d1 d2
    have d4 : (k : ℤ) ^ 2 * ((k : ℤ) ^ 2 + 1) = (k : ℤ) ^ 2 * (2 * (h : ℤ) ^ 2) := by rw [hk]
    nlinarith [d3, d4]
  have e3 : m * (k ^ 2 + 1) < 2 * (n + 1) ^ 2 := by
    have hlt : m * (k ^ 2 + 1) * k ^ 2 < 2 * (n + 1) ^ 2 * k ^ 2 := by
      calc m * (k ^ 2 + 1) * k ^ 2 = (m * k ^ 2) * (k ^ 2 + 1) := by ring
        _ ≤ (2 * n ^ 2 + k ^ 2) * (k ^ 2 + 1) := Nat.mul_le_mul_right _ e2
        _ < 2 * (n + 1) ^ 2 * k ^ 2 := key
    exact Nat.lt_of_mul_lt_mul_right hlt
  have e4 : m * (k ^ 2 + 1) = m * k ^ 2 + m := by ring
  have e5 : 2 * m * h ^ 2 = m * k ^ 2 + m := by
    have : 2 * m * h ^ 2 = m * (2 * h ^ 2) := by ring
    rw [this, ← hk]; ring
  rw [e4] at e3
  refine pos_of_witness n m h k e1 ?_ ?_ ?_
  · omega
  · rw [e5]; omega
  · rw [e5]; omega

lemma minus_int (h k n : ℕ) (hh : 0 < h) (hk : k ^ 2 + 1 = 2 * h ^ 2)
    (h1 : k ^ 2 < n + h * k) (h2 : n < k ^ 2 + h * k) : 0 < a n := by
  have hk2 : 0 < k ^ 2 := by omega
  refine minus_aux h k n (2 * n ^ 2 / k ^ 2 + 1) hh hk h1 h2 ?_ ?_
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add hk2
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260896.main := by
  intro hp hm
  have inv : ∀ N : ℕ, ∃ h k U : ℕ, 0 < h ∧
      ((k ^ 2 = 2 * h ^ 2 + 1 ∧ U = 2 * h ^ 2 + h * k) ∨
        (k ^ 2 + 1 = 2 * h ^ 2 ∧ U = k ^ 2 + h * k)) ∧
      N ≤ U ∧ ∀ n : ℕ, 14 < n → n ≤ U → 0 < a n := by
    intro N
    induction N with
    | zero =>
      exact ⟨2, 3, 14, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num,
        fun n h1 h2 => by omega⟩
    | succ N ih =>
      obtain ⟨h, k, U, hh, htype, hNU, hcov⟩ := ih
      by_cases hle : N + 1 ≤ U
      · exact ⟨h, k, U, hh, htype, hle, hcov⟩
      · have ha : 0 < h ^ 2 := by positivity
        have x1 : (2 * h + k) ^ 2 = 4 * h ^ 2 + 4 * (h * k) + k ^ 2 := by ring
        have x2 : (h + k) ^ 2 = h ^ 2 + 2 * (h * k) + k ^ 2 := by ring
        have x3 : (h + k) * (2 * h + k) = 2 * h ^ 2 + 3 * (h * k) + k ^ 2 := by ring
        rcases htype with ⟨hk, hU⟩ | ⟨hk, hU⟩
        · -- the next pair `(h + k, 2 h + k)` solves `k^2 + 1 = 2 h^2`
          have heq : (2 * h + k) ^ 2 + 1 = 2 * (h + k) ^ 2 := by omega
          refine ⟨h + k, 2 * h + k, (2 * h + k) ^ 2 + (h + k) * (2 * h + k), by omega,
            Or.inr ⟨heq, rfl⟩, by omega, ?_⟩
          intro n hn hnU
          rcases Nat.lt_or_ge U n with hlt | hge
          · rcases Nat.lt_or_ge n ((2 * h + k) ^ 2 + (h + k) * (2 * h + k)) with hlt2 | hge2
            · exact minus_int (h + k) (2 * h + k) n (by omega) heq (by omega) hlt2
            · exact hm (h + k) (2 * h + k) n heq (by omega) hn
          · exact hcov n hn hge
        · -- the next pair `(h + k, 2 h + k)` solves `k^2 = 2 h^2 + 1`
          have heq : (2 * h + k) ^ 2 = 2 * (h + k) ^ 2 + 1 := by omega
          refine ⟨h + k, 2 * h + k, 2 * (h + k) ^ 2 + (h + k) * (2 * h + k), by omega,
            Or.inl ⟨heq, rfl⟩, by omega, ?_⟩
          intro n hn hnU
          rcases Nat.lt_or_ge U n with hlt | hge
          · rcases Nat.lt_or_ge n (2 * (h + k) ^ 2 + (h + k) * (2 * h + k)) with hlt2 | hge2
            · exact plus_int (h + k) (2 * h + k) n (by omega) heq (by omega) hlt2
            · exact hp (h + k) (2 * h + k) n heq (by omega) hn
          · exact hcov n hn hge
  intro n hn
  obtain ⟨h, k, U, -, -, hnU, hcov⟩ := inv n
  exact hcov n hn hnU

end OMA.R_oeis_a260896_R1
