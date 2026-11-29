import OMAStatements.S_oeis_a205573

namespace A205573Aux
open OMA.S_oeis_a205573

/-- Walks on the half line with a loop at 0. -/
def W : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => (if i = 0 then W k 0 j else W k (i - 1) j) + W k (i + 1) j

lemma W_zero (k i j : ℕ) (h : k + j < i) : W k i j = 0 := by
  induction k generalizing i with
  | zero => simp [W]; omega
  | succ k ih =>
    simp only [W]
    rw [if_neg (by omega), ih (i - 1) (by omega), ih (i + 1) (by omega)]

def f (k i : ℕ) : ℕ := if i ≤ k then Nat.choose k ((k - i) / 2) else 0

lemma f_succ (k i : ℕ) : f (k + 1) i = (if i = 0 then f k 0 else f k (i - 1)) + f k (i + 1) := by
  unfold f
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [if_true, Nat.zero_le, Nat.sub_zero]
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      rw [if_pos (by omega)]
      have h1 : (2 * t + 1) / 2 = t := by omega
      have h2 : (2 * t - 1) / 2 = t - 1 := by omega
      have h3 : 2 * t / 2 = t := by omega
      rw [h1, h2, h3]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show 2 * (s + 1) + 1 = (2 * (s+1)) + 1 by ring, Nat.choose_succ_succ', add_comm]
    · rw [if_pos (by omega)]
      have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have h2 : (2 * t + 1 - 1) / 2 = t := by omega
      have h3 : (2 * t + 1) / 2 = t := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ', Nat.choose_symm_half]
  · simp only [if_neg (show i ≠ 0 by omega)]
    by_cases hk : i ≤ k + 1
    · rw [if_pos hk, if_pos (show i - 1 ≤ k by omega)]
      by_cases hk2 : i + 1 ≤ k
      · rw [if_pos hk2]
        have e2 : (k - (i - 1)) / 2 = (k + 1 - i) / 2 := by omega
        have e3 : (k - (i + 1)) / 2 = (k + 1 - i) / 2 - 1 := by omega
        obtain ⟨s, hs⟩ : ∃ s, (k + 1 - i) / 2 = s + 1 := ⟨(k + 1 - i) / 2 - 1, by omega⟩
        rw [e2, e3, hs, Nat.add_sub_cancel, Nat.choose_succ_succ', add_comm]
      · rw [if_neg hk2, (show (k + 1 - i) / 2 = 0 by omega), (show (k - (i - 1)) / 2 = 0 by omega)]
        simp
    · rw [if_neg hk, if_neg (show ¬ (i - 1 ≤ k) by omega), if_neg (show ¬ (i + 1 ≤ k) by omega)]

lemma W_f (k : ℕ) : ∀ i, W k i 0 = f k i := by
  induction k with
  | zero =>
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [W, f]
    · simp [W, f]
  | succ k ih =>
    intro i
    rw [f_succ, W]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [ih]
    · rw [if_neg (by omega), if_neg (by omega), ih, ih]

lemma B_mul (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (p q : Fin (n + 1)) :
    (B n * X) p q = (if h : 0 < p.val then X ⟨p.val - 1, by omega⟩ q else 0) +
      (if h : p.val + 1 < n + 1 then X ⟨p.val + 1, h⟩ q else 0) +
      (if p.val = n then X p q else 0) := by
  rw [Matrix.mul_apply]
  have hr : ∀ r : Fin (n + 1), B n p r * X r q =
      (if r.val + 1 = p.val then X r q else 0) + (if p.val + 1 = r.val then X r q else 0) +
      (if r = p ∧ p.val = n then X r q else 0) := by
    intro r
    have := r.isLt
    have := p.isLt
    unfold B
    by_cases h1 : r.val + 1 = p.val
    · rw [if_pos (Or.inr (Or.inl h1)), if_pos h1, if_neg (by omega), if_neg (by
        rintro ⟨rfl, _⟩; omega)]
      simp
    · by_cases h2 : p.val + 1 = r.val
      · rw [if_pos (Or.inl h2), if_neg h1, if_pos h2, if_neg (by rintro ⟨rfl, _⟩; omega)]
        simp
      · rw [if_neg h1, if_neg h2]
        by_cases h3 : r = p ∧ p.val = n
        · obtain ⟨rfl, h4⟩ := h3
          rw [if_pos (Or.inr (Or.inr ⟨h4, h4⟩)), if_pos ⟨rfl, h4⟩]
          simp
        · rw [if_neg h3, if_neg]
          · simp
          · rintro (h | h | ⟨h5, h6⟩)
            · exact h2 h
            · exact h1 h
            · exact h3 ⟨Fin.ext (by omega), h5⟩
  simp_rw [hr, Finset.sum_add_distrib]
  congr 1
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨p.val - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro hb2
        exact hb (Fin.ext (by simp; omega))
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (by omega)]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨p.val + 1, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro hb2
        exact hb (Fin.ext (by simp; omega))
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      have := b.isLt
      rw [if_neg (by omega)]
  · split_ifs with h
    · rw [Finset.sum_eq_single p]
      · rw [if_pos ⟨rfl, h⟩]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨hb2, _⟩
        exact hb hb2
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (by rintro ⟨_, h'⟩; exact h h')]

lemma pow_entry (n : ℕ) (k : ℕ) : ∀ p q : Fin (n + 1), k < p.val + q.val + 2 →
    (B n ^ k) p q = W k (n - p.val) (n - q.val) := by
  induction k with
  | zero =>
    intro p q _
    rw [pow_zero, Matrix.one_apply, W]
    have := p.isLt
    have := q.isLt
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Fin.ext (by omega))
  | succ k ih =>
    intro p q hk
    have hp := p.isLt
    have hq := q.isLt
    rw [pow_succ', B_mul, W]
    by_cases h0 : 0 < p.val <;> by_cases hpn : p.val = n
    · have hl : ¬ (p.val + 1 < n + 1) := by omega
      have hn0 : n - p.val = 0 := by omega
      simp only [dif_pos h0, dif_neg hl, if_pos hpn, hn0, if_true, add_zero]
      rw [ih _ q (by simp; omega), ih p q (by omega), hn0, add_comm]
      congr 2
      simp; omega
    · have hl : p.val + 1 < n + 1 := by omega
      have hn0 : n - p.val ≠ 0 := by omega
      simp only [dif_pos h0, dif_pos hl, if_neg hpn, if_neg hn0, add_zero]
      rw [ih _ q (by simp; omega), ih _ q (by simp; omega)]
      rw [show n - (p.val - 1) = n - p.val + 1 by omega,
        show n - (p.val + 1) = n - p.val - 1 by omega, add_comm]
    · have hl : ¬ (p.val + 1 < n + 1) := by omega
      have hn0 : n - p.val = 0 := by omega
      simp only [dif_neg h0, dif_neg hl, if_pos hpn, hn0, if_true, zero_add]
      rw [ih p q (by omega), hn0, W_zero k (0 + 1) (n - q.val) (by omega), add_zero]
    · have hl : p.val + 1 < n + 1 := by omega
      have hn0 : n - p.val ≠ 0 := by omega
      simp only [dif_neg h0, dif_pos hl, if_neg hpn, if_neg hn0, add_zero, zero_add]
      rw [ih _ q (by simp; omega), W_zero k (n - p.val + 1) (n - q.val) (by omega), add_zero]
      congr 1

theorem part1 (n j : ℕ) (h : j ≤ 2 * n + 1) : M n j = Nat.choose j (j / 2) := by
  unfold M
  rw [pow_entry n j _ _ (by simp; omega)]
  simp only [Fin.val_last, Nat.sub_self]
  rw [W_f, f, if_pos (Nat.zero_le _), Nat.sub_zero]

end A205573Aux

open OMA.S_oeis_a205573 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205573.main := by
  refine ⟨fun n j h => A205573Aux.part1 n j h, fun j => ⟨j, fun n hn => A205573Aux.part1 n j (by omega)⟩⟩

-- The statement statements/oeis-a205573.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
