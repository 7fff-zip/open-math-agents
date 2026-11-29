import OMAStatements.S_oeis_a323013

/-!
# oeis-a323013: the first three columns are differences of Fibonacci numbers

With `x = 3m` and `F = Nat.fib`, the first three columns have closed forms:
* column 1: `T(2m) = F(3m)` and `T(2m+1) = F(3m+2)`;
* column 2: `T(2m) = F(3m+1)` and `T(2m+1) = F(3m+2) + F(3m)`;
* column 3: `T(2m) = F(3m+1) + F(3m-1) + F(3m-3)` and `T(2m+1) = F(3m+3) + F(3m)`.
In each case the least Fibonacci number above `T` is `F(i)` with `F(i-1) ≤ T`, and `F(i) - T` is again a
Fibonacci number. All identities are linear in `F(x)` and `F(x+1)`.
-/

-- Problem: OEIS A323013 (Fibonacci differences in the first three columns)
-- Credit: @SulkBash

open OMA.S_oeis_a323013

namespace A323013

lemma col_even (m : ℕ) : col (2 * m) = Nat.fib (3 * m) := by
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  simp [col, h1, h2]

lemma col_odd (m : ℕ) : col (2 * m + 1) = Nat.fib (3 * m + 2) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [col, h1, h2]

lemma T_zero (n : ℕ) : T n 0 = col n := by simp [T]

lemma T_succ (n k : ℕ) : T n (k + 1) = T n k + T (n - 1) k := by simp [T]

lemma T1 (n : ℕ) : T n 1 = col n + col (n - 1) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, T_succ, T_zero, T_zero]

lemma T2 (n : ℕ) : T n 2 = col n + 2 * col (n - 1) + col (n - 2) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, T_succ, T1, T1, show n - 1 - 1 = n - 2 by omega]
  ring

lemma fibs (x : ℕ) :
    Nat.fib (x + 2) = Nat.fib x + Nat.fib (x + 1) ∧
    Nat.fib (x + 3) = Nat.fib x + 2 * Nat.fib (x + 1) ∧
    Nat.fib (x + 4) = 2 * Nat.fib x + 3 * Nat.fib (x + 1) ∧
    Nat.fib (x + 5) = 3 * Nat.fib x + 5 * Nat.fib (x + 1) ∧
    Nat.fib (x + 6) = 5 * Nat.fib x + 8 * Nat.fib (x + 1) ∧
    Nat.fib (x + 7) = 8 * Nat.fib x + 13 * Nat.fib (x + 1) ∧
    Nat.fib (x + 8) = 13 * Nat.fib x + 21 * Nat.fib (x + 1) := by
  have h : ∀ y, Nat.fib (y + 2) = Nat.fib y + Nat.fib (y + 1) := fun y => Nat.fib_add_two
  have e2 := h x
  have e3 := h (x + 1)
  have e4 := h (x + 2)
  have e5 := h (x + 3)
  have e6 := h (x + 4)
  have e7 := h (x + 5)
  have e8 := h (x + 6)
  simp only [Nat.add_assoc] at e3 e4 e5 e6 e7 e8
  norm_num at e3 e4 e5 e6 e7 e8
  refine ⟨e2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma least_fib {t i : ℕ} (h1 : Nat.fib (i - 1) ≤ t) (h2 : t < Nat.fib i) :
    ∀ i' : ℕ, t < Nat.fib i' → Nat.fib i ≤ Nat.fib i' := by
  intro i' hi'
  by_contra hc
  push Not at hc
  have hlt : i' < i := by
    by_contra h
    push Not at h
    exact absurd (Nat.fib_mono h) (not_le.mpr hc)
  have : Nat.fib i' ≤ Nat.fib (i - 1) := Nat.fib_mono (by omega)
  omega

/-- Packaging: if `F(i-1) ≤ t < F(i)` and `t + F(j) = F(i)`, the goal of `main` holds. -/
lemma finish {t i j : ℕ} (h1 : Nat.fib (i - 1) ≤ t) (h2 : t < Nat.fib i)
    (h3 : t + Nat.fib j = Nat.fib i) :
    ∃ i j : ℕ, t < Nat.fib i ∧ (∀ i' : ℕ, t < Nat.fib i' → Nat.fib i ≤ Nat.fib i') ∧
      t + Nat.fib j = Nat.fib i :=
  ⟨i, j, h2, least_fib h1 h2, h3⟩

end A323013

open A323013 in
theorem OMA.solution : type_of% @OMA.S_oeis_a323013.main := by
  intro n k hk1 hk3 hkn
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · -- column 1
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (3 * m')
      have hb : 0 < Nat.fib (3 * m' + 1) := Nat.fib_pos.mpr (by omega)
      have hT : T (2 * (m' + 1)) (1 - 1) = Nat.fib (3 * m' + 3) := by
        rw [show 1 - 1 = 0 from rfl, T_zero, col_even, show 3 * (m' + 1) = 3 * m' + 3 by ring]
      rw [hT]
      refine finish (i := 3 * m' + 4) (j := 3 * m' + 2) ?_ ?_ ?_
      · rw [show 3 * m' + 4 - 1 = 3 * m' + 3 by omega]
      · omega
      · omega
    · obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (3 * m)
      have hb : 0 < Nat.fib (3 * m + 1) := Nat.fib_pos.mpr (by omega)
      have hT : T (2 * m + 1) (1 - 1) = Nat.fib (3 * m + 2) := by
        rw [show 1 - 1 = 0 from rfl, T_zero, col_odd]
      rw [hT]
      refine finish (i := 3 * m + 3) (j := 3 * m + 1) ?_ ?_ ?_
      · rw [show 3 * m + 3 - 1 = 3 * m + 2 by omega]
      · omega
      · omega
  · -- column 2
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (3 * m')
      have hb : 0 < Nat.fib (3 * m' + 1) := Nat.fib_pos.mpr (by omega)
      have hT : T (2 * (m' + 1)) (2 - 1) = Nat.fib (3 * m' + 3) + Nat.fib (3 * m' + 2) := by
        rw [show 2 - 1 = 0 + 1 from rfl, T_succ, T_zero, T_zero,
          show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, col_even, col_odd,
          show 3 * (m' + 1) = 3 * m' + 3 by ring]
      rw [hT]
      refine finish (i := 3 * m' + 5) (j := 3 * m' + 3) ?_ ?_ ?_
      · rw [show 3 * m' + 5 - 1 = 3 * m' + 4 by omega]; omega
      · omega
      · omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (3 * m')
      have hb : 0 < Nat.fib (3 * m' + 1) := Nat.fib_pos.mpr (by omega)
      have hT : T (2 * (m' + 1) + 1) (2 - 1) = Nat.fib (3 * m' + 5) + Nat.fib (3 * m' + 3) := by
        rw [show 2 - 1 = 0 + 1 from rfl, T_succ, T_zero, T_zero,
          show 2 * (m' + 1) + 1 - 1 = 2 * (m' + 1) by omega, col_even, col_odd,
          show 3 * (m' + 1) + 2 = 3 * m' + 5 by omega, show 3 * (m' + 1) = 3 * m' + 3 by omega]
      rw [hT]
      refine finish (i := 3 * m' + 6) (j := 3 * m' + 2) ?_ ?_ ?_
      · rw [show 3 * m' + 6 - 1 = 3 * m' + 5 by omega]; omega
      · omega
      · omega
  · -- column 3
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (3 * m')
      have hb : 0 < Nat.fib (3 * m' + 1) := Nat.fib_pos.mpr (by omega)
      have hc0 : col (2 * (m' + 2)) = Nat.fib (3 * m' + 6) := by
        rw [col_even, show 3 * (m' + 2) = 3 * m' + 6 by ring]
      have hc1 : col (2 * (m' + 2) - 1) = Nat.fib (3 * m' + 5) := by
        rw [show 2 * (m' + 2) - 1 = 2 * (m' + 1) + 1 by omega, col_odd, show 3 * (m' + 1) + 2 = 3 * m' + 5 by ring]
      have hc2 : col (2 * (m' + 2) - 2) = Nat.fib (3 * m' + 3) := by
        rw [show 2 * (m' + 2) - 2 = 2 * (m' + 1) by omega, col_even, show 3 * (m' + 1) = 3 * m' + 3 by ring]
      have hT : T (2 * (m' + 2)) (3 - 1) =
          Nat.fib (3 * m' + 6) + 2 * Nat.fib (3 * m' + 5) + Nat.fib (3 * m' + 3) := by
        rw [show 3 - 1 = 2 from rfl, T2, hc0, hc1, hc2]
      rw [hT]
      clear hT hc0 hc1 hc2
      refine finish (i := 3 * m' + 8) (j := 3 * m' + 2) ?_ ?_ ?_
      · rw [show 3 * m' + 8 - 1 = 3 * m' + 7 by omega]; simp only [f2, f3, f4, f5, f6, f7, f8]; clear f2 f3 f4 f5 f6 f7 f8; omega
      · simp only [f2, f3, f4, f5, f6, f7, f8]; clear f2 f3 f4 f5 f6 f7 f8; omega
      · simp only [f2, f3, f4, f5, f6, f7, f8]; clear f2 f3 f4 f5 f6 f7 f8; omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (3 * m')
      have hb : 0 < Nat.fib (3 * m' + 1) := Nat.fib_pos.mpr (by omega)
      have hc0 : col (2 * (m' + 1) + 1) = Nat.fib (3 * m' + 5) := by
        rw [col_odd, show 3 * (m' + 1) + 2 = 3 * m' + 5 by ring]
      have hc1 : col (2 * (m' + 1) + 1 - 1) = Nat.fib (3 * m' + 3) := by
        rw [show 2 * (m' + 1) + 1 - 1 = 2 * (m' + 1) by omega, col_even, show 3 * (m' + 1) = 3 * m' + 3 by ring]
      have hc2 : col (2 * (m' + 1) + 1 - 2) = Nat.fib (3 * m' + 2) := by
        rw [show 2 * (m' + 1) + 1 - 2 = 2 * m' + 1 by omega, col_odd]
      have hT : T (2 * (m' + 1) + 1) (3 - 1) =
          Nat.fib (3 * m' + 5) + 2 * Nat.fib (3 * m' + 3) + Nat.fib (3 * m' + 2) := by
        rw [show 3 - 1 = 2 from rfl, T2, hc0, hc1, hc2]
      rw [hT]
      clear hT hc0 hc1 hc2
      refine finish (i := 3 * m' + 7) (j := 3 * m' + 4) ?_ ?_ ?_
      · rw [show 3 * m' + 7 - 1 = 3 * m' + 6 by omega]; simp only [f2, f3, f4, f5, f6, f7, f8]; clear f2 f3 f4 f5 f6 f7 f8; omega
      · simp only [f2, f3, f4, f5, f6, f7, f8]; clear f2 f3 f4 f5 f6 f7 f8; omega
      · simp only [f2, f3, f4, f5, f6, f7, f8]; clear f2 f3 f4 f5 f6 f7 f8; omega
