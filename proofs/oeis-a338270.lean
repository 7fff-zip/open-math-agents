import OMAStatements.S_oeis_a338270
import Mathlib

open OMA.S_oeis_a338270

theorem natAbs_lin (c b n : ℕ) : ((c : ℤ) * (n : ℤ) + (b : ℤ)).natAbs = c * n + b := by
  have : ((c : ℤ) * (n : ℤ) + (b : ℤ)) = ((c * n + b : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.natAbs_natCast]

theorem special_of (n : ℕ) (h1 : (30 * n + 19).Prime) (h2 : (30 * n + 23).Prime)
    (h3 : (30 * n + 29).Prime) (h4 : (60 * n + 47).Prime) : Special (30 * n + 23) := by
  refine ⟨h2, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [show 30 * n + 23 - 4 = 30 * n + 19 by omega]
  · rwa [show 30 * n + 23 + 6 = 30 * n + 29 by omega]
  · intro m hm1 hm2 hm
    obtain h | h | h : m = 30 * n + 20 ∨ m = 30 * n + 21 ∨ m = 30 * n + 22 := by omega
    · rcases hm.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
    · rcases hm.eq_one_or_self_of_dvd 3 (by omega) with h' | h' <;> omega
    · rcases hm.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  · intro m hm1 hm2 hm
    obtain h | h | h | h | h : m = 30 * n + 24 ∨ m = 30 * n + 25 ∨ m = 30 * n + 26 ∨
        m = 30 * n + 27 ∨ m = 30 * n + 28 := by omega
    · rcases hm.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
    · rcases hm.eq_one_or_self_of_dvd 5 (by omega) with h' | h' <;> omega
    · rcases hm.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
    · rcases hm.eq_one_or_self_of_dvd 3 (by omega) with h' | h' <;> omega
    · rcases hm.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  · rwa [show 2 * (30 * n + 23) + 1 = 60 * n + 47 by omega]

theorem adm : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
    ¬ (p : ℤ) ∣ ∏ i, ((![30, 30, 30, 60] : Fin 4 → ℤ) i * n + (![19, 23, 29, 47] : Fin 4 → ℤ) i) := by
  intro p hp
  simp only [Fin.prod_univ_four]
  simp
  by_cases h : (p : ℤ) ∣ 19 * 23 * 29 * 47
  · refine ⟨1, ?_⟩
    have h' : p ∣ 19 * 23 * 29 * 47 := by exact_mod_cast h
    have e : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hd => (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
    rcases hp.dvd_mul.1 h' with h' | h47
    · rcases hp.dvd_mul.1 h' with h' | h29
      · rcases hp.dvd_mul.1 h' with h19 | h23
        · rw [e 19 (by norm_num) h19]; norm_num
        · rw [e 23 (by norm_num) h23]; norm_num
      · rw [e 29 (by norm_num) h29]; norm_num
    · rw [e 47 (by norm_num) h47]; norm_num
  · exact ⟨0, by simpa using h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a338270.main := by
  intro hD
  refine ⟨?_, ?_⟩
  · have hS := hD 4 ![30, 30, 30, 60] ![19, 23, 29, 47] (by decide) adm
    refine Set.Infinite.mono ?_ (hS.image (f := fun n => 30 * n + 23) (by intro a _ b _ h; simp at h; omega))
    rintro _ ⟨n, hn, rfl⟩
    have h0 := (hn 0).2
    have h1 := (hn 1).2
    have h2 := (hn 2).2
    have h3 := (hn 3).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    rw [show (30 : ℤ) = ((30 : ℕ) : ℤ) by rfl, show (19 : ℤ) = ((19 : ℕ) : ℤ) by rfl, natAbs_lin] at h0
    rw [show (30 : ℤ) = ((30 : ℕ) : ℤ) by rfl, show (23 : ℤ) = ((23 : ℕ) : ℤ) by rfl, natAbs_lin] at h1
    rw [show (30 : ℤ) = ((30 : ℕ) : ℤ) by rfl, show (29 : ℤ) = ((29 : ℕ) : ℤ) by rfl, natAbs_lin] at h2
    rw [show (60 : ℤ) = ((60 : ℕ) : ℤ) by rfl, show (47 : ℤ) = ((47 : ℕ) : ℤ) by rfl, natAbs_lin] at h3
    exact special_of n h0 h1 h2 h3
  · rintro p ⟨hp, h4, hq, hr, hb1, hb2, h2p⟩
    refine ⟨hp, p - 4, p + 6, hq, hr, by omega, by omega, hb1, hb2, by omega, ?_⟩
    rwa [show p + (p - 4 + (p + 6)) / 2 = 2 * p + 1 by omega]
