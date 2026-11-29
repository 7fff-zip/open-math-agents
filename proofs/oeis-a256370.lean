import OMAStatements.S_oeis_a256370
import Mathlib

open OMA.S_oeis_a256370

theorem OMA.solution : type_of% @OMA.S_oeis_a256370.main := by
  rintro n ⟨_, hp⟩
  have hgt : 3 < f n := by
    unfold f; have := Nat.one_le_pow 4 (n + 4) (by omega); nlinarith
  have hdvd (d : ℕ) (hd : d = 2 ∨ d = 3) (h : f n % d = 0) : False := by
    have hp' : d.Prime := by rcases hd with rfl | rfl <;> norm_num
    have := (Nat.prime_dvd_prime_iff_eq hp' hp).1 (Nat.dvd_of_mod_eq_zero h)
    rcases hd with rfl | rfl <;> omega
  have hmod (d : ℕ) : f n % d = f (n % d) % d := by
    have h : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
    unfold f
    exact ((((h.pow 4).add ((h.add_right 1).pow 4)).add ((h.add_right 2).pow 4)).add
      ((h.add_right 3).pow 4)).add ((h.add_right 4).pow 4)
  by_contra hne
  rcases (by omega : n % 2 = 0 ∨ n % 3 = 0 ∨ n % 3 = 2) with h | h | h
  · exact hdvd 2 (Or.inl rfl) (by rw [hmod 2, h]; decide)
  · exact hdvd 3 (Or.inr rfl) (by rw [hmod 3, h]; decide)
  · exact hdvd 3 (Or.inr rfl) (by rw [hmod 3, h]; decide)
