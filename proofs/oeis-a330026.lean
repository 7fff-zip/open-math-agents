import OMAStatements.S_oeis_a330026
import Mathlib

open OMA.S_oeis_a330026

open OMA.S_oeis_a330026 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330026.main) := by
  intro h
  have h1 := (h 1 le_rfl).1
  simp only [pr, Nat.sub_self, Nat.add_sub_cancel, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three] at h1
  omega
