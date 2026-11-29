import OMAStatements.S_oeis_a003108
import Mathlib

/-!
Credit: @ivillar
Disproof: the conjectured g.f. 1/((1 - z)(1 - z^8)) only counts partitions into the parts 1
and 8, so it fails first at n = 27, where the cube 27 itself becomes available. If
(1 - z - z^8 + z^9) A = 1, comparing coefficients forces a(n) = floor(n/8) + 1,
so a(27) = 4. But 27 has at least five partitions
into cubes: 27, 8+8+8+1+1+1, 8+8+1*11, 8+1*19 and 1*27.
-/

namespace OMAA003108Helpers
open OMA.S_oeis_a003108 PowerSeries

theorem key (n : ℕ) :
    coeff n (((1 : PowerSeries ℤ) - X - X ^ 8 + X ^ 9) * mk (fun n => (a003108 n : ℤ))) =
      (a003108 n : ℤ) - (if 1 ≤ n then (a003108 (n - 1) : ℤ) else 0)
        - (if 8 ≤ n then (a003108 (n - 8) : ℤ) else 0)
        + (if 9 ≤ n then (a003108 (n - 9) : ℤ) else 0) := by
  rw [show ((1 : PowerSeries ℤ) - X - X ^ 8 + X ^ 9) * mk (fun n => (a003108 n : ℤ)) =
      mk (fun n => (a003108 n : ℤ)) - X ^ 1 * mk (fun n => (a003108 n : ℤ))
        - X ^ 8 * mk (fun n => (a003108 n : ℤ)) + X ^ 9 * mk (fun n => (a003108 n : ℤ)) by ring]
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_mk]

def q1 : Nat.Partition 27 := ⟨{27}, by decide, by decide⟩
def q2 : Nat.Partition 27 := ⟨Multiset.replicate 27 1, by decide, by decide⟩
def q3 : Nat.Partition 27 := ⟨Multiset.replicate 19 1 + {8}, by decide, by decide⟩
def q4 : Nat.Partition 27 :=
  ⟨Multiset.replicate 11 1 + Multiset.replicate 2 8, by decide, by decide⟩
def q5 : Nat.Partition 27 :=
  ⟨Multiset.replicate 3 1 + Multiset.replicate 3 8, by decide, by decide⟩

theorem hcube (x : ℕ) (hx : x = 1 ∨ x = 8 ∨ x = 27) : ∃ k : ℕ, 1 ≤ k ∧ x = k ^ 3 := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, le_rfl, rfl⟩
  · exact ⟨2, by norm_num, rfl⟩
  · exact ⟨3, by norm_num, rfl⟩

theorem lower : 5 ≤ a003108 27 := by
  classical
  have hS : ({q1, q2, q3, q4, q5} : Finset (Nat.Partition 27)).card = 5 := by decide
  rw [← hS]
  unfold a003108
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  intro x hx
  apply hcube
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [q1, q2, q3, q4, q5] at hx <;> omega

end OMAA003108Helpers

open OMAA003108Helpers OMA.S_oeis_a003108 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003108.main) := by
  intro h
  have E : ∀ n : ℕ, (a003108 n : ℤ)
      - (if 1 ≤ n then (a003108 (n - 1) : ℤ) else 0)
      - (if 8 ≤ n then (a003108 (n - 8) : ℤ) else 0)
      + (if 9 ≤ n then (a003108 (n - 9) : ℤ) else 0)
      = if n = 0 then 1 else 0 := by
    intro n
    rw [← key, h, coeff_one]
  -- The proposed generating function would count partitions using only 1 and 8.
  have forced (n : ℕ) : (a003108 n : ℤ) = ((n / 8 : ℕ) : ℤ) + 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eqn := E n
      rcases (by omega : n = 0 ∨ (1 ≤ n ∧ n < 8) ∨ n = 8 ∨ 9 ≤ n) with
        rfl | hsmall | rfl | hlarge
      all_goals simp (disch := omega) only [if_pos, if_neg, Nat.reduceSub] at eqn
      · simpa using eqn
      · rw [ih (n - 1) (by omega)] at eqn
        omega
      · rw [ih 7 (by decide), ih 0 (by decide)] at eqn
        omega
      · rw [ih (n - 1) (by omega), ih (n - 8) (by omega), ih (n - 9) (by omega)] at eqn
        omega
  have hf := forced 27
  have hl := lower
  omega
