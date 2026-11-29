import OMAStatements.S_oeis_a072893
import Mathlib

/-!
# OEIS A072893: a(5) - a(4) = 1

Original disproof (Lane B, koolkao). With the recurrence of the entry's name, x = 1, 2, 6, 8, 9 reach the fixed
pair (1, 1) (so c(k) = 1 from then on), while x = 3, 4, 5, 7 reach a cycle of pairs containing a value other
than 1 (so c(k) ≠ 1 infinitely often). Hence the terms start 1, 2, 6, 8, 9, and a(5) - a(4) = 1 with 4 > 2,
contradicting conjecture (2).
-/

namespace OMA.P_oeis_a072893

open OMA.S_oeis_a072893 Filter

theorem step_one : step (1, 1) = (1, 1) := by decide

theorem c_eq (x : ℤ) (T m : ℕ) : c x (T + m + 1) = (step^[m] (step^[T] (1, x))).1 := by
  unfold c
  rw [show T + m + 1 - 1 = m + T by omega, Function.iterate_add_apply]

theorem mem_of (x : ℤ) (hx : 1 ≤ x) (T : ℕ) (h : step^[T] (1, x) = (1, 1)) : InSeq x := by
  refine ⟨hx, eventually_atTop.2 ⟨T + 1, fun k hk => ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = T + m + 1 := ⟨k - T - 1, by omega⟩
  rw [c_eq, h, Function.iterate_fixed step_one]

theorem not_mem_of (x : ℤ) (T p j : ℕ) (hp : 0 < p) (h : step^[p] (step^[T] (1, x)) = step^[T] (1, x))
    (hj : (step^[j] (step^[T] (1, x))).1 ≠ 1) : ¬ InSeq x := by
  rintro ⟨-, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hper : ∀ r : ℕ, step^[p * r] (step^[T] (1, x)) = step^[T] (1, x) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have := hK (T + (j + p * K) + 1) (by nlinarith)
  rw [c_eq, Function.iterate_add_apply, hper] at this
  exact hj this

theorem in1 : InSeq 1 := mem_of 1 le_rfl 0 rfl
theorem in2 : InSeq 2 := mem_of 2 (by norm_num) 5 (by decide +kernel)
theorem in6 : InSeq 6 := mem_of 6 (by norm_num) 11 (by decide +kernel)
theorem in8 : InSeq 8 := mem_of 8 (by norm_num) 10 (by decide +kernel)
theorem in9 : InSeq 9 := mem_of 9 (by norm_num) 29 (by decide +kernel)
theorem out0 : ¬ InSeq 0 := fun h => absurd h.1 (by norm_num)
theorem out3 : ¬ InSeq 3 := not_mem_of 3 0 6 1 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem out4 : ¬ InSeq 4 := not_mem_of 4 6 1 0 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem out5 : ¬ InSeq 5 := not_mem_of 5 11 1 0 (by norm_num) (by decide +kernel) (by decide +kernel)
theorem out7 : ¬ InSeq 7 := not_mem_of 7 24 1 0 (by norm_num) (by decide +kernel) (by decide +kernel)

open Classical in
theorem count8 : Nat.count (fun m : ℕ => InSeq (m : ℤ)) 8 = 3 := by
  simp only [Nat.count_succ, Nat.count_zero, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    out0, in1, in2, out3, out4, out5, in6, out7, if_true, if_false]

theorem a4 : a 4 = 8 := by
  classical
  have h8 : InSeq ((8 : ℕ) : ℤ) := by exact_mod_cast in8
  unfold a
  rw [show (4 - 1 : ℕ) = 3 from rfl, ← count8, Nat.nth_count h8]

theorem a5 : a 5 = 9 := by
  classical
  have h9 : InSeq ((9 : ℕ) : ℤ) := by exact_mod_cast in9
  have hc : Nat.count (fun m : ℕ => InSeq (m : ℤ)) 9 = 4 := by
    rw [Nat.count_succ, count8]
    simp [in8]
  unfold a
  rw [show (5 - 1 : ℕ) = 4 from rfl, ← hc, Nat.nth_count h9]

end OMA.P_oeis_a072893

open OMA.S_oeis_a072893 OMA.P_oeis_a072893 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072893.main) := by
  rintro ⟨-, h, -⟩
  have := h 4 (by norm_num)
  rw [a5, a4] at this
  revert this
  decide
