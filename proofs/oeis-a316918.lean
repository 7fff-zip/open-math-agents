import OMAStatements.S_oeis_a316918
import Mathlib

-- Problem: A316918: no infinite decimal-prefix sequence can start below 61 (Angelini, Falcoz).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! DISPROOF. The sequence `60, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 25, ...` extends
forever: with partial sums `S 0 = 60`, `S (n+1) = S n + S n / 9`, take `f 0 = 60` and
`f (n+1) = S n / 9`. Writing `S n = 9 q + r` (`r < 9`), the next partial sum is `10 q + r`,
whose decimal digits are those of `q` followed by `r`, so `f (n+1) = q` is a prefix. The terms
`f (n+1)` are strictly increasing (6, 7, 8, 9, then `q ≥ 9`), jump from 58 to 64, and so never
repeat 60. (The entry's example from 60 follows the locally greedy choice `1` after `10`, which
gets stuck; choosing `11` instead never does.) -/

namespace A316918Aux

open OMA.S_oeis_a316918

/-- Partial sums of the counterexample. -/
def S : ℕ → ℕ
  | 0 => 60
  | n + 1 => S n + S n / 9

/-- The counterexample sequence. -/
def f : ℕ → ℕ
  | 0 => 60
  | n + 1 => S n / 9

theorem S_ge (n : ℕ) : 60 ≤ S n := by
  induction n with
  | zero => decide
  | succ n ih => show 60 ≤ S n + S n / 9; omega

theorem S_ge81 (n : ℕ) : 81 ≤ S (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih => show 81 ≤ S (n + 3) + S (n + 3) / 9; omega

theorem g_strict : StrictMono (fun n => S n / 9) := by
  apply strictMono_nat_of_lt_succ
  intro n
  show S n / 9 < (S n + S n / 9) / 9
  rcases n with _ | _ | _ | n
  · decide
  · decide
  · decide
  · show S (n + 3) / 9 < (S (n + 3) + S (n + 3) / 9) / 9
    have := S_ge81 n
    omega

theorem sum_eq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), f i = S n := by
  induction n with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

theorem g_ne (m : ℕ) : S m / 9 ≠ 60 := by
  rcases le_or_gt m 21 with h | h
  · have h1 : S m / 9 ≤ S 21 / 9 := g_strict.monotone (by omega : m ≤ 21)
    have h2 : S 21 / 9 = 58 := by decide
    omega
  · have h1 : S 22 / 9 ≤ S m / 9 := g_strict.monotone (by omega : 22 ≤ m)
    have h2 : S 22 / 9 = 64 := by decide
    omega

theorem adm : admissible f := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => decide
    | succ n =>
      show 0 < S n / 9
      have := S_ge n
      omega
  · intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => exact absurd (show S b / 9 = 60 from hab.symm) (g_ne b)
    | succ a =>
      cases b with
      | zero => exact absurd (show S a / 9 = 60 from hab) (g_ne a)
      | succ b =>
        have : a = b := g_strict.injective (show S a / 9 = S b / 9 from hab)
        rw [this]
  · intro n
    rw [sum_eq]
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      show dec (S n / 9) <+: dec (S n + S n / 9)
      have hq : S n / 9 ≠ 0 := by have := S_ge n; omega
      have e : S n + S n / 9 = S n % 9 + 10 * (S n / 9) := by omega
      unfold dec
      rw [e, Nat.digits_add 10 (by norm_num) (S n % 9) (S n / 9) (by omega) (Or.inr hq), List.reverse_cons]
      exact List.prefix_append _ _

end A316918Aux

open A316918Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316918.main) := by
  intro h
  have := h f adm
  have h0 : f 0 = 60 := rfl
  omega
