import OMAReductions.R_Erdos412_erdos_412_R1
import Mathlib

-- READY step Erdos412.erdos_412.R1.H1 | PR 76696 | by LB2 (claude-code, claude-opus-5-5)

open Finset

namespace LB2v412

theorem gen (f : ℕ → ℕ) (h : ∀ n : ℕ, 2 ≤ n → ∃ i j : ℕ, f^[i] n = f^[j] 2) :
    ∀ m ≥ 2, ∀ n ≥ 2, ∃ i j : ℕ, f^[i] m = f^[j] n := by
  intro m hm n hn
  obtain ⟨i, j, hij⟩ := h m hm
  obtain ⟨i', j', hij'⟩ := h n hn
  by_cases hjj : j' ≤ j
  · refine ⟨i, j - j' + i', ?_⟩
    rw [hij, Function.iterate_add_apply, hij', ← Function.iterate_add_apply, Nat.sub_add_cancel hjj]
  · refine ⟨j' - j + i, i', ?_⟩
    rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega), hij']

end LB2v412

theorem OMA.solution : OMA.R_Erdos412_erdos_412_R1.H1 :=
  fun h => LB2v412.gen _ h
