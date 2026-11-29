import Mathlib

/-!
# First thirty stopping times for 2^n + 1

Source: https://mathoverflow.net/questions/348733
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question lists stopping times for 2^n + 1 and observes arithmetic
progressions in them. We verify its first thirty entries, beginning at n = 1.
A stopping time here counts individual Collatz updates until the first visit to 1.
-/

namespace OMA.S_mo_348733

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n + 1

def listed : Fin 30 → ℕ :=
  ![7, 5, 19, 12, 26, 27, 121, 122, 35, 36, 156, 113, 52, 53, 98,
    99, 100, 101, 102, 72, 166, 167, 168, 169, 170, 171, 247, 173, 187, 188]

theorem main : ∀ i : Fin 30,
    let n := 2^(i.val + 1) + 1
    let s := listed i
    (step^[s]) n = 1 ∧ ∀ j : Fin s, (step^[j.val]) n ≠ 1 := by
  sorry

end OMA.S_mo_348733