import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Upper-half cofactor digits by position (`R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1`)

The step asks that, on scales with many survivors of the single-digit test, a fixed fraction
of them also have, at every remaining prime `p > 34` dividing a shifted term `m = n - i` with
`p ^ 3 ≤ 2 m`, an upper-half digit `v ∈ p.digits (m / p)`, `p ≤ 2 v`.

`H1` locates digits by position: if the base-`p` digit of `x` in position `r`, namely
`x / p ^ r % p`, satisfies `p ≤ 2 (x / p ^ r % p)`, then it is a member `v` of `p.digits x`
with `p ≤ 2 v` (a position beyond the digit list would give the digit `0`).

`H2` is the step with the digit condition written by position: some `r` with
`p ≤ 2 ((n - i) / p / p ^ r % p)`. By `H1` every survivor counted by `H2` is counted by the
step, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- An upper-half base-`p` digit at position `r` is an upper-half member of `p.digits x`. -/
def H1 : Prop :=
  ∀ p x r : ℕ, 2 ≤ p → p ≤ 2 * (x / p ^ r % p) → ∃ v ∈ p.digits x, p ≤ 2 * v

/-- The step with the upper-half cofactor digit given by its position. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ D B : ℕ, ∀ N ≥ B,
    let top := (range N).filter fun n => 18 ≤ n ∧ ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → 2 * (n - i) < p ^ 3 →
        p ≤ 2 * (((n - i) / p) % p)
    N < C * top.card → top.card ≤ D * (top.filter fun n => ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → p ^ 3 ≤ 2 * (n - i) →
        ∃ r : ℕ, p ≤ 2 * ((n - i) / p / p ^ r % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 C
  obtain ⟨D, B, h⟩ := h2 C
  refine ⟨D, B, fun N hN => ?_⟩
  intro top hlt
  refine (h N hN hlt).trans (Nat.mul_le_mul_left D (card_le_card ?_))
  intro n hn
  rw [mem_filter] at hn ⊢
  refine ⟨hn.1, fun i hi p hp h34 hcut => ?_⟩
  obtain ⟨r, hr⟩ := hn.2 i hi p hp h34 hcut
  exact h1 p ((n - i) / p) r (Nat.prime_of_mem_primeFactors hp).two_le hr

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
