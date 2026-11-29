import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# A carry gives divisibility of the central binomial coefficient (`R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R1.H2.R1`)

The step asks for a positive proportion of windows `[m - 8, m + 9]` all of whose entries `t` are
divisible by `p` only if `C(2t, t)` is, for the large primes `p` in a range.

`H1` is the Kummer consequence: a carry at some position `j ≥ 1` (`p ^ j ≤ 2 (m % p ^ j)`) makes
`v_p(C(2m, m))` positive, so `p ∣ C(2m, m)`.

`H2` is the step with `p ∣ C(2m, m)` replaced by the existence of such a carry.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A carry of `m + m` in base `p` makes `p` divide `C(2m, m)`. -/
def H1 : Prop :=
  ∀ m p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (m % p ^ j) → p ∣ m.centralBinom

/-- The step with the divisibility asked as a carry condition. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 4 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
        N < p ^ k → p ∣ t → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (t % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC, h⟩ := h2
  refine ⟨C, hC, fun k hk L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h k hk L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (Finset.card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, hm.2.2.1, fun t ht p hp hpC hN' hd => ?_⟩
  obtain ⟨j, hj, hc⟩ := hm.2.2.2 t ht p hp hpC hN' hd
  exact h1 t p j hp hj hc

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1
