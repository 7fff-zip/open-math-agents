import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1
import Mathlib

/-!
# Large prime divisors of the block by residue (`R1.H2.R3.H2.R3.H3.R2.H1.R1.H1.R1`)

The step asks, on factorial progressions `n = y! ^ 2 (t + 1) - 1` with `y ≥ 2 k + 1`, for many
`t` such that every prime `p > y` dividing a block term `n - i` (`i ≤ k`) has `p ^ 2 ≤ 2 n`.

`H1` identifies such a divisor by its residue: if `i < p`, `i ≤ n` and `p ∣ n - i`, then
`n % p = i`.

`H2` is the step with the divisibility `p ∣ n - i` replaced by the residue condition
`n % p = i`. Since `i ≤ k < y < p` and `i ≤ n`, `H1` shows every `t` counted by `H2` is
counted by the step, so `H2` gives the step. (The two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1

open Finset
open scoped Classical

/-- A prime divisor `p` of `n - i` with `i < p` and `i ≤ n` leaves residue `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the large prime divisors of the block given by their residues. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ D Y : ℕ, ∃ y ≥ max (2 * k + 1) Y, ∀ B : ℕ, ∃ X ≥ B,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → n % p = i → p ^ 2 ≤ 2 * n
    D * X < y * smooth.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H1 := by
  intro h1 h2 k hk D Y
  obtain ⟨y, hy, h⟩ := h2 k hk D Y
  have h2k : 2 * k + 1 ≤ y := le_trans (le_max_left _ _) hy
  refine ⟨y, hy, fun B => ?_⟩
  obtain ⟨X, hX, hlt⟩ := h B
  refine ⟨X, hX, lt_of_lt_of_le hlt (Nat.mul_le_mul_left y (card_le_card ?_))⟩
  intro t ht
  rw [mem_filter] at ht ⊢
  refine ⟨ht.1, ?_⟩
  intro n i hi p hp hyp hdvd
  have hf : y ≤ y.factorial := Nat.self_le_factorial y
  have hfp : 0 < y.factorial := Nat.factorial_pos y
  have hbig : y.factorial ≤ y.factorial ^ 2 * (t + 1) := by nlinarith
  have hin : i ≤ n := by
    show i ≤ y.factorial ^ 2 * (t + 1) - 1
    omega
  exact ht.2 i hi p hp hyp (h1 n p i (by omega) hin hdvd)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1
