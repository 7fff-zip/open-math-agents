import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# The cofactor of `n - i` is `n / p` in the failure count (`Erdos396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1`)

The step bounds, inside the set `S` of smooth parameters `t`, the number of `t` for which some
prime `p > B` with `n % p = i ≤ k` (`n = M (t + 1) - 1`) has no carry of the cofactor
`(n - i) / p`.

When `n % p = i`, removing the last base-`p` digit gives the same quotient: `(n - i) / p = n / p`.
This is `H1`.

`H2` is the step with the cofactor `(n - i) / p` replaced by `n / p`. Given `H1` the two
failure sets are equal, so `H2` is equivalent to the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- If the last base-`p` digit of `n` is `i`, then `(n - i) / p = n / p`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

/-- The failure count stated with the carry condition on `n / p`. -/
def H2 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T : ℕ,
      let S := (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card →
      (S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j))).card ≤ S.card / 2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k B hB2 hkB M hM hs T S hS
  have h := h2 k B hB2 hkB M hM hs T hS
  have key : ∀ t : ℕ,
      (∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j)) ↔
      (∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)) := by
    intro t
    constructor
    · intro hh p hp hBp i hi hmod
      rw [h1 _ p i hmod]
      exact hh p hp hBp i hi hmod
    · intro hh p hp hBp i hi hmod
      rw [← h1 _ p i hmod]
      exact hh p hp hBp i hi hmod
  convert h using 3 with t
  exact not_congr (key t).symm

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1
