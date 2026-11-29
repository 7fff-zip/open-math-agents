import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Interior windows in cofactor form (`R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1`)

The step is a relative inclusion-exclusion bound over the set `U` of centres `m` whose window
`[m - 8, m + 9]` has every prime factor `p > 17` of every term `x` with `p ^ 2 ≤ 2 x`.

`H1` is the cofactor form of that bound: for a prime divisor `p` of `x`,
`p ≤ 2 (x / p)` holds exactly when `p ^ 2 ≤ 2 x`, because `x = p * (x / p)`.

`H2` is the step with `U` defined through the cofactor form `p ≤ 2 (x / p)`. By `H1` the two
definitions of `U` give the same set, so `H2` is the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A positive divisor `p` of `x` is at most twice its cofactor iff `p ^ 2 ≤ 2 x`. -/
def H1 : Prop :=
  ∀ x p : ℕ, 0 < p → p ∣ x → (p ≤ 2 * (x / p) ↔ p ^ 2 ≤ 2 * x)

/-- The step with the window condition written in cofactor form. -/
def H2 : Prop :=
  ∃ D L : ℕ, ∀ N ≥ L,
    let U := (range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p ≤ 2 * (x / p))
    let P := fun x : ℕ => x.primeFactors.filter (fun p =>
      17 < p ∧ 0 < x / p / p ∧ 2*(x / p / p) < p ∧ 2*((x / p)%p) < p)
    let w := fun m : ℕ =>
      ∑ x ∈ Icc (m-8) (m+9), ((P x).card - (P x).card.choose 2)
    (U.card:ℤ) ≤ (D:ℤ) * (∑ j ∈ range 19, (-1:ℤ)^j * ∑ m ∈ U, ((w m).choose j : ℤ))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨D, L, h⟩ := h2
  refine ⟨D, L, fun N hN => ?_⟩
  have key : ∀ x : ℕ, ∀ p ∈ x.primeFactors, (p ≤ 2 * (x / p) ↔ p ^ 2 ≤ 2 * x) :=
    fun x p hp => h1 x p (Nat.prime_of_mem_primeFactors hp).pos (Nat.dvd_of_mem_primeFactors hp)
  have hU : (range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p ≤ 2 * (x / p)) =
      (range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p^2 ≤ 2*x) := by
    apply Finset.filter_congr
    intro m _
    constructor
    · rintro ⟨h9, hx⟩
      exact ⟨h9, fun x hx' p hp h17 => (key x p hp).mp (hx x hx' p hp h17)⟩
    · rintro ⟨h9, hx⟩
      exact ⟨h9, fun x hx' p hp h17 => (key x p hp).mpr (hx x hx' p hp h17)⟩
  have h' := h N hN
  rw [hU] at h'
  exact h'

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
