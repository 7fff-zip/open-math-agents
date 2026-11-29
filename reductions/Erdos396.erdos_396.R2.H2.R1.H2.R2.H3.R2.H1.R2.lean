import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Budget-Decoupled Density Reduction for Simultaneous Square-Root Smoothness

This reduction separates the budget calibration for `B` and `D` from the
uniform positive lower density of simultaneous square-root smooth windows.

`H1` states the arithmetic calibration lemma: for any uniform reciprocal density
bound `K`, multiplying `X / B` by `L * (k + 1)` and adding `X` stays below `D * C`
once `B` exceeds `2 * K * L * (k + 1)` and `D` is chosen large enough relative to `K`.

`H2` isolates the pure smoothness density statement: for each `k`, there is a
constant `K > 0` depending only on `k` such that at arbitrarily large scales
`4^m`, at least a `1/K` fraction of shifts `t < 4^m` have all factors
`M * (t + 1) - 1 - i` (`i <= k`) free of primes `p > B` exceeding `sqrt(2 * (M * (t + 1) - 1))`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2

open Finset

/-- Arithmetic calibration turning any uniform positive density bound `X ≤ K * C`
into a strict surplus over the sieve budget `L * (k + 1) * (X / B)`. -/
def H1 : Prop :=
  ∀ K k L B₀ : ℕ, 0 < K → 0 < L →
    ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧ 0 < D ∧
      ∀ X C : ℕ, X ≤ K * C → X + D * (L * ((k + 1) * (X / B))) ≤ D * C

/-- Uniform positive lower density of simultaneous square-root smooth windows,
with density reciprocal `K` depending only on `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ B M H : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro h1 h2 k L B₀ hL
  obtain ⟨K, hK, hsmooth⟩ := h2 k
  obtain ⟨B, D, hB2, hkB, hB₀, hD, hcal⟩ := h1 K k L B₀ hK hL
  refine ⟨B, hB2, hkB, hB₀, fun M hM hM_smooth => ?_⟩
  refine ⟨D, hD, fun H => ?_⟩
  obtain ⟨m, hm, A, hA, hcard, hp⟩ := hsmooth B M H hM hM_smooth
  exact ⟨m, hm, A, hA, hcal (4 ^ m) A.card hcard, hp⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
