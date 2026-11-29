import Mathlib

open scoped Topology

/-!
# Finite-precision ambiguity in an infinite holomorphic linear system

Source: https://mathoverflow.net/questions/417847
Credit: @marcusbuffett

The question asks how to determine the nullity of an infinite linear system
from numerical evaluations of its uniformly exponentially decaying holomorphic
coefficient functions. On an open union of disjoint strips, one family has
nullity one. For every positive error tolerance, a rational perturbation gives
a family with nullity zero whose evaluations lie within that tolerance
everywhere. Both series are summable for every candidate coefficient sequence
at each point of the domain.

Thus no uniform finite-precision separation of the two nullities follows
from the stated assumptions. The index zero here denotes the first function.
-/

namespace OMA.S_mo_417847

def strip (n : ℕ) : Set ℂ :=
  Complex.re ⁻¹' Set.Ioo ((n : ℝ) - 1 / 3) ((n : ℝ) + 1 / 3)

def domain : Set ℂ := ⋃ n, strip n

noncomputable def amplitude (t : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then t else (1 / 2 : ℂ) ^ n

noncomputable def system (t : ℂ) (n : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ strip n then amplitude t n else 0

def solves (t : ℂ) (d : ℕ → ℂ) : Prop :=
  ∀ z ∈ domain, (∑' n, d n * system t n z) = 0

theorem main : IsOpen domain ∧
  (∀ t : ℂ, ‖t‖ ≤ 1 →
    (∀ n, DifferentiableOn ℂ (system t n) domain) ∧
    (∀ n z, ‖system t n z‖ ≤ (1 / 2 : ℝ) ^ n)) ∧
  (∀ (t : ℂ) (d : ℕ → ℂ) (z : ℂ), z ∈ domain →
    Summable (fun n => d n * system t n z)) ∧
  (∀ d : ℕ → ℂ, solves 0 d ↔ ∀ n : ℕ, n ≠ 0 → d n = 0) ∧
  (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
    let t : ℂ := 1 / (m : ℂ)
    ‖t‖ ≤ 1 ∧
    (∀ n z, ‖system t n z - system 0 n z‖ < ε) ∧
    (∀ d : ℕ → ℂ, solves t d ↔ d = 0)) := by
  sorry

end OMA.S_mo_417847
