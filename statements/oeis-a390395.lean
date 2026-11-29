import Mathlib

/-!
# Reciprocal-free subsets of an initial interval

Source: https://oeis.org/A390395
Credit: @stoyanov-x

OEIS A390395 gives the maximum size of a subset of `{1, ..., n}` containing
no distinct `a, b, c` with `1/a = 1/b + 1/c`. Erdos conjectured that this
maximum is `(1/2 + o(1)) * n`.
-/

open Filter
open scoped Topology

namespace OMA.S_oeis_a390395

/-- `S` has no relation `1/a = 1/b + 1/c` among three distinct members. -/
def IsReciprocalFree (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    a ≠ b → a ≠ c → b ≠ c →
      (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-- The maximum size of a reciprocal-free subset of `{1, ..., n}`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset ℕ,
    S ⊆ Finset.Icc 1 n ∧ IsReciprocalFree S ∧ S.card = m}

/-- **Erdos's conjecture for OEIS A390395.** The maximum has asymptotic
density one half. -/
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a390395
