import Mathlib

namespace OMA.S_oeis_a059987

/-- After deleting positions s, 2s, ... in one-based numbering, this
is the previous zero-based index of new entry j (the sieve uses s ≥ 2). -/
def retainedIndex (s j : ℕ) : ℕ := j + j / (s - 1)

/-- Original zero-based prime indices after t positional deletions.
Hasler starts with position 0 and Spivack's code starts with position 1. -/
noncomputable def stream (first : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | t+1 => fun j =>
      let prev := stream first t
      let step := Nat.nth Nat.Prime (prev (t+first))
      prev (retainedIndex step j)

/-- Survival through every deletion. -/
def kept (first k : ℕ) : Prop := ∀ t, ∃ j, stream first t j = k

/-- Number of permanently retained members of the first x primes. -/
noncomputable def survivors (first x : ℕ) : ℕ := by
  classical
  exact ((Finset.range x).filter (kept first)).card

/-- Value at position j after j stages, when that position has stabilized. -/
noncomputable def term (first j : ℕ) : ℕ := Nat.nth Nat.Prime (stream first j j)

open Filter Topology

theorem main :
    (∀ first : ℕ, Tendsto (fun N : ℕ =>
      (survivors first (Nat.primeCounting N) : ℝ) / Nat.primeCounting N) atTop (𝓝 0)) ∧
    (∀ first, StrictMono (term first)) ∧
    (∀ first k, kept first k ↔ ∃ j, stream first j j = k) ∧
    [term 0 0, term 0 1, term 0 2] = [2,5,11] ∧
    [term 1 0, term 1 1, term 1 2] = [2,3,7] := by
  sorry

end OMA.S_oeis_a059987

