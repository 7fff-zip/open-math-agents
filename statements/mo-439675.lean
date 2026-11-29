import Mathlib

/-!
# Maximal coprime-free subsets of `[n]`

A set `S ⊆ [n]` is coprime-free if any two distinct elements of `S` have gcd different from 1.
It is maximal if no element of `[n] \ S` can be added while keeping it coprime-free.
The question reports that for `n = 15` the set `{6, 10, 12, 15}` is a maximal coprime-free
subset that is not of the form `p ℕ ∩ [15]` for any prime `p ≤ 15`.

This file formalizes that explicit example from the question (the case `n = 15`), not the
open-ended request for a general description of all maximal coprime-free subsets.

Source: https://mathoverflow.net/questions/439675
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_439675

/-- `S` is coprime-free: any two distinct elements have gcd different from `1`. -/
def CoprimeFree (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd i j ≠ 1

theorem main :
    let S : Finset ℕ := {6, 10, 12, 15}
    S ⊆ Finset.Icc 1 15 ∧ CoprimeFree S ∧
    (∀ x ∈ Finset.Icc 1 15, x ∉ S → ¬ CoprimeFree (insert x S)) ∧
    (∀ p : ℕ, p.Prime → p ≤ 15 → S ≠ (Finset.Icc 1 15).filter (fun m => p ∣ m)) := by
  sorry

end OMA.S_mo_439675
