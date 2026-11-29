import Mathlib

/-!
# The number of zeros mod 3 is invariant under 3-bit flips on a circle

A configuration of an n-bit circle (n >= 3) is a function from the cyclic
index set `ZMod n` to `Bool`. A 3-bit flip replaces three cyclically
consecutive equal bits (111 or 000) by their complements (000 or 111);
no other operation (in particular no rotation) is allowed. Two configurations
are equivalent when related by a sequence of flips (the reflexive transitive
closure of the flip relation).
The question mentions the number of zeros modulo 3 as an invariant it can
construct. This file formalizes exactly that: equivalent configurations have
numbers of zeros that are congruent modulo 3. It does not characterize the
equivalence classes.

Source: https://mathoverflow.net/questions/357250
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_357250

/-- One 3-bit flip at position `i`: bits `i, i+1, i+2` are equal and all complemented. -/
def Flip {n : ℕ} (A B : ZMod n → Bool) : Prop :=
  ∃ i : ZMod n, A i = A (i + 1) ∧ A (i + 1) = A (i + 2) ∧
    ∀ j : ZMod n, B j = if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j

theorem main : ∀ n : ℕ, [NeZero n] → 3 ≤ n → ∀ A B : ZMod n → Bool,
    Relation.ReflTransGen Flip A B →
    (Finset.univ.filter (fun j => A j = false)).card ≡
      (Finset.univ.filter (fun j => B j = false)).card [MOD 3] := by sorry

end OMA.S_mo_357250
