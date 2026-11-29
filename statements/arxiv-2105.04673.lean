import Mathlib

/-!
# Square-free doubled patterns are 2-avoidable

Source: https://arxiv.org/abs/2105.04673
Credit: Sudharsan Rajendiran

A pattern is a nonempty word `p` over an alphabet of variables. An infinite word `w` avoids `p` if
no factor (contiguous block) of `w` equals `h(p)` for a non-erasing morphism `h` (each variable is
sent to a nonempty word, and `h` is extended to words by concatenation). The pattern `p` is
`k`-avoidable if some infinite word over a `k`-letter alphabet avoids it. A pattern is doubled if
every variable occurring in it occurs at least twice. Conjecture 3 of the paper (on doubled
patterns with reversal and square-free doubled patterns, 2021): every square-free doubled pattern
is 2-avoidable; the paper confirms it for patterns with at most 4 variables.

Conventions: variables are natural numbers, a pattern is a nonempty `List ℕ`; square-free means
that no factor of `p` has the form `u u` with `u` nonempty; an infinite binary word is
`w : ℕ → Fin 2`, and `h` only matters on the variables of `p`.
-/

namespace OMA.S_arxiv_2105_04673

/-- Every variable occurring in `p` occurs at least twice. -/
def IsDoubled (p : List ℕ) : Prop :=
  ∀ x ∈ p, 2 ≤ p.count x

/-- `p` contains no square factor `u u` with `u` nonempty. -/
def SquareFree (p : List ℕ) : Prop :=
  ¬ ∃ u v w : List ℕ, u ≠ [] ∧ p = v ++ u ++ u ++ w

/-- The infinite binary word `w` avoids the pattern `p`: for every non-erasing morphism `h`, the
word `h(p)` does not occur as a factor of `w` starting at any position `i`. -/
def Avoids (w : ℕ → Fin 2) (p : List ℕ) : Prop :=
  ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) → ∀ i : ℕ,
    (List.range (p.flatMap h).length).map (fun j => w (i + j)) ≠ p.flatMap h

theorem main :
    ∀ p : List ℕ, p ≠ [] → IsDoubled p → SquareFree p → ∃ w : ℕ → Fin 2, Avoids w p := by
  sorry

end OMA.S_arxiv_2105_04673
