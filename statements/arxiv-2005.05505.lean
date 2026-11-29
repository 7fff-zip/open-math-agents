import Mathlib

/-!
# Every avoidable palindrome pattern is 4-avoidable

Source: https://arxiv.org/abs/2005.05505 (P. Ochem and M. Rosenfeld, Nice formulas,
xyx-formulas, and palindrome patterns, 2020)
Credit: Sudharsan Rajendiran

The paper recalls that the largest avoidability index of an avoidable palindrome pattern is known
to be at least 4 and at most 16 (Mikhailova), and makes progress toward the conjecture that every
avoidable palindrome pattern is 4-avoidable. We state that conjecture.

Conventions:
- A pattern is a finite word `p : List ℕ` over an alphabet of variables; it is a palindrome iff
  `p.reverse = p`.
- An infinite word over the `k`-letter alphabet is `w : ℕ → Fin k`. An occurrence of `p` in `w`
  is a non-erasing morphism `h` (each variable of `p` is sent to a nonempty word) such that the
  image `p.flatMap h` is a factor of `w`, i.e. equals `w i, w (i+1), ..., w (i+L-1)` for some
  position `i`, where `L` is the length of the image. `w` avoids `p` iff `p` has no occurrence.
- `p` is `k`-avoidable iff some infinite word over `k` letters avoids it, and avoidable iff it is
  `k`-avoidable for some `k`.
-/

namespace OMA.S_arxiv_2005_05505

/-- The infinite word `w` contains an occurrence of the pattern `p`. -/
def Occurs {k : ℕ} (p : List ℕ) (w : ℕ → Fin k) : Prop :=
  ∃ h : ℕ → List (Fin k), (∀ x ∈ p, h x ≠ []) ∧
    ∃ i : ℕ, List.ofFn (fun j : Fin (p.flatMap h).length => w (i + j)) = p.flatMap h

/-- `p` is `k`-avoidable: some infinite word over `k` letters avoids `p`. -/
def KAvoidable (k : ℕ) (p : List ℕ) : Prop :=
  ∃ w : ℕ → Fin k, ¬ Occurs p w

/-- `p` is avoidable: it is `k`-avoidable for some `k`. -/
def Avoidable (p : List ℕ) : Prop :=
  ∃ k : ℕ, KAvoidable k p

/-- Every avoidable palindrome pattern is 4-avoidable. -/
theorem main : ∀ p : List ℕ, p.reverse = p → Avoidable p → KAvoidable 4 p := by
  sorry

end OMA.S_arxiv_2005_05505
