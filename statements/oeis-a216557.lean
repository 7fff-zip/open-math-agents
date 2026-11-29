import Mathlib

/-!
# A216557: Return of a decimal substring under digit increment

Source: https://oeis.org/A216557
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a216557

abbrev Digit := Fin 10
abbrev Word := List Digit

/-- Ordinary decimal notation, most significant digit first, including the number zero. -/
def canonical (w : Word) : Prop := w = [0] ∨ ∃ d ds, d ≠ 0 ∧ w = d :: ds

/-- Interpret a concatenation as a number by discarding leading zeros. -/
def normalize (w : Word) : Word :=
  match w.dropWhile (· == 0) with
  | [] => [0]
  | d :: ds => d :: ds

/-- A216556 concatenates the decimal expansions of the incremented digits. -/
def bump (d : Digit) : Word := if d = 9 then [1, 0] else [d + 1]
def step (w : Word) : Word := w.flatMap bump

/-- A216587 takes the value -1 precisely when a number has no preimage. -/
def noPreimage (w : Word) : Prop := ¬ ∃ v, canonical v ∧ step v = w

noncomputable def returnTime (n : Word) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ n.IsInfix (step^[k] n)}

theorem main : ∀ n : Word, canonical n →
    (∀ l r : Digit, noPreimage (normalize (l :: (n ++ [r])))) →
    returnTime n = 0 := by
  sorry

end OMA.S_oeis_a216557
