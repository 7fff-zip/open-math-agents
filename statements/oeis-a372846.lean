import Mathlib

/-!
# State bound for Zeckendorf multiplication automata

Sources: https://oeis.org/A372846 and https://arxiv.org/abs/2603.21645,
Sections 2 and 3.2. Digit pairs are read most significant first, and
leading zeroes are allowed. A missing transition rejects the input,
so a dead sink state is outside the bound.
-/

namespace OMA.S_oeis_a372846

def Valid (word : List Bool) : Prop :=
  ∀ left right : List Bool, word ≠ left ++ [true, true] ++ right

def value (word : List Bool) : ℕ :=
  let digits := word.reverse
  (Finset.range digits.length).sum fun i =>
    if digits.getD i false then Nat.fib (i + 2) else 0

def RecognizesMultiples {s : ℕ} (n : ℕ) (start : Fin s)
    (step : Fin s → Bool × Bool → Option (Fin s)) (accepts : Set (Fin s)) : Prop :=
  ∀ word : List (Bool × Bool),
    (∃ q ∈ accepts, word.foldl (fun state digit => state.bind fun p => step p digit)
        (some start) = some q) ↔
      Valid (word.map Prod.fst) ∧ Valid (word.map Prod.snd) ∧
        value (word.map Prod.snd) = n * value (word.map Prod.fst)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ (s : ℕ) (start : Fin s)
      (step : Fin s → Bool × Bool → Option (Fin s)) (accepts : Set (Fin s)),
      (s : ℝ) ≤ 2 * (n : ℝ) ^ 2 + ((1 + Real.sqrt 5) / 2) ^ 2 * n + 1 ∧
        step start (false, false) = some start ∧ RecognizesMultiples n start step accepts := by
  sorry

end OMA.S_oeis_a372846
