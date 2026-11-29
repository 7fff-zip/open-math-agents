import Mathlib

/-!
# Latin squares of bounded rank

Source: https://mathoverflow.net/questions/515241
Credit: @jarrettbranch

For each `n`, let `r(n)` be the minimum rank of an `n × n` Latin square with entries `1, …, n`. The
question: *Are there arbitrarily large n for which r(n) is bounded by a constant?* (The XOR
construction gives `r(2^k) ≤ k + 1`.)

Conventions:
* A Latin square with entries `1, …, n` is an `n × n` matrix `L` whose entries lie in `{1, …, n}`
  and whose rows and columns each contain every value exactly once (i.e. are injective). The rank
  is taken over `ℚ`.
* `main` states the affirmative answer: for some constant `C` there are arbitrarily large `n` with
  an `n × n` Latin square of rank at most `C`.
-/

namespace OMA.S_mo_515241

/-- `L` is a Latin square with entries `1, …, n`. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, 1 ≤ L i j ∧ L i j ≤ n) ∧ (∀ i, Function.Injective (L i)) ∧
    ∀ j, Function.Injective fun i => L i j

/-- The question of mo-515241, in the affirmative. -/
theorem main : ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ L : Fin n → Fin n → ℕ, IsLatin L ∧
    (Matrix.of fun i j => (L i j : ℚ)).rank ≤ C := by
  sorry

end OMA.S_mo_515241
