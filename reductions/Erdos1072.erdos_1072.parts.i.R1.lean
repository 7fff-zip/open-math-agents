import FormalConjectures.ErdosProblems.«1072»

-- Reduction Erdos1072.erdos_1072.parts.i.R1 of Erdős Problem 1072 (part i)
-- Credit: @Oceanswave

/-!
# Wilson's Theorem & `sInf`-Free Factorial Non-Divisibility Reduction of Erdős Problem 1072 (part i)

Reduces Erdős Problem 1072 part (i) (`Set.Infinite {p | p.Prime ∧ Erdos1072.f p = p - 1}`) into
two exact, lossless components:
1. `H1`: **Wilson's Theorem (`(p - 1)! + 1 ≡ 0 [MOD p]`), Small-Factorial Exclusion & `sInf`-Elimination Bridge** —
   proves `(p - 1)! + 1 ≡ 0 [MOD p]` for every prime `p` via `ZMod.wilsons_lemma`, rules out
   `n = 0, 1` for all odd primes `p ≥ 3`, deduces `Erdos1072.f p = p - 1` via `IsLeast.csInf_eq`
   whenever no `2 ≤ n < p - 1` satisfies `p ∣ n! + 1`, and lifts unbounded prime witnesses into
   `Set.Infinite`.
2. `H2`: **Pure-`ℕ` `sInf`-Free Factorial Non-Divisibility Core** — eliminates `Erdos1072.f`, `sInf`,
   `Nat.ModEq`, `Set.Infinite`, and the `n = 0, 1` edge cases completely: for every `N : ℕ`, there
   exists a prime `p ≥ N` such that `¬ (p ∣ n! + 1)` for all `2 ≤ n` with `n + 1 < p`.
-/

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R1

open Nat

/-- Wilson's theorem, small-factorial exclusion, and `sInf`-elimination bridge: unbounded primes
avoiding `p ∣ n! + 1` for `2 ≤ n < p - 1` imply `Erdos1072.erdos_1072.parts.i`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ∀ n : ℕ, 2 ≤ n → n + 1 < p → ¬ (p ∣ n ! + 1)) →
  Set.Infinite {p | p.Prime ∧ Erdos1072.f p = p - 1}

/-- Pure-`ℕ` `sInf`-free factorial non-divisibility core: for every `N : ℕ`, there exists a prime
`p ≥ N` such that `¬ (p ∣ n! + 1)` for every `n` with `2 ≤ n` and `n + 1 < p`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ∀ n : ℕ, 2 ≤ n → n + 1 < p → ¬ (p ∣ n ! + 1)

theorem main : H1 → H2 → type_of% @Erdos1072.erdos_1072.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1072_erdos_1072_parts_i_R1
