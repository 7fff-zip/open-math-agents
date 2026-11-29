import Mathlib

/-!
# MO 76372: rational independence of ratios of logarithms of primes

Source: https://mathoverflow.net/questions/76372
Credit: Sudharsan Rajendiran

Let `p_0, p_1, ..., p_m` be distinct primes. The question asks to prove that the `m + 1` numbers
`log p_0 / log p_j` (`j = 0, ..., m`) are rationally independent, i.e. linearly independent over `ℚ`.
The comments note that this would follow from Schanuel's conjecture (which gives algebraic
independence of the logarithms of the primes); no proof is given in the thread.

Conventions: the primes are an injective family `p : Fin (m + 1) → ℕ` of primes, `p 0` playing the
role of `p_0`; rational independence is `LinearIndependent ℚ` of the real numbers
`Real.log (p 0) / Real.log (p j)` (the term `j = 0` equals `1`).
-/

namespace OMA.S_mo_76372

theorem main :
    ∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
      LinearIndependent ℚ (fun j : Fin (m + 1) => Real.log (p 0) / Real.log (p j)) := by
  sorry

end OMA.S_mo_76372
