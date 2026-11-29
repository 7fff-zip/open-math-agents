import Mathlib

/-!
# Minimal sets of words that avoid every word in some position

Source: https://mathoverflow.net/questions/427358
Problem posted on MathOverflow (CC BY-SA 4.0).

Over an alphabet of `m` letters, call two words `b₁ ⋯ bₙ` and `c₁ ⋯ cₙ` of length `n` connected
if `bᵢ = cᵢ` for some `i`. Let `u_m(n)` be the least size of a set `P` of words of length `n`
such that every word `r` of length `n` is not connected to some `p ∈ P`. The question asks for
`u_m(n)`; the asker notes `u_2(n) = 2^n`.

`main` records the two cases settled on the thread: `u_2(n) = 2ⁿ` (every word must be in `P`,
since the only word not connected to `r` is its letterwise complement), and `u_m(n) = n + 1`
when `m > n` (the comments: the `n + 1` constant words on distinct letters work, and for any
`n` words there is a word connected to all of them, taking its `i`-th letter from the `i`-th
word). The general case is not formalized.

Conventions: the alphabet is `Fin m`, a word of length `n` is a function `Fin n → Fin m`.
-/

namespace OMA.S_mo_427358

/-- Every word `r` is not connected to some word of `P`. -/
def Avoiding (m n : ℕ) (P : Finset (Fin n → Fin m)) : Prop :=
  ∀ r : Fin n → Fin m, ∃ p ∈ P, ∀ i, r i ≠ p i

/-- `u_m(n)`: the least size of an avoiding set of words. -/
noncomputable def u (m n : ℕ) : ℕ :=
  sInf {k | ∃ P : Finset (Fin n → Fin m), P.card = k ∧ Avoiding m n P}

/-- `u_2(n) = 2ⁿ` for all `n`, and `u_m(n) = n + 1` whenever `m > n`. -/
theorem main : (∀ n : ℕ, u 2 n = 2 ^ n) ∧ (∀ m n : ℕ, n < m → u m n = n + 1) := by
  sorry

end OMA.S_mo_427358
