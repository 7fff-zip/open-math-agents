import Mathlib

/-!
# OEIS A289258: prime factors of numbers in A289257

Source: https://oeis.org/A289258
Credit: Sudharsan Rajendiran

A289257 lists the Novák numbers k (A006521: k divides `2^k + 1`) such that `2k` is a
Novák-Carmichael number (A124240: `λ(2k)` divides `2k`, where λ is the Carmichael function).
A289258 lists the primes dividing some term of A289257. Kalmynin conjectures that this sequence is
infinite; we state exactly this.

Conventions: `k ∣ 2^k + 1` is written `(2 : ZMod k) ^ k = -1`, and the Carmichael function
`λ(m)` is the exponent of the unit group `(ZMod m)ˣ`.
-/

namespace OMA.S_oeis_a289258

/-- A006521: `k` divides `2^k + 1`. -/
def IsNovak (k : ℕ) : Prop := (2 : ZMod k) ^ k = -1

/-- A124240: the Carmichael function `λ(m)` divides `m`. -/
def IsNovakCarmichael (m : ℕ) : Prop := Monoid.exponent (ZMod m)ˣ ∣ m

/-- A289257: Novák numbers `k ≥ 1` such that `2k` is Novák-Carmichael. -/
def InA289257 (k : ℕ) : Prop := 1 ≤ k ∧ IsNovak k ∧ IsNovakCarmichael (2 * k)

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ ∃ k, InA289257 k ∧ p ∣ k} := by
  sorry

end OMA.S_oeis_a289258
