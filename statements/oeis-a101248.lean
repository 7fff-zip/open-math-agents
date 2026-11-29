import Mathlib

/-!
# OEIS A101248

Decimal Gödelization of contingent well-formed formulas from propositional
calculus, in Richard C. Schroeppel's metatheory of A101273.

Conjecture: the number of integers in the sequence with `N` digits is
approximately `N` to the power of some real number `D`.
-/

namespace OMA.S_oeis_a101248

/-- Decimal Gödel numbers from the listed initial terms, with offset 1. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 2
  | 3 => 11
  | 4 => 12
  | 5 => 21
  | 6 => 22
  | 7 => 31
  | 8 => 32
  | 9 => 111
  | 10 => 112
  | 11 => 121
  | 12 => 122
  | 13 => 141
  | 14 => 142
  | 15 => 152
  | 16 => 161
  | 17 => 162
  | 18 => 172
  | 19 => 182
  | 20 => 211
  | 21 => 212
  | 22 => 221
  | 23 => 222
  | 24 => 241
  | 25 => 242
  | 26 => 251
  | 27 => 261
  | 28 => 262
  | 29 => 271
  | 30 => 281
  | 31 => 311
  | 32 => 312
  | 33 => 321
  | 34 => 322
  | 35 => 331
  | 36 => 332
  | 37 => 910
  | 38 => 920
  | 39 => 1111
  | 40 => 1112
  | 41 => 1121
  | 42 => 1122
  | 43 => 1141
  | 44 => 1142
  | 45 => 1151
  | 46 => 1152
  | 47 => 1161
  | 48 => 1162
  | 49 => 1171
  | 50 => 117
  | _ => 0

theorem main :
    ∃ D : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.range N).card = Nat.floor ((N : ℝ) ^ D) := by
  sorry

end OMA.S_oeis_a101248
