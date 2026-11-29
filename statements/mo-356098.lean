import Mathlib

/-!
# Is the nimber 2^(2^k) - 1 a multiplicative generator of the nimber field below 2^(2^k)?

Source: https://mathoverflow.net/questions/356098
Credit: Sudharsan Rajendiran

Let `t = 2^(2^k)`. The nimbers below `t` form a finite field `[t]` (nim addition and nim
multiplication). The asker checked that for `k ≤ 6` the integer `t - 1` (in the usual arithmetic
sense) is a multiplicative generator of the cyclic group `[t] \ {0}`, and asks whether this holds
for every `k`. The question has no answer; we state the affirmative answer suggested by the
asker's computations.

Conventions: nimbers below `t` are represented by natural numbers. Nim addition is bitwise xor
(`^^^`). Nim multiplication is the Conway mex definition
`a ⊗ b = mex {a' ⊗ b ⊕ a ⊗ b' ⊕ a' ⊗ b' : a' < a, b' < b}`, implemented by a structural recursion
with fuel `a + b` (enough fuel, since every recursive call lowers `a + b`). Since `[t]` is a
subfield, `t - 1` generates `[t] \ {0}` iff every `x` with `0 < x < t` is a nim power of `t - 1`.
-/

namespace OMA.S_mo_356098

/-- Minimal excludant of a finite set of naturals. -/
noncomputable def mex (S : Finset ℕ) : ℕ := sInf {m : ℕ | m ∉ S}

/-- Nim multiplication with explicit fuel (correct whenever the fuel is at least `a + b`). -/
noncomputable def nimMulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b =>
    mex ((Finset.range a ×ˢ Finset.range b).image fun p =>
      nimMulAux f p.1 b ^^^ nimMulAux f a p.2 ^^^ nimMulAux f p.1 p.2)

/-- Nim multiplication `a ⊗ b` (Conway mex definition). -/
noncomputable def nimMul (a b : ℕ) : ℕ := nimMulAux (a + b) a b

/-- Nim power: `nimPow g i = g ⊗ g ⊗ ... ⊗ g` (`i` factors), with `nimPow g 0 = 1`. -/
noncomputable def nimPow (g : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => nimMul (nimPow g i) g

/-- For every `k`, every nonzero nimber below `2^(2^k)` is a nim power of `2^(2^k) - 1`, i.e.
`2^(2^k) - 1` is a multiplicative generator of `[2^(2^k)] \ {0}`. -/
theorem main : ∀ k x : ℕ, 0 < x → x < 2 ^ 2 ^ k → ∃ i : ℕ, nimPow (2 ^ 2 ^ k - 1) i = x := by
  sorry

end OMA.S_mo_356098
