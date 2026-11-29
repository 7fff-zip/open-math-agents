import Mathlib

/-!
# MO 456138: a binary-expansion sequence whose sorted values hit powers of two at partition numbers

Source: https://mathoverflow.net/questions/456138
Credit: Sudharsan Rajendiran

Let `p(n)` be the partition numbers (A000041), `ℓ(n) = ⌊log₂ n⌋` and `wt(n)` the binary weight
(A000120). Define `a(0) = 0` and, for `n > 0`, `a(n) = (2 g(n) + 1) 2^(ℓ(n) - h(n))` where
`g(n) = a(n - 2^ℓ(n))` and `h(n) = 0` if `g(n) = 0`, `h(n) = wt(g(n)) - 1` otherwise. Let `b` be
the strictly increasing sequence with `b(0) = 0` containing exactly the values of `a`. The asker
conjectures that `b(p(n)) = 2^(n-1)` for all `n > 0`.

Conventions: `ℓ(n) = Nat.log 2 n`, `wt(g) = (Nat.digits 2 g).count 1`; the exponent uses natural
subtraction (numerically `h(n) ≤ ℓ(n)` always, matching the PARI program's exact division); `a` is
injective numerically and `b n = Nat.nth (fun m => ∃ k, a k = m) n` enumerates its range in
increasing order (so `b 0 = a 0 = 0`); `p(n) = Fintype.card (Nat.Partition n)`.
-/

namespace OMA.S_mo_456138

/-- The sequence `a`: `a 0 = 0` and `a n = (2 g + 1) * 2 ^ (ℓ - h)` for `n > 0`, where
`ℓ = ⌊log₂ n⌋`, `g = a (n - 2 ^ ℓ)` and `h = 0` if `g = 0`, else `wt g - 1`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let g := a (n + 1 - 2 ^ Nat.log 2 (n + 1))
    (2 * g + 1) * 2 ^ (Nat.log 2 (n + 1) - if g = 0 then 0 else (Nat.digits 2 g).count 1 - 1)
decreasing_by exact Nat.sub_lt (Nat.succ_pos n) (by positivity)

/-- `b n`: the `n`-th smallest value of `a` (0-indexed), i.e. the increasing enumeration of the
range of `a`, with `b 0 = 0`. -/
noncomputable def b (n : ℕ) : ℕ :=
  Nat.nth (fun m => ∃ k, a k = m) n

theorem main : ∀ n : ℕ, 0 < n → b (Fintype.card (Nat.Partition n)) = 2 ^ (n - 1) := by
  sorry

end OMA.S_mo_456138
