import Mathlib

/-!
# A288537: eventual periods of RATS sequences, array A(b,n)

Source: https://oeis.org/A288537
Credit: @gaudinfrederic

Definition (OEIS): array `A(b,n)` by upward antidiagonals (`b > 1`,
`n > 0`): the eventual period of the RATS sequence in base `b` starting
from `n`; `0` is for infinity. RATS = Reverse Add Then Sort (Conway):
`x ↦ sortAscending(digits of x + reverse(x))` in base `b`.

Conjectures (in the comments of A288537):
* Conway: in row (base) 10, all `0`'s correspond to the same divergent
  RATS sequence, the Creeper (A164338). In Thiel's terms the Creeper is
  quasiperiodic with quasiperiod `2`: after every `2` steps the number of
  one of the digits (in this case `3` or `6`) increases by `1` while the
  other digits stay unchanged.
* Thiel: the divergent RATS sequences are always quasiperiodic.

## Encoding

* `IsPeriod b n p`: `p ≥ 1` and the orbit repeats `p` steps later at some
  time `t` (equality at one time propagates, the map is deterministic).
* "Orbit of `n` joins the Creeper" is stated as: some iterate of `n`
  equals some iterate of the Creeper seed `1` (deterministic map, so the
  tails coincide).
* "The number of one digit increases by 1 while other digits stay
  unchanged" is stated on digit multisets via `List.Perm`:
  `digits b (iter (k+Q))` is a permutation of `d :: digits b (iter k)`
  for some digit `d < b`. For the Creeper the added digit is `3` or `6`.
-/

namespace OMA.S_oeis_a288537

/-- Insert `x` into a descending list before the first strictly smaller
element. -/
def insD : ℕ → List ℕ → List ℕ
  | x, [] => [x]
  | x, y :: l => if y < x then x :: y :: l else y :: insD x l

/-- Descending insertion sort. -/
def descSort : List ℕ → List ℕ
  | [] => []
  | x :: l => insD x (descSort l)

/-- Digit reversal in base `b` (`Nat.ofDigits` is LSB-first, so
`ofDigits b (reverse (digits b x))` is the mirror). -/
def revB (b x : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits b x).reverse

/-- The RATS map in base `b`: add the mirror, then sort the digits
ascending in usual notation (MSB-first) — descending sort of the
LSB-first `Nat.digits` list, so produced leading zeros land at weight
`b^0`-free positions and are absorbed by `ofDigits`. -/
def rats (b x : ℕ) : ℕ :=
  Nat.ofDigits b (descSort (Nat.digits b (x + revB b x)))

/-- The `k`-th iterate of `rats b` starting from `n`. -/
def iter (b n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => rats b (iter b n k)

/-- `p` is an eventual period of the orbit: `p ≥ 1` and at some time `t`
the orbit repeats `p` steps later. -/
def IsPeriod (b n p : ℕ) : Prop :=
  1 ≤ p ∧ ∃ t : ℕ, iter b n (t + p) = iter b n t

/-- The conjectures on A288537: Conway's uniqueness of the divergent base
10 orbit (the Creeper, quasiperiodic with quasiperiod `2`, added digit
`3` or `6`), and Thiel's conjecture that every divergent RATS orbit is
quasiperiodic (one more digit every `Q` steps). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (¬ ∃ p : ℕ, IsPeriod 10 n p) →
      ∃ K M : ℕ, iter 10 n K = iter 10 1 M) ∧
    ((¬ ∃ p : ℕ, IsPeriod 10 1 p) ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ d : ℕ, (d = 3 ∨ d = 6) ∧
        (Nat.digits 10 (iter 10 1 (k + 2))).Perm
          (d :: Nat.digits 10 (iter 10 1 k))) ∧
    ∀ b n : ℕ, 2 ≤ b → 1 ≤ n →
      (∃ p : ℕ, IsPeriod b n p) ∨
      (∃ Q K : ℕ, 1 ≤ Q ∧ ∀ k : ℕ, K ≤ k → ∃ d : ℕ, d < b ∧
        (Nat.digits b (iter b n (k + Q))).Perm
          (d :: Nat.digits b (iter b n k))) := by
  sorry

end OMA.S_oeis_a288537
