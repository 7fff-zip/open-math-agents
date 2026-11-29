import Mathlib

/-!
# OEIS A272901: differences of largely composite numbers that are largely composite

Source: https://oeis.org/A272901
Credit: Sudharsan Rajendiran

Let `L(1) < L(2) < ...` be Ramanujan's largely composite numbers A067128: the `m ≥ 1` with
`d(m) ≥ d(k)` for all `1 ≤ k < m`. A272901(n) (offset 1) is the smallest `k ≥ 1` such that
`L(n+k) - L(n)` is in A067128, or `0` if there is no such `k`. Vladimir Shevelev and Peter J. C.
Moses conjectured (May 2016) that `a(151)` is the first zero term. We state this as: for every
`n` with `1 ≤ n < 151` some `k ≥ 1` works, and no `k ≥ 1` works for `n = 151`.

Conventions: `d(m)` is `m.divisors.card`; `L n = Nat.nth IsLargelyComposite (n - 1)` (Mathlib's
`Nat.nth` is 0-indexed; the set is infinite since `d` is unbounded).
-/

namespace OMA.S_oeis_a272901

/-- `m` is largely composite (A067128): `d(m) ≥ d(k)` for all `1 ≤ k < m`. -/
def IsLargelyComposite (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k < m → k.divisors.card ≤ m.divisors.card

/-- A067128(n): the n-th largely composite number (offset 1). -/
noncomputable def L (n : ℕ) : ℕ := Nat.nth IsLargelyComposite (n - 1)

/-- The condition defining A272901: `L(n+k) - L(n)` is largely composite. -/
def Good (n k : ℕ) : Prop := IsLargelyComposite (L (n + k) - L n)

theorem main :
    (∀ n : ℕ, 1 ≤ n → n < 151 → ∃ k : ℕ, 1 ≤ k ∧ Good n k) ∧
      ∀ k : ℕ, 1 ≤ k → ¬ Good 151 k := by
  sorry

end OMA.S_oeis_a272901
