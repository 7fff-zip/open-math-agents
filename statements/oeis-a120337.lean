import Mathlib

/-!
# OEIS A120337: Euler-irregular primes

Source: https://oeis.org/A120337
Credit: Sudharsan Rajendiran

A120337 lists the Euler-irregular primes: primes `p` dividing the Euler number `E(2k)` for some
`2k < p - 1`. Ernvall and Metsänkylä conjectured (1978) that the asymptotic density of this sequence
within the primes is `1 - 1/√e = 0.393469...`.

Conventions: the Euler numbers are `E(0) = 1` and, for `k ≥ 1`, `∑_{j=0..k} C(2k, 2j) E(2j) = 0`
(so `E(2) = -1, E(4) = 5, E(6) = -61`); `eulerTable k` is the list `[E(0), E(2), ..., E(2k)]` built
by structural recursion, and `E(2k) = (eulerTable k).getD k 0`. Since `E(0) = 1`, only `k ≥ 1` can
occur. The relative density within the primes is the limit of
`#{p ≤ x : p Euler-irregular} / π(x)` as `x → ∞`, and `1/√e = Real.exp (-1/2)`.
-/

namespace OMA.S_oeis_a120337

/-- The list `[E(0), E(2), ..., E(2k)]` of even-index Euler numbers. -/
def eulerTable : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => eulerTable k ++
      [-(∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (2 * (k + 1)) (2 * j) : ℕ) : ℤ) * (eulerTable k).getD j 0)]

/-- The Euler number `E(2k)`. -/
def eulerE (k : ℕ) : ℤ := (eulerTable k).getD k 0

/-- `p` is an Euler-irregular prime: `p` divides `E(2k)` for some `2k < p - 1`. -/
def IsEulerIrregular (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k

theorem main :
    Filter.Tendsto
      (fun x : ℕ => (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) / Nat.primeCounting x)
      Filter.atTop (nhds (1 - Real.exp (-1 / 2))) := by
  sorry

end OMA.S_oeis_a120337
