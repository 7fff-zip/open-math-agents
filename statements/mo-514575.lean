import Mathlib

/-!
# MathOverflow 514575: is this rational function a Hilbert series?

Source: https://mathoverflow.net/questions/514575
Credit: Sudharsan Rajendiran

For `n = 2m` let `F_n(X) = ∑_{k=0}^n (-1)^k C(n, k) X^(k(n-k))`. It is known that `F_n` is
divisible by `2(1-X)^m` and that the quotient has nonnegative coefficients
`a_{m,k} = ∑_{j=0}^m (-1)^j C(2m, j) C(m-1+k-2mj+j^2, m-1)` for `k ≤ m^2 - m`. The question
(due to Zach Teitler) asks whether, for every `m`, `(a_{m,k})_{k ≥ 0}` is the Hilbert function of
a standard graded algebra, equivalently (Macaulay's theorem) an O-sequence. We state the
positive answer in the O-sequence form, together with the (known) nonnegativity, which makes
the cast to `ℕ` harmless.

Conventions: `m ≥ 1`. The quotient has degree `m^2 - m`, so `a_{m,k} = 0` for `k > m^2 - m`.
In the formula, `C(m-1+t, m-1)` is the coefficient of `X^t` in `(1-X)^(-m)`, i.e. it is `0`
for `t < 0`. A sequence `h` is an O-sequence iff `h_0 = 1` and `h_(k+1) ≤ h_k^<k>` for all
`k ≥ 1`, where for `h = C(n_k, k) + C(n_(k-1), k-1) + ... + C(n_j, j)` (the `k`-binomial
expansion, `n_k > ... > n_j ≥ j ≥ 1`) one sets `h^<k> = ∑ C(n_i + 1, i + 1)`, and `0^<k> = 0`.
The expansion is computed greedily: `n_k` is the largest `N` with `C(N, k) ≤ h`. We checked
numerically that this formula reproduces the quotient `F_n / (2(1-X)^m)` for `m ≤ 6`.
-/

namespace OMA.S_mo_514575

/-- `C(m-1+t, m-1)` for an integer `t`, as the coefficient of `X^t` in `(1-X)^(-m)`
(zero for `t < 0`). -/
def cb (m : ℕ) (t : ℤ) : ℤ := if t < 0 then 0 else ((m - 1 + t.toNat).choose (m - 1) : ℤ)

/-- The coefficient `a_{m,k}` of `X^k` in `F_(2m)(X) / (2(1-X)^m)`. -/
def a (m k : ℕ) : ℤ :=
  if k ≤ m ^ 2 - m then
    ∑ j ∈ Finset.range (m + 1),
      (-1) ^ j * ((2 * m).choose j : ℤ) * cb m ((k : ℤ) - 2 * m * j + (j : ℤ) ^ 2)
  else 0

/-- Macaulay's `h^<k>`, computed from the greedy `k`-binomial expansion of `h`. -/
def macPow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, h =>
    if h = 0 then 0 else
      let n := Nat.findGreatest (fun N => N.choose (k + 1) ≤ h) (h + k + 1)
      (n + 1).choose (k + 2) + macPow k (h - n.choose (k + 1))

/-- `h` is an O-sequence: `h_0 = 1` and `h_(k+1) ≤ h_k^<k>` for every `k ≥ 1`. -/
def IsOSequence (h : ℕ → ℕ) : Prop :=
  h 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → h (k + 1) ≤ macPow k (h k)

theorem main :
    ∀ m : ℕ, 1 ≤ m → (∀ k, 0 ≤ a m k) ∧ IsOSequence fun k => (a m k).toNat := by
  sorry

end OMA.S_mo_514575
