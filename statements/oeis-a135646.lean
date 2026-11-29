import Mathlib

/-!
# OEIS A135646: Number of coprime pairs (i, j) with 1 ≤ i ≤ m and 1 ≤ j ≤ n

OEIS A135646 gives the table `a(m, n)` (read by antidiagonals) counting pairs `(i, j)` of positive
integers with `1 ≤ i ≤ m`, `1 ≤ j ≤ n`, and `gcd(i, j) = 1`.

In the Formula section of OEIS A135646, the entry records the conjecture:
  `a(m, n) ~ m * n - ∑_{i=1}^m (i - φ(i)) * (n / i) = n * ∑_{i=1}^m φ(i) / i ~ 6 * m * n / π^2`
as `m → ∞` (and `n → ∞` for the two-variable asymptotic of `a(m, n)`).

We formalize all parts of this statement:
1. The exact algebraic identity `m * n - ∑_{i=1}^m (i - φ(i)) * (n / i) = n * ∑_{i=1}^m φ(i) / i`.
2. The asymptotic `(∑_{i=1}^m φ(i) / i) / (6 * m / π^2) → 1` as `m → ∞`.
3. The two-variable asymptotic `a(m, n) / (n * ∑_{i=1}^m φ(i) / i) → 1` as `m, n → ∞`.
4. The two-variable asymptotic `a(m, n) / (6 * m * n / π^2) → 1` as `m, n → ∞`.

Source: https://oeis.org/A135646
-/

namespace OMA.S_oeis_a135646

open Filter Topology

/-- `a m n` is the number of coprime pairs `(i, j)` with `1 ≤ i ≤ m` and `1 ≤ j ≤ n` (OEIS A135646). -/
def a (m n : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 n).filter (fun p => Nat.Coprime p.1 p.2)).card

theorem main :
    (∀ m n : ℕ,
      (m : ℝ) * (n : ℝ) -
        ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - (Nat.totient i : ℝ)) * ((n : ℝ) / (i : ℝ)) =
      (n : ℝ) * ∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) ∧
    Tendsto
      (fun m : ℕ =>
        (∑ i ∈ Finset.Icc 1 m, (Nat.totient i : ℝ) / (i : ℝ)) /
          (6 * (m : ℝ) / Real.pi ^ 2))
      atTop (𝓝 1) ∧
    Tendsto
      (fun p : ℕ × ℕ =>
        (a p.1 p.2 : ℝ) /
          ((p.2 : ℝ) * ∑ i ∈ Finset.Icc 1 p.1, (Nat.totient i : ℝ) / (i : ℝ)))
      (atTop ×ˢ atTop) (𝓝 1) ∧
    Tendsto
      (fun p : ℕ × ℕ =>
        (a p.1 p.2 : ℝ) / (6 * (p.1 : ℝ) * (p.2 : ℝ) / Real.pi ^ 2))
      (atTop ×ˢ atTop) (𝓝 1) := by
  sorry

end OMA.S_oeis_a135646
