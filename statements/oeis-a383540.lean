import Mathlib

/-!
# OEIS A383540: record values of (sin k)^k and semiconvergents of Pi/2

Source: https://oeis.org/A383540
Credit: Sudharsan Rajendiran

A383540 lists the positive integers k such that (sin k)^k sets a new record, i.e. is larger than
(sin j)^j for every positive j < k (1, 8, 33, 48269, ...). Jwalin Bhatt conjectured (Aug 14 2026):
let p/q be a convergent or a semiconvergent to Pi/2 with q odd; then every term is either p, when
p is even or q = 1 (mod 4), or 3p, when p is odd and q = 3 (mod 4).

Conventions: the statement is read as: for every term k there is a convergent or semiconvergent p/q
of Pi/2 with q odd such that k = p (with p even or q = 1 mod 4) or k = 3p (with p odd and
q = 3 mod 4). The partial quotients `cf n` of Pi/2 are computed by the floor/fractional-part
iteration. With `P 0 = 0, P 1 = 1, Q 0 = 1, Q 1 = 0` and `P (n+2) = cf n * P (n+1) + P n` (same for
`Q`), the n-th convergent is `P (n+2) / Q (n+2)`. The convergents and semiconvergents are taken to be
the fractions `(P n + j * P (n+1)) / (Q n + j * Q (n+1))` with `1 ≤ j ≤ cf n` (j = cf n gives the
convergent `P (n+2) / Q (n+2)`).
-/

namespace OMA.S_oeis_a383540

/-- The complete quotients of the continued fraction of Pi/2. -/
noncomputable def x : ℕ → ℝ
  | 0 => Real.pi / 2
  | n + 1 => 1 / Int.fract (x n)

/-- The partial quotients of the continued fraction of Pi/2: `[1; 1, 1, 3, 31, ...]`. -/
noncomputable def cf (n : ℕ) : ℕ := ⌊x n⌋.toNat

/-- Numerators: `P 0 = 0`, `P 1 = 1`, `P (n+2) = cf n * P (n+1) + P n`. -/
noncomputable def P : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => cf n * P (n + 1) + P n

/-- Denominators: `Q 0 = 1`, `Q 1 = 0`, `Q (n+2) = cf n * Q (n+1) + Q n`. -/
noncomputable def Q : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => cf n * Q (n + 1) + Q n

/-- `k` is a term of A383540: `(sin k)^k` exceeds `(sin j)^j` for all positive `j < k`. -/
def IsRecord (k : ℕ) : Prop :=
  0 < k ∧ ∀ j : ℕ, 0 < j → j < k → Real.sin (j : ℝ) ^ j < Real.sin (k : ℝ) ^ k

theorem main :
    ∀ k : ℕ, IsRecord k →
      ∃ n j : ℕ, 1 ≤ j ∧ j ≤ cf n ∧ Odd (Q n + j * Q (n + 1)) ∧
        ((k = P n + j * P (n + 1) ∧
            (Even (P n + j * P (n + 1)) ∨ (Q n + j * Q (n + 1)) % 4 = 1)) ∨
          (k = 3 * (P n + j * P (n + 1)) ∧ Odd (P n + j * P (n + 1)) ∧
            (Q n + j * Q (n + 1)) % 4 = 3)) := by
  sorry

end OMA.S_oeis_a383540
