import Mathlib

/-!
# OEIS A358612: extended Stirling numbers of the second kind (binary expansion of n)

Source: https://oeis.org/A358612
Credit: Sudharsan Rajendiran

A358612 is the irregular triangle `T(n, k)`, `n ≥ 0`, `1 ≤ k ≤ wt(n) + 2` (row length
`A000120(n) + 2`), of extended Stirling numbers of the second kind, computed by the PARI program
of the entry: `T(0, 1) = T(0, 2) = 1`, `T(n, 1) = 1` for `n > 0`, and for `n > 0`, `k > 1`,
`T(n, k) = k T(⌊n/2⌋, k) + T(⌊n/2⌋, k-1) - [n even] (T(n, k-1) + T(⌊n/2⌋, k-1))/(k-1)`.
Mikhail Kurkov conjectured:
1. `T(n, wt(n) + 2) = A341392(n)` for `n ≥ 0`, where `A341392(n) = A284005(n)/(1 + wt(n))!` and
   `A284005(0) = 1`, `A284005(n) = (1 + wt(n)) A284005(⌊n/2⌋)`;
2. `Sum_{i=1..wt(k)+2} i! i^m T(k, i) (-1)^(wt(k)-i+2) = A329369(2^m (2k+1))` for `m, k ≥ 0`;
3. (Jun 21 2024) `T(n, k) = (k-1)^g(n) T(h(n), k-1) + k^(g(n)+1) T(h(n), k)` for `n > 0`, `k > 1`,
   where `g(n) = A007814(n)` and `h(n) = A025480(n-1)`.
We state the conjunction of the three.

Conventions: `wt(n) = A000120(n)` is the number of 1s in the binary expansion; `T` is computed
over `ℚ` exactly as in the PARI program (with `T(n, 0) = 0`, never used inside the triangle); it
vanishes outside the triangle, as the PARI program does. `A007814(n)` is `padicValNat 2 n`.
`A025480` is defined by `A025480(2n) = n`, `A025480(2n+1) = A025480(n)`. A329369(n) is the number
of permutations of `{1, ..., m}` with excedance set `{m - i : 0 < i < m, b(i-1) = 1}`, where `b` are
the binary digits of `n` (`b(0)` least significant) and `m = Nat.size n + 1` is the least `m` for
which every binary digit index `k` of `n` satisfies `k < m - 1`; an excedance of `σ` is a position
`p` with `σ(p) > p`.
-/

namespace OMA.S_oeis_a358612

/-- `A000120(n)`: the binary weight of `n`. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- `T(n, k)` of A358612, as in the PARI program of the entry (values in `ℚ`). -/
def T : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, k + 1 =>
    if h : n = 0 ∨ k = 0 then
      (if n = 0 ∧ k + 1 < 3 then 1 else 0) + (if k = 0 ∧ 0 < n then 1 else 0)
    else
      (k + 1) * T (n / 2) (k + 1) + T (n / 2) k -
        (if n % 2 = 0 then (T n k + T (n / 2) k) / k else 0)
termination_by n k => (n, k)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)

/-- `A284005(0) = 1`, `A284005(n) = (1 + wt(n)) A284005(⌊n/2⌋)` for `n ≥ 1`. -/
def A284005 : ℕ → ℕ
  | 0 => 1
  | n + 1 => (1 + wt (n + 1)) * A284005 ((n + 1) / 2)

/-- `A341392(n) = A284005(n) / (1 + wt(n))!` (as a rational number). -/
def A341392 (n : ℕ) : ℚ := (A284005 n : ℚ) / ((1 + wt n).factorial : ℚ)

/-- `A025480`: `A025480(2n) = n`, `A025480(2n+1) = A025480(n)`. -/
def A025480 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then (n + 1) / 2 else A025480 ((n + 1) / 2)

/-- `A329369(n)`: the number of permutations of `{1, ..., m}` (`m = Nat.size n + 1`) whose
excedance set is `{m - i : 0 < i < m, bit i-1 of n is 1}`. Positions and values are shifted by
one (`Fin m` stands for `{1, ..., m}`). -/
def A329369 (n : ℕ) : ℕ :=
  let m := Nat.size n + 1
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    (Finset.univ.filter fun p : Fin m => p < σ p).image (fun p => p.val + 1) =
      ((Finset.Ico 1 m).filter fun i => n.testBit (i - 1)).image (fun i => m - i)).card

/-- Kurkov's three conjectured formulas for A358612. -/
theorem main :
    (∀ n : ℕ, T n (wt n + 2) = A341392 n) ∧
    (∀ m k : ℕ, ∑ i ∈ Finset.Icc 1 (wt k + 2),
        ((i.factorial : ℚ) * (i : ℚ) ^ m * T k i * (-1) ^ (wt k - i + 2)) =
          (A329369 (2 ^ m * (2 * k + 1)) : ℚ)) ∧
    (∀ n k : ℕ, 0 < n → 1 < k →
      T n k = ((k : ℚ) - 1) ^ padicValNat 2 n * T (A025480 (n - 1)) (k - 1) +
        (k : ℚ) ^ (padicValNat 2 n + 1) * T (A025480 (n - 1)) k) := by
  sorry

end OMA.S_oeis_a358612
