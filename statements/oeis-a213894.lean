import Mathlib

/-!
# OEIS A213894: fixed points of the minimal number of 5's in n*[n,5,...,5,n] = [x,...,x]

Source: https://oeis.org/A213894
Credit: Sudharsan Rajendiran

For `n ≥ 2`, let `h(n)` (A262215) be the least `k ≥ 1` such that the simple continued fraction of
`n * [n; 5, ..., 5, n]` (with `k` entries 5) has the same first and last entry. A213894 lists the fixed
points `n ≥ 2` of `h`, i.e., `h(n) = n`. The entry conjectures that these are prime numbers analogous to
A000057 for the generalized Fibonacci sequences `f(n) = 5 f(n-1) + f(n-2)`: a prime is in the sequence
if and only if it divides some term of each sequence satisfying `f(n) = 5 f(n-1) + f(n-2)` with
positive integer `f(1)`, `f(2)`. We state: the set of fixed points equals the set of such primes.

Conventions: `cfVal` evaluates a finite simple continued fraction in `ℚ`; the expansion of a positive
rational `a / b` is the Euclidean quotient list (as PARI contfrac, used by the program of A262215),
computed with fuel `b + 1`, which suffices. `h n` is `sInf` of the admissible `k ≥ 1` (junk `0` if
there were none, which is never a fixed point).
-/

namespace OMA.S_oeis_a213894

/-- The value of the simple continued fraction `[a0; a1, ..., am]`. -/
def cfVal : List ℕ → ℚ
  | [] => 0
  | [a] => a
  | a :: l => a + 1 / cfVal l

/-- Euclidean continued fraction quotients of `a / b`, with fuel. -/
def euc : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, a, b => if b = 0 then [] else (a / b) :: euc f b (a % b)

/-- The continued fraction expansion of `n * [n; 5, ..., 5, n]` with `k` fives. -/
def expo (n k : ℕ) : List ℕ :=
  let x : ℚ := n * cfVal (n :: List.replicate k 5 ++ [n])
  euc (x.den + 1) x.num.toNat x.den

/-- A262215(n): the least `k ≥ 1` making first and last entries equal. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (expo n k).head? = (expo n k).getLast?}

/-- Primes dividing some term of every sequence `f(n) = 5 f(n-1) + f(n-2)` with `f(1), f(2) > 0`. -/
def DividesAll (p : ℕ) : Prop :=
  p.Prime ∧ ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 → (∀ n, 3 ≤ n → f n = 5 * f (n - 1) + f (n - 2)) →
    ∃ n, 1 ≤ n ∧ p ∣ f n

theorem main : {n : ℕ | 2 ≤ n ∧ h n = n} = {p : ℕ | DividesAll p} := by
  sorry

end OMA.S_oeis_a213894
