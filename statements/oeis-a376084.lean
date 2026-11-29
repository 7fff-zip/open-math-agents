import Mathlib

/-!
# OEIS A376084: Number of cryptarithmically unique primes with n decimal digits

Source: https://oeis.org/A376084
Credit: Sudharsan Rajendiran

A376084(n) is the number of `n`-digit primes `p` for which no other prime shares the same digit
pattern (A358497), and A006879(n) is the number of primes with `n` digits. The entry conjectures
`lim_{n → ∞} a(n)/A006879(n) = 1`.

Conventions: two numbers have the same digit pattern if they have the same number of decimal
digits and, for all digit positions `i, j`, the digits at `i` and `j` agree in one number exactly
when they agree in the other (positions are counted on `Nat.digits 10`, i.e. from the least
significant digit, which does not change the relation). `n`-digit numbers are those in
`[10^(n-1), 10^n)`; offset 1.
-/

namespace OMA.S_oeis_a376084

/-- `m` and `k` have the same decimal digit pattern. -/
def SamePattern (m k : ℕ) : Prop :=
  (Nat.digits 10 m).length = (Nat.digits 10 k).length ∧
    ∀ i j : ℕ, i < (Nat.digits 10 m).length → j < (Nat.digits 10 m).length →
      ((Nat.digits 10 m).getD i 0 = (Nat.digits 10 m).getD j 0 ↔
        (Nat.digits 10 k).getD i 0 = (Nat.digits 10 k).getD j 0)

/-- A376084(n): the number of `n`-digit primes `p` such that no other prime has the same digit
pattern as `p`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧
    ∀ q : ℕ, q.Prime → SamePattern p q → q = p}.ncard

/-- A006879(n): the number of primes with `n` decimal digits. -/
noncomputable def A006879 (n : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n}.ncard

/-- Conjecture: `a(n)/A006879(n) → 1` as `n → ∞`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / A006879 n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a376084
