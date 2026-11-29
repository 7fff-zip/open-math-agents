import Mathlib

/-!
# OEIS A386437: alternating sum of the 3x+1 trajectory, prime statistics

Source: https://oeis.org/A386437
Credit: @max-otc

Claim: a(n) is the alternating sum n - T(n) + T(T(n)) - ... over the 3x+1 trajectory of n, ending at 1. Let P(n) be the set of primes among a(1..n), and Q(n) the subset of primes occurring at least twice among a(1..n). The conjectures are |Q(n)|/|P(n)| → 11/100 and |P(n)|/n → 0, and the statement is their conjunction.
Conventions: offset 1; the first trajectory term n has sign +; the trajectory includes both n and 1. Only positive primes are counted; the ratios are taken in ℝ.
Not stated here: the numerical verification remarks (n ≤ 5·10^7, n ≤ 10^6) and the comment a(n) < A033493(n).
-/

namespace OMA.S_oeis_a386437

/-- The 3x+1 map. -/
def collatzStep (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- Number of steps to reach 1 (A006577). -/
noncomputable def steps (n : ℕ) : ℕ := sInf {k | collatzStep^[k] n = 1}

/-- A386437: alternating sum of the trajectory of n, first term with sign +. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (steps n + 1), (-1) ^ k * (collatzStep^[k] n : ℤ)

/-- Distinct primes among a(1..n). -/
def P (n : ℕ) : Set ℕ := {p | p.Prime ∧ ∃ k ∈ Finset.Icc 1 n, a k = (p : ℤ)}

/-- Primes occurring at least twice among a(1..n). -/
def Q (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ 2 ≤ {k | k ∈ Finset.Icc 1 n ∧ a k = (p : ℤ)}.ncard}

theorem main :
    Filter.Tendsto (fun n : ℕ => ((Q n).ncard : ℝ) / ((P n).ncard : ℝ))
      Filter.atTop (nhds (11 / 100)) ∧
    Filter.Tendsto (fun n : ℕ => ((P n).ncard : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a386437
