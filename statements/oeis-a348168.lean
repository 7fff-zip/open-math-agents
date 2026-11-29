import Mathlib

/-!
# OEIS A348168: lengths of prime sublists with gaps bounded by the second gap

Source: https://oeis.org/A348168
Credit: Sudharsan Rajendiran

Segment the list of primes into sublists `L_1, L_2, ...` with `L_1 = {2}` and
`L_n = {p_1, ..., p_a(n)}`, where `a(n)` is the largest `m` such that for `0 < i < m`,
`p_1 - prevprime(p_1) > p_2 - p_1 >= p_(i+1) - p_i`. Ya-Ping Lu conjectures:
Conjecture 1: `lim N_i/n = k_i`, where `N_i` is the number of the first `n` sublists consisting of
`i` primes and `k_i` is a constant, with `k_2 > k_1 > k_3 > k_4 > ...`.
Conjecture 2: `lim (Sum_{i=1..n} a(i))/n = Sum_{i>=1} i k_i = e`.
We state both as one conjunction: there are constants `k_i` with the limits of Conjecture 1, the
ordering `k_2 > k_1 > k_3` and `k_i > k_(i+1)` for `i >= 3`, `Sum_{i>=1} i k_i = e`, and the
average sublist length tends to `e`.

Conventions: `P j = Nat.nth Nat.Prime j` (so `P 0 = 2`). A sublist starting at prime index
`s >= 1` has length `len s`, the least `i >= 1` at which the condition
`P s - P (s-1) > P (s+1) - P s >= P (s+i) - P (s+i-1)` fails; this is the largest `m` for which the
condition holds for all `0 < i < m` (junk `0` if it never fails). `start n` is the prime index of
the first element of `L_n` (`start 1 = 0`), and `a 1 = 1`. The definitions reproduce the listed
data (checked numerically). `N_i(n)` counts `1 <= j <= n` with `a j = i`.
-/

namespace OMA.S_oeis_a348168

/-- The `j`-th prime, `P 0 = 2`. -/
noncomputable def P (j : ℕ) : ℕ := Nat.nth Nat.Prime j

/-- The condition at step `i` for a sublist starting at prime index `s`. -/
def cond (s i : ℕ) : Prop :=
  P (s + 1) - P s < P s - P (s - 1) ∧ P (s + i) - P (s + i - 1) ≤ P (s + 1) - P s

/-- The length of the sublist starting at prime index `s >= 1`. -/
noncomputable def len (s : ℕ) : ℕ := sInf {i : ℕ | 1 ≤ i ∧ ¬ cond s i}

/-- `start n` is the index of the first prime of `L_n` (`n >= 1`), and `a n` its length. -/
noncomputable def startLen : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | n + 2 => let s := (startLen (n + 1)).1 + (startLen (n + 1)).2
    (s, len s)

/-- A348168(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := (startLen n).2

/-- `N_i(n)`: the number of the first `n` sublists consisting of `i` primes. -/
noncomputable def cnt (i n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun j => a j = i).card

theorem main :
    ∃ k : ℕ → ℝ,
      (∀ i : ℕ, 1 ≤ i →
        Filter.Tendsto (fun n : ℕ => (cnt i n : ℝ) / n) Filter.atTop (nhds (k i))) ∧
      k 1 < k 2 ∧ k 3 < k 1 ∧ (∀ i : ℕ, 3 ≤ i → k (i + 1) < k i) ∧
      HasSum (fun i : ℕ => (i : ℝ) * k i) (Real.exp 1) ∧
      Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, (a j : ℝ)) / n) Filter.atTop
        (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a348168
