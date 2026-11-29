import Mathlib

/-!
# OEIS A362017: leading primes of the prime sublists of A348168

Source: https://oeis.org/A362017
Credit: Sudharsan Rajendiran

A348168 segments the list of primes into sublists `L_1, L_2, ...` with `L_1 = {2}` and
`L_n = {p_1, ..., p_m}` where `m = A348168(n)` is the largest `m` such that for `0 < i < m`,
`p_1 - prevprime(p_1) > p_2 - p_1 >= p_{i+1} - p_i`. A362017(n) (offset 1) is the leading prime of
`L_n` (terms 2, 3, 5, 7, 11, 17, 23, 29, 37, 53, ...). Conjecture 2 of A348168 (Ya-Ping Lu) says
that the average sublist length `(Sum_{i=1..n} A348168(i))/n` tends to `e`. Ya-Ping Lu (Apr 2023)
remarks that if Conjecture 2 is true, then `a(n)/prime(round((n-1)*e)+1) -> 1`. We state this
implication (the identification of the limit in Conjecture 2 with `Sum i*k_i` from Conjecture 1 is
not part of the hypothesis; only the value `e` is used).

Conventions: `P j = Nat.nth Nat.Prime j` is the prime of 0-based index `j`, so `prime(k) = P (k-1)`.
`len j` is the length of the sublist whose first prime is `P j`: it is `1` if `j = 0` or if
`P (j+1) - P j >= P j - P (j-1)`; otherwise it is the least `i >= 1` with
`P (j+i) - P (j+i-1) > P (j+1) - P j` (the maximal run of gaps not exceeding the first gap).
`lead n` is the 0-based prime index of the first prime of `L_(n+1)`, so `A348168(n) = len (lead (n-1))`
and `a(n) = P (lead (n-1))`. `round` is `round` on `ℝ` (to `ℤ`), then `Int.toNat`.
-/

namespace OMA.S_oeis_a362017

/-- The prime of 0-based index `j`, `P 0 = 2`. -/
noncomputable def P (j : ℕ) : ℕ := Nat.nth Nat.Prime j

/-- The length of the A348168 sublist starting at the prime `P j`. -/
noncomputable def len (j : ℕ) : ℕ :=
  if j ≠ 0 ∧ P (j + 1) - P j < P j - P (j - 1) then
    sInf {i : ℕ | 1 ≤ i ∧ P (j + 1) - P j < P (j + i) - P (j + i - 1)}
  else 1

/-- `lead n`: 0-based prime index of the first prime of the `(n+1)`-th sublist. -/
noncomputable def lead : ℕ → ℕ
  | 0 => 0
  | n + 1 => lead n + len (lead n)

/-- A348168(n): the number of primes in the `n`-th sublist (offset 1). -/
noncomputable def b (n : ℕ) : ℕ := len (lead (n - 1))

/-- A362017(n): the leading prime of the `n`-th sublist (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := P (lead (n - 1))

/-- Conjecture 2 of A348168: the average sublist length tends to `e`. -/
def Conjecture2 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((∑ i ∈ Finset.Icc 1 n, b i : ℕ) : ℝ) / n) Filter.atTop
    (nhds (Real.exp 1))

theorem main :
    Conjecture2 →
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / (P (round (((n : ℝ) - 1) * Real.exp 1)).toNat : ℝ))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a362017
