import Mathlib

/-!
# A multiplicity-one prime divisor of a binomial sum

Source: https://mathoverflow.net/questions/59653
Credit: Sudharsan Rajendiran

For `N ≥ 1` let `S_N = ∑_{k=0}^N C(N+k, k) 2^(N-k) (-1)^k`. Every prime `p` with `N/2 < p < 2N/3`
divides `S_N`; the question asks to show that for large `N` at least one such prime divides `S_N`
exactly once (`p ∣ S_N` but `p^2 ∤ S_N`). We state: for every sufficiently large `N` there is such a
prime. (Numerically the property fails for `N ∈ {1, 2, 3, 4, 6, 7, 10, 12, 14, 15, 16}` and holds
for `17 ≤ N < 400`.)

Conventions: `S_N` is an integer; `N/2 < p < 2N/3` is written as `N < 2p` and `3p < 2N`.
-/

namespace OMA.S_mo_59653

/-- `S_N = ∑_{k=0}^N C(N+k, k) 2^(N-k) (-1)^k`. -/
def S (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (N + 1), ((Nat.choose (N + k) k : ℤ) * 2 ^ (N - k) * (-1) ^ k)

theorem main :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p : ℕ, p.Prime ∧ N < 2 * p ∧ 3 * p < 2 * N ∧
      (p : ℤ) ∣ S N ∧ ¬ ((p : ℤ) ^ 2 ∣ S N) := by
  sorry

end OMA.S_mo_59653
