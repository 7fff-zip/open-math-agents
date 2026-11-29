import Mathlib

/-!
# OEIS A324155: representation conjecture for a(n)

Source: https://oeis.org/A324155
Credit: @max-otc

Claim: for every n ≥ 2, a(n) = k*n^m + j with m > 1, 0 < k < n and 0 ≤ j < (n^(m+1)-1)/(n-1) - n^m.
Conventions: offset 2. a(n) is the greatest N with pi(N) ≤ #{1 ≤ x ≤ N : x has no digit 0 in base n}.
It is defined as sSup of that set (which is bounded for n ≥ 2 according to the source). The quotient (n^(m+1)-1)/(n-1) is an exact natural-number division.
Not stated here: the estimates and asymptotic bounds on a(n).
-/

namespace OMA.S_oeis_a324155

/-- Number of base-n zerofree numbers x with 1 ≤ x ≤ N. -/
def zf (n N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun x => 0 ∉ Nat.digits n x)).card

/-- A324155: greatest N with pi(N) ≤ number of base-n zerofree numbers ≤ N. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {N : ℕ | Nat.primeCounting N ≤ zf n N}

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k m j : ℕ, 1 < m ∧ 0 < k ∧ k < n ∧
    j < (n ^ (m + 1) - 1) / (n - 1) - n ^ m ∧ a n = k * n ^ m + j := by
  sorry

end OMA.S_oeis_a324155
