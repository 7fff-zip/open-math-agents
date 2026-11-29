import Mathlib

/-!
# Z.-W. Sun's symmetric binomial identity, cases n <= 5
Question: if x + y = -1 then
sum_{k=0}^n (-1)^k binom(x,k)^2 binom(y+z,n-k) = sum_{k=0}^n (-1)^k binom(y,k)^2 binom(x+z,n-k).
The question asks for a combinatorial proof; the identity itself is stated as known.

Source: https://mathoverflow.net/questions/304087
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes the identity for the special cases n = 0, 1, ..., 5 only (all rational x, y, z
  with x + y = -1), not for general n.
* binom(t,k) is the generalized binomial coefficient t(t-1)...(t-k+1)/k!, written with
  `descPochhammer`. Control: binom(5,2) = 10.
-/

namespace OMA.S_mo_304087

/-- Generalized binomial coefficient `t (t-1) ... (t-k+1) / k!` over `ℚ`. -/
noncomputable def gbinom (t : ℚ) (k : ℕ) : ℚ := (descPochhammer ℚ k).eval t / (k.factorial : ℚ)

theorem main : ∀ n : ℕ, n ≤ 5 → ∀ x y z : ℚ, x + y = -1 →
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * gbinom x k ^ 2 * gbinom (y + z) (n - k) =
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * gbinom y k ^ 2 * gbinom (x + z) (n - k) := by
  sorry

end OMA.S_mo_304087
