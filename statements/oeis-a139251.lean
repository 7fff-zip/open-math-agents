import Mathlib

/-!
# A139251: Toothpicks added between the specified stages

Source: https://oeis.org/A139251
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a139251

/-- Number added at stage n, by the Sloane–Applegate recurrence in A139251.
The entries at 0 and at powers of two equal their indices. -/
def added (n : ℕ) : ℕ :=
  let b := 2 ^ Nat.log 2 n
  if h : 1 < b ∧ b < n then 2 * added (n - b) + added (n - b + 1) else n
termination_by n
decreasing_by all_goals omega

/-- A000043 indexes the Mersenne prime exponents in increasing order, from k = 1. -/
noncomputable def exponent (k : ℕ) := Nat.nth (fun e => (2 ^ e - 1 : ℕ).Prime) (k - 1)

/-- A061652, A000668 and the even perfect numbers have the same exponent index.
Their terms are respectively 2^(e-1), 2^e-1, and their product (OEIS and Euclid–Euler).
The primality guard restricts the statement to existing entries. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    let e := exponent k
    (2 ^ e - 1 : ℕ).Prime →
    ∑ t ∈ Finset.Icc (2 ^ (e - 1)) (2 ^ e - 1), added t =
      2 ^ (e - 1) * (2 ^ e - 1) := by
  sorry

end OMA.S_oeis_a139251
