import Mathlib

/-!
# OEIS A332020: positive integers m which are quadratic residues modulo prime(m)

Source: https://oeis.org/A332020
Credit: @max-otc

Claim: let A(x) be the number of terms not exceeding x. Then A(x)/x tends to 1/2 as x tends to infinity.
Conventions: offset 1; prime(m) is `Nat.nth Nat.Prime (m-1)`; m is a quadratic residue mod p when
some natural x has x^2 ≡ m (mod p). Since m < prime(m), m is never divisible by prime(m).
-/

namespace OMA.S_oeis_a332020

/-- m is a positive integer that is a square modulo prime(m). -/
noncomputable def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ ∃ x : ℕ, x ^ 2 ≡ m [MOD Nat.nth Nat.Prime (m - 1)]

/-- A(x): the number of terms not exceeding x. -/
noncomputable def A (x : ℕ) : ℕ := {m : ℕ | m ≤ x ∧ IsTerm m}.ncard

theorem main : Filter.Tendsto (fun x : ℕ => (A x : ℝ) / (x : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a332020
