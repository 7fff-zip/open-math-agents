import Mathlib

/-!
# OEIS A341322: Primes p with p*r == q (mod p+r), q and r the next primes after p

Source: https://oeis.org/A341322
Credit: Sudharsan Rajendiran

A341322 lists the primes `p` such that `p*r ≡ q (mod p+r)`, where `q` and `r` are the next two
primes after `p`. The known terms are 2, 5, 7, 19 (no others below `10^9`). The entry remarks that
Cramér's conjecture implies `d^2 = o(x)` (with `x = (p+r)/2`, `d = (r-p)/2`), so that it implies the
sequence is finite. We state this implication.

Conventions: `P k = Nat.nth Nat.Prime k` is the `(k+1)`-st prime (`P 0 = 2`), so for `p = P k`
the next primes are `q = P (k+1)` and `r = P (k+2)`. Since `q < p + r`, the congruence
`p*r ≡ q (mod p+r)` is `(p*r) % (p+r) = q`. Cramér's conjecture is taken in its usual form
`p_{k+1} - p_k = O((log p_k)^2)`: there is a real constant `C` with
`P (k+1) - P k ≤ C * (log (P k))^2` for all `k`.
-/

namespace OMA.S_oeis_a341322

/-- The `(k+1)`-st prime, `P 0 = 2`. -/
noncomputable abbrev P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- Cramér's conjecture: prime gaps are `O((log p)^2)`. -/
def Cramer : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, ((P (k + 1) : ℝ) - P k) ≤ C * (Real.log (P k)) ^ 2

/-- The terms of A341322: primes `p = P k` with `(p * r) % (p + r) = q`, where `q = P (k+1)` and
`r = P (k+2)`. -/
def A341322 : Set ℕ :=
  {p | ∃ k : ℕ, p = P k ∧ (P k * P (k + 2)) % (P k + P (k + 2)) = P (k + 1)}

theorem main : Cramer → A341322.Finite := by
  sorry

end OMA.S_oeis_a341322
