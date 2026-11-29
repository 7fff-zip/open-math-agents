import Mathlib

/-!
# A318135: 10-adic cycle of x ↦ x^2+1 and A003095 residues

Source: https://oeis.org/A318135

Credit: @max-otc

Conjecture (Peter Bala): let r(k) be the residue of A003095(6k+1) mod 10^(6k+1). Then the first 2k+2 digits of r(k) (from the right) equal the first 2k+2 digits of the 10-adic integer a = ...1588948901.
Conventions: a is encoded by its residues A m mod 10^m (compatible family, A 1 = 1, and the 6-fold iterate of x ↦ x^2+1 fixes it). This forces the cycle a→b→c→d→e→f→a with a ≡ 1 mod 10.
The first 2k+2 digits agreeing means s(6k+1) ≡ A(2k+2) mod 10^(2k+2); k ranges over all naturals.
-/

namespace OMA.S_oeis_a318135

/-- A003095: a(0)=0, a(n+1)=a(n)^2+1. -/
def s : ℕ → ℕ
  | 0 => 0
  | n + 1 => s n ^ 2 + 1

/-- The map x ↦ x^2+1. -/
def g (x : ℕ) : ℕ := x ^ 2 + 1

theorem main :
    ∀ A : ℕ → ℕ, (∀ m, A m < 10 ^ m) → (∀ m, A (m + 1) % 10 ^ m = A m) →
      A 1 = 1 → (∀ m, (g^[6] (A m)) % 10 ^ m = A m) →
      ∀ k : ℕ, s (6 * k + 1) % 10 ^ (2 * k + 2) = A (2 * k + 2) := by
  sorry

end OMA.S_oeis_a318135
