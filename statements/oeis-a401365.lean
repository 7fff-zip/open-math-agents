import Mathlib

/-!
# Sun's Conjecture 1.3 for the character mod 4 (OEIS A401365)

Source: https://oeis.org/A401365
Credit: @max-otc

The claim in words: S_{-4}(n) = Sum_{k=1..n} (-1)^(k-Omega(k)) * kronecker(-4,k) is negative for all n >= 1.
Here a(n) = Sum_{k=1..n} lambda(k)*chi_{-4}(k) is A401365 (offset 0, a(0) = 0), and S_{-4}(n) = -a(n) because chi_{-4} vanishes on even k.
The theorem states Sun's claim directly in terms of S_{-4}(n), for all n >= 1.
kronecker(-4,k) is chi_{-4}(k), given by k mod 4 (0 for even k, 1 if k = 1 mod 4, -1 if k = 3 mod 4).
The OEIS comments say this conjecture fails (Gallego 2026, Corollary 4), so the statement is expected to be false. It is stated as the site asks.
-/

namespace OMA.S_oeis_a401365

/-- The nonprincipal Dirichlet character modulo 4, i.e. kronecker(-4,k). -/
def chi (k : ℕ) : ℤ :=
  if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0

/-- Liouville's function lambda(k) = (-1)^Omega(k). -/
def lam (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (Nat.primeFactorsList k).length

/-- A401365: a(n) = Sum_{k=1..n} lambda(k) * chi_{-4}(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, lam k * chi k

/-- Sun's sum S_{-4}(n) = Sum_{k=1..n} (-1)^(k-Omega(k)) * kronecker(-4,k). -/
def S (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - (Nat.primeFactorsList k).length) * chi k

theorem main : ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  sorry

end OMA.S_oeis_a401365
