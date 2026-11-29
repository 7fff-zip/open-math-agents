import Mathlib

/-!
# A147801: Minimal value of A007947(m*(3^n-m)) with m coprime to 3.

Source: https://oeis.org/A147801
Credit: @Aryan-Poonacha

Both entries start at n = 1. Following the searches in A147801 and A147802,
m is the smaller positive summand of 3^n. A147802 takes the least minimizer.
-/

namespace OMA.S_oeis_a147801

def splits (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ 2 * m < 3 ^ n ∧ m.Coprime 3}

noncomputable def kernelValue (n m : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (m * (3 ^ n - m))

noncomputable def a147801 (n : ℕ) : ℕ :=
  sInf (kernelValue n '' splits n)

noncomputable def a147802 (n : ℕ) : ℕ :=
  sInf {m ∈ splits n | ∀ j ∈ splits n, kernelValue n m ≤ kernelValue n j}

theorem main : ∀ n : ℕ, 1 ≤ n →
    kernelValue n (a147802 n) = a147801 n := by
  sorry

end OMA.S_oeis_a147801
