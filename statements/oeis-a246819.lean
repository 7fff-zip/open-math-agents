import Mathlib

/-!
# OEIS A246819: a(n) = o(prime(n))

Source: https://oeis.org/A246819

Credit: @max-otc

Claim: with a(n) = max_{2<=k<=n} floor(A242719(k)/prime(k)) - prime(n) (offset 2), a(n) = o(prime(n)) as n tends to infinity.
A242719(n) is the smallest even k with lpf(k-3) > lpf(k-1) >= prime(n), where lpf is Nat.minFac and prime(1) = 2.
a is valued in ℤ so that the subtraction is not truncated; the max is a Finset.sup over Icc 2 n (only n >= 2 matters).
Not stated here: the remark that the conjecture would imply A242719(n) ~ prime(n)^2.
-/

namespace OMA.S_oeis_a246819

/-- The n-th prime, with prime(1) = 2. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A242719(n): smallest even k such that lpf(k-3) > lpf(k-1) >= prime(n). -/
noncomputable def A242719 (n : ℕ) : ℕ :=
  sInf {k : ℕ | Even k ∧ Nat.minFac (k - 3) > Nat.minFac (k - 1) ∧ Nat.minFac (k - 1) ≥ p n}

/-- A246819(n) = max_{2<=k<=n} floor(A242719(k)/prime(k)) - prime(n), valued in ℤ. -/
noncomputable def a (n : ℕ) : ℤ :=
  (((Finset.Icc 2 n).sup (fun k => A242719 k / p k) : ℕ) : ℤ) - (p n : ℤ)

/-- Conjecture: a(n) = o(prime(n)). -/
theorem main : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (p n : ℝ)) := by
  sorry

end OMA.S_oeis_a246819
