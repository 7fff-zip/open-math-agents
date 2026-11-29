import Mathlib

/-!
# OEIS A246821: conjecture a(n) = o(prime(n))

Source: https://oeis.org/A246821
Credit: @max-otc

Claim: a(n) = o(prime(n)) as n tends to infinity, where
a(n) = max_{2<=k<=n} floor(A242720(k)/prime(k)) - prime(n), with offset 2.
A242720(n) is the smallest even k such that {k-3,k-1} is not a twin prime pair
and lpf(k-1) > lpf(k-3) >= prime(n), with lpf = Nat.minFac. Here prime(n) = Nat.nth Nat.Prime (n-1).
The search is restricted to k >= 4, which loses nothing since lpf(k-3) >= 3 forces k-3 >= 3.
Not stated here: the consequence A242720(n) ~ prime(n)^2.
-/

namespace OMA.S_oeis_a246821

/-- The n-th prime, with prime 1 = 2. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A242720(n): smallest even k >= 4 with {k-3,k-1} not twin primes and
minFac(k-1) > minFac(k-3) >= prime(n). -/
noncomputable def A242720 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 4 ≤ k ∧ Even k ∧ ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3)}

/-- A246821(n) = max_{2<=k<=n} floor(A242720(k)/prime(k)) - prime(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  (((Finset.Icc 2 n).sup (fun k => A242720 k / pr k) : ℕ) : ℤ) - (pr n : ℤ)

theorem main : Asymptotics.IsLittleO Filter.atTop
    (fun n : ℕ => ((a n : ℤ) : ℝ)) (fun n : ℕ => ((pr n : ℕ) : ℝ)) := by
  sorry

end OMA.S_oeis_a246821
