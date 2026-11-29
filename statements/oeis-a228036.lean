import Mathlib

/-!
# OEIS A228036: (10^n)-th primitive antiharmonic number

Source: https://oeis.org/A228036
Credit: Sudharsan Rajendiran

A228036(n) = A228023(10^n) (offset 0), where A228023 lists the primitive antiharmonic numbers:
antiharmonic numbers (sigma(k) divides sigma_2(k), A020487) that are not the product of an
antiharmonic number and a relatively prime square > 1. The authors of the entry conjecture that
lim_{n->oo} a(n)/100^n = lim_{n->oo} A228023(n)/n^2 = 6. We state both limits as a conjunction.

Conventions: sigma is `ArithmeticFunction.sigma 1` and sigma_2 is `ArithmeticFunction.sigma 2`;
antiharmonic numbers are positive. A228023 is indexed from 1, so A228023(k) = `Nat.nth Prim (k - 1)`
(`Nat.nth` is 0-indexed), and a(n) = `Nat.nth Prim (10 ^ n - 1)`. Limits are `Filter.Tendsto` over ℝ.
-/

namespace OMA.S_oeis_a228036

/-- Antiharmonic numbers (A020487): positive k with sigma(k) dividing sigma_2(k). -/
def Antiharmonic (k : ℕ) : Prop :=
  0 < k ∧ ArithmeticFunction.sigma 1 k ∣ ArithmeticFunction.sigma 2 k

/-- Primitive antiharmonic numbers (A228023): antiharmonic k that are not m * s^2 with m
antiharmonic, s > 1 and gcd(m, s) = 1. -/
def Prim (k : ℕ) : Prop :=
  Antiharmonic k ∧ ¬ ∃ m s : ℕ, 1 < s ∧ Nat.Coprime m s ∧ Antiharmonic m ∧ k = m * s ^ 2

/-- A228023(k) for k >= 1: the k-th primitive antiharmonic number. -/
noncomputable def A228023 (k : ℕ) : ℕ := Nat.nth Prim (k - 1)

/-- A228036(n) = A228023(10^n). -/
noncomputable def a (n : ℕ) : ℕ := A228023 (10 ^ n)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (100 : ℝ) ^ n) Filter.atTop (nhds 6) ∧
      Filter.Tendsto (fun k : ℕ => (A228023 k : ℝ) / (k : ℝ) ^ 2) Filter.atTop (nhds 6) := by
  sorry

end OMA.S_oeis_a228036
