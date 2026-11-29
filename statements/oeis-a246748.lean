import Mathlib

/-!
# OEIS A246748: A242719(k) ~ A242720(k) ~ prime(k)^2

Source: https://oeis.org/A246748
Credit: Sudharsan Rajendiran

A246748 lists the `n` with `A242719(n) = prime(n)^2 + 1` and
`A242720(n) - A242719(n) = 2 (prime(n) + 1)`. In connection with this, Vladimir Shevelev (Sep 2014)
conjectures that `A242719(k) ~ A242720(k) ~ prime(k)^2` as `k → ∞`. We state this as the
conjunction `A242719(k) ~ prime(k)^2` and `A242720(k) ~ prime(k)^2` (which together give the full
chain), with `~` as `Asymptotics.IsEquivalent Filter.atTop` over `ℝ`.

Definitions (inline, with `lpf = Nat.minFac`, the least prime factor A020639, and
`prime(n) = Nat.nth Nat.Prime (n - 1)`):
- A242719(n) is the smallest even `k` with `lpf(k-3) > lpf(k-1) ≥ prime(n)`;
- A242720(n) is the smallest even `k` such that `{k-3, k-1}` is not a twin prime pair and
  `lpf(k-1) > lpf(k-3) ≥ prime(n)`.
Both are taken as `sInf` of the corresponding set (the entries have offset 2; the asymptotic
statement does not depend on the values at small `n`). Natural subtraction only matters for `k < 3`,
where the conditions fail anyway.
-/

namespace OMA.S_oeis_a246748

/-- The `n`-th prime, `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A242719(n): the smallest even `k` with `lpf(k-3) > lpf(k-1) ≥ prime(n)`. -/
noncomputable def A242719 (n : ℕ) : ℕ :=
  sInf {k : ℕ | Even k ∧ Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧ prime n ≤ Nat.minFac (k - 1)}

/-- A242720(n): the smallest even `k` such that `{k-3, k-1}` is not a twin prime pair and
`lpf(k-1) > lpf(k-3) ≥ prime(n)`. -/
noncomputable def A242720 (n : ℕ) : ℕ :=
  sInf {k : ℕ | Even k ∧ ¬ ((k - 3).Prime ∧ (k - 1).Prime) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ prime n ≤ Nat.minFac (k - 3)}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ => (A242719 k : ℝ))
        (fun k : ℕ => ((prime k : ℝ)) ^ 2) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ => (A242720 k : ℝ))
        (fun k : ℕ => ((prime k : ℝ)) ^ 2) := by
  sorry

end OMA.S_oeis_a246748
