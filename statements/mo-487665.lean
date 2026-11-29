import Mathlib

/-!
# MathOverflow 487665: series for ζ(5), ζ(7), ζ(9), ζ(11), ζ(13)

Source: https://mathoverflow.net/questions/487665
Credit: Sudharsan Rajendiran

Zhi-Wei Sun's question (2025) lists conjectural series identities involving
`ζ(5), ζ(7), ..., ζ(13)` built from `P(k) = 5460k^4 - 8341k^3 + 4864k^2 - 1280k + 128`, the harmonic
numbers `H_n^(m) = ∑_{0<j≤n} 1/j^m`, `L(k) = 5H_{2k} - 4H_k - H_{4k}`, `R_5(k)` and
`Z_5(k) = P(k)L(k) + R_5(k)`, plus a sixth identity (update of February 14, 2025) for
`93ζ(5) + 180ζ(4) log 2`. We state all six identities as a conjunction.

Reading: identity 1 carries the weight `binom(4k,2k)/((4k-1) k^7 binom(2k,k)^8)`. In identities 2-5
the factor `binom(2k,k)^8` is missing from the displayed weight; without it these series diverge
(the question states the convergence rate `1/4096`, which is exactly that of the weight with
`binom(2k,k)^8`). We use the weight of identity 1 for identities 1-5; numerically all six identities
hold to 38 digits with this reading.

Conventions: all quantities are real; `ζ(s)` for integer `s ≥ 2` is `∑_{n≥1} 1/n^s`; sums over
`k ≥ 1` are stated as `HasSum` of the shifted sequence `k ↦ f(k+1)`.
-/

namespace OMA.S_mo_487665

/-- `ζ(s) = ∑_{n ≥ 1} 1/n^s` (used for integers `s ≥ 2`). -/
noncomputable def zeta (s : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

/-- The generalized harmonic number `H_n^(m) = ∑_{0 < j ≤ n} 1/j^m`. -/
noncomputable def H (n m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ m

/-- `P(k) = 5460k^4 - 8341k^3 + 4864k^2 - 1280k + 128`. -/
noncomputable def P (k : ℕ) : ℝ :=
  5460 * (k : ℝ) ^ 4 - 8341 * (k : ℝ) ^ 3 + 4864 * (k : ℝ) ^ 2 - 1280 * k + 128

/-- `R_5(k) = (21840k^5 - 45800k^4 + 37525k^3 - 15040k^2 + 2944k - 224)/((4k-1)k)`. -/
noncomputable def R5 (k : ℕ) : ℝ :=
  (21840 * (k : ℝ) ^ 5 - 45800 * (k : ℝ) ^ 4 + 37525 * (k : ℝ) ^ 3 - 15040 * (k : ℝ) ^ 2
    + 2944 * k - 224) / ((4 * (k : ℝ) - 1) * k)

/-- `L(k) = 5H_{2k} - 4H_k - H_{4k}`. -/
noncomputable def L (k : ℕ) : ℝ := 5 * H (2 * k) 1 - 4 * H k 1 - H (4 * k) 1

/-- `Z_5(k) = P(k)L(k) + R_5(k)`. -/
noncomputable def Z5 (k : ℕ) : ℝ := P k * L k + R5 k

/-- The common weight `binom(4k,2k)/((4k-1) k^7 binom(2k,k)^8)` of identities 1-5. -/
noncomputable def w (k : ℕ) : ℝ :=
  (Nat.choose (4 * k) (2 * k) : ℝ) / ((4 * (k : ℝ) - 1) * (k : ℝ) ^ 7 * (Nat.choose (2 * k) k : ℝ) ^ 8)

/-- Summand of identity 2 (without the weight). -/
noncomputable def f7 (k : ℕ) : ℝ :=
  (H (2 * k - 1) 2 - 2 * H (k - 1) 2) * Z5 k + (H (2 * k - 1) 3 - H (k - 1) 3) * P k
    + L k * (-(1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4)
    - (21744 * (k : ℝ) ^ 3 - 23416 * (k : ℝ) ^ 2 + 8143 * k - 896) / (8 * (4 * (k : ℝ) - 1) * k)

/-- Summand of identity 3 (without the weight). -/
noncomputable def f9 (k : ℕ) : ℝ :=
  (H (k - 1) 4 + H (2 * k - 1) 4) * Z5 k + (H (k - 1) 5 + 2 * H (2 * k - 1) 5) * P k
    + L k * ((1796 * (k : ℝ) - 705) / (16 * k))
    + (7184 * (k : ℝ) ^ 2 - 4744 * k + 705) / (8 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1))

/-- Summand of identity 4 (without the weight). -/
noncomputable def f11 (k : ℕ) : ℝ :=
  (H (2 * k - 1) 6 - 2 * H (k - 1) 6) * Z5 k + 3 * (H (2 * k - 1) 7 - H (k - 1) 7) * P k
    + L k * (-(1323 * (4 * (k : ℝ) - 1)) / (64 * (k : ℝ) ^ 3))
    - 6615 * (4 * (k : ℝ) - 1) / (128 * (k : ℝ) ^ 4)

/-- Summand of identity 5 (without the weight). -/
noncomputable def f13 (k : ℕ) : ℝ :=
  (2 * H (2 * k - 1) 8 + 17 * H (k - 1) 8) * Z5 k
    + 2 * (4 * H (2 * k - 1) 9 + 17 * H (k - 1) 9) * P k
    + L k * (-(2091 * (4 * (k : ℝ) - 1)) / (128 * (k : ℝ) ^ 5))
    - 6273 * (4 * (k : ℝ) - 1) / (128 * (k : ℝ) ^ 6)

/-- The full summand of identity 6:
`256^k/(k^7 binom(2k,k)^7) (28 P6(k) (H_{2k} - H_k) + R6(k))` with `P6(k) = 21k^3 - 22k^2 + 8k - 1`
and `R6(k) = 2(2k-1)(42k^2 - 34k + 7)/k`. -/
noncomputable def g6 (k : ℕ) : ℝ :=
  (256 : ℝ) ^ k / ((k : ℝ) ^ 7 * (Nat.choose (2 * k) k : ℝ) ^ 7) *
    (28 * (21 * (k : ℝ) ^ 3 - 22 * (k : ℝ) ^ 2 + 8 * k - 1) * (H (2 * k) 1 - H k 1)
      + 2 * (2 * (k : ℝ) - 1) * (42 * (k : ℝ) ^ 2 - 34 * k + 7) / k)

theorem main :
    HasSum (fun k : ℕ => w (k + 1) * Z5 (k + 1)) (12 * zeta 5) ∧
    HasSum (fun k : ℕ => w (k + 1) * f7 (k + 1)) (15 * zeta 7) ∧
    HasSum (fun k : ℕ => w (k + 1) * f9 (k + 1)) (7 * zeta 9 + 18 * zeta 4 * zeta 5) ∧
    HasSum (fun k : ℕ => w (k + 1) * f11 (k + 1)) (30 * zeta 11) ∧
    HasSum (fun k : ℕ => w (k + 1) * f13 (k + 1)) (252 * zeta 4 * zeta 9 - 198 * zeta 13) ∧
    HasSum (fun k : ℕ => g6 (k + 1)) (93 * zeta 5 + 180 * zeta 4 * Real.log 2) := by
  sorry

end OMA.S_mo_487665
