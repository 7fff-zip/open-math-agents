import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6

/-!
# Reduction of `Erdos142.erdos_142.variants.lower.R6.H2`: Cauchy condensation onto doubly-exponential
scales `4 ^ (2 ^ m)` and the quadratic vs higher-order split

Target `OMA.R_Erdos142_erdos_142_variants_lower_R6.H2` asks for
`Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)` for every `k ≥ 4`.

Unconditionally proved below:
1. Condensed monotonicity (`condensed_density_antitone`): from `blockDensity_antitone` in `R6`,
   the doubly-exponential density sequence `m ↦ r k (4 ^ (2 ^ m)) / 4 ^ (2 ^ m)` is `Antitone`
   and non-negative.
2. Geometric ratio criterion (`summable_condensed_of_ratio`): if a non-negative sequence `a`
   satisfies `a (m + 1) ≤ θ * a m` for some `0 ≤ θ < 1 / 2` eventually (meaning squaring the
   interval `N ↦ N^2` reduces the `k`-AP-free density by a factor strictly below `1 / 2`), then
   `Summable (fun m => (2 : ℝ) ^ m * a m)` holds automatically.

This splits `R6.H2` without loss of generality into:
- `H1` (Cauchy's condensation test): for every non-negative antitone `d : ℕ → ℝ`,
  `Summable (fun m => (2 : ℝ) ^ m * d (2 ^ m)) → Summable d`.
- `H2` (`k = 4` quadratic-uniformity core): condensed summability on doubly-exponential scales
  `4 ^ (2 ^ m)` for `4`-AP-free sets.
- `H3` (`k ≥ 5` higher-order uniformity core): condensed summability on doubly-exponential scales
  `4 ^ (2 ^ m)` for `k`-AP-free sets.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R6

/-- Cauchy's condensation test for non-negative antitone sequences. -/
def H1 : Prop :=
  ∀ d : ℕ → ℝ, Antitone d → (∀ j : ℕ, 0 ≤ d j) →
    Summable (fun m : ℕ => (2 : ℝ) ^ m * d (2 ^ m)) → Summable d

/-- Condensed doubly-exponential summability for `k = 4` (quadratic uniformity regime). -/
def H2 : Prop :=
  Summable (fun m : ℕ => (2 : ℝ) ^ m * ((r 4 (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)))

/-- Condensed doubly-exponential summability for `k ≥ 5` (higher-order uniformity regime). -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    Summable (fun m : ℕ => (2 : ℝ) ^ m * ((r k (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)))

/-- The doubly-exponential density `m ↦ r k (4 ^ (2 ^ m)) / 4 ^ (2 ^ m)` is antitone. -/
theorem condensed_density_antitone {k : ℕ} (hk : 1 < k) :
    Antitone (fun m : ℕ => (r k (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)) := by
  intro m1 m2 hle
  exact blockDensity_antitone hk (Nat.pow_le_pow_right (by norm_num) hle)

/-- Geometric ratio criterion on doubly-exponential scales: if squaring `N ↦ N ^ 2` contracts the
density by a factor `θ < 1 / 2` eventually, then the condensed series `∑ 2^m * a m` converges. -/
theorem summable_condensed_of_ratio {a : ℕ → ℝ} (hnn : ∀ m, 0 ≤ a m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (M : ℕ) (hstep : ∀ m ≥ M, a (m + 1) ≤ θ * a m) :
    Summable (fun m : ℕ => (2 : ℝ) ^ m * a m) := by
  have hshift : ∀ t : ℕ, (2 : ℝ) ^ (M + t) * a (M + t) ≤ ((2 : ℝ) ^ M * a M) * (2 * θ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : a (M + (t + 1)) ≤ θ * a (M + t) := by
        rw [show M + (t + 1) = (M + t) + 1 by omega]
        exact hstep (M + t) (by omega)
      have h2 : (2 : ℝ) ^ (M + (t + 1)) = 2 * (2 : ℝ) ^ (M + t) := by
        rw [show M + (t + 1) = (M + t) + 1 by omega, pow_succ, mul_comm]
      rw [h2]
      calc 2 * (2 : ℝ) ^ (M + t) * a (M + (t + 1))
          ≤ 2 * (2 : ℝ) ^ (M + t) * (θ * a (M + t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * θ) * ((2 : ℝ) ^ (M + t) * a (M + t)) := by ring
        _ ≤ (2 * θ) * (((2 : ℝ) ^ M * a M) * (2 * θ) ^ t) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((2 : ℝ) ^ M * a M) * (2 * θ) ^ (t + 1) := by rw [pow_succ]; ring
  have hgeom : Summable (fun t : ℕ => ((2 : ℝ) ^ M * a M) * (2 * θ) ^ t) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
  have htail : Summable (fun t : ℕ => (2 : ℝ) ^ (M + t) * a (M + t)) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (hnn _)) hshift hgeom
  exact (summable_nat_add_iff M).mp (by simpa [add_comm] using htail)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R6.H2 := by
  intro hcond h4 h5 k hk
  have hk1 : 1 < k := by omega
  have hanti := blockDensity_antitone hk1
  have hnn : ∀ j : ℕ, 0 ≤ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j := fun j => by positivity
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact hcond _ hanti hnn h4
  · exact hcond _ hanti hnn (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3
