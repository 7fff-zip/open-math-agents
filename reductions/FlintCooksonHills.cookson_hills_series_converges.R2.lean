import FormalConjectures.Wikipedia.FlintCooksonHills
import Mathlib

-- Reduction FlintCooksonHills.cookson_hills_series_converges.R2 of Convergence of the Flint Hills and Cookson Hills series — cookson hills series converges
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This reduction collapses the merged tree below R1 into one file. Everything that is already
-- proved there is inlined and checked here: the dyadic-spacing lemma (R1.H2), the admissible
-- parameter choice (R1.H1.R1.H1), the selection of separated approximations (R1.H1.R1.H2), the
-- glue turning a finite exclusion into the irrationality exponent bound for pi (R1.H1.R1), the
-- glue of R1.H1.R1.H3.R1, and the transfer from |sin n| to the distance of q pi to the integers, and the comparison
-- 1/(n^3 cos^2 n) <= 32/((2n)^3 sin^2 (2n)) turning Flint Hills into Cookson Hills (R1).
-- What remains are the two genuinely hard determinant statements about the truncated logarithmic
-- interpolation matrix built from rational approximations p_i/q_i of pi:
-- H1 (geometry): for admissible parameters and separated weights, the matrix has full row rank
--   (is linearly independent) at cofinally many degree bounds H;
-- H2 (arithmetic and analysis): if moreover every selected p_i/q_i is a q_i^(-nu) approximation of
--   pi, the rows become dependent at all sufficiently large degree bounds H.
-- Proof parts adapted from OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0, see below.

namespace OMA.R_FlintCooksonHills_cookson_hills_series_converges_R2

def H1 : Prop :=
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, wt i*b i.succ)/θ < H}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, wt i*a i.succ ≤ H}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)) +
            PowerSeries.trunc ⌈F*wt i/v⌉₊ (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))

def H2 : Prop :=
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      (∀ i < m, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν)) →
      ∃ L : ℝ, ∀ H : ℝ, L ≤ H → ¬
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, wt i*b i.succ)/θ < H}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, wt i*a i.succ ≤ H}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)) +
            PowerSeries.trunc ⌈F*wt i/v⌉₊ (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))


/-!
Specializes the parameter construction in OpenAI's The irrationality
exponent of pi is 2, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The Parameters, Sigma, DimensionLimits, and Dimension modules and the
initial-scale lemma are combined for the single-file project checker.
-/

/- Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0 (OpenAI, openai/math). -/

namespace OAI

namespace PiExponent

theorem exists_rational_parameters (ν : ℝ) (hν : 2 < ν) :
    ∃ θ A B C : ℚ,
      0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
      ν * ((A : ℝ) - θ) > 1 - θ ∧
      1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧
      (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 := by
  have hνpos : 0 < ν := by linarith
  have hdiv : 1 / ν < (1 / 2 : ℝ) :=
    (div_lt_iff₀ hνpos).2 (by linarith)
  obtain ⟨b, hbl, hbu⟩ := exists_rat_btwn (show (1 / 2 : ℝ) < 1 - 1 / ν by linarith)
  have hbpos : 0 < (b : ℝ) := by linarith
  have hb1 : (b : ℝ) < 1 := by
    have := one_div_pos.mpr hνpos
    linarith
  have hνb : ν * (b : ℝ) < ν - 1 := calc
    _ < ν * (1 - 1 / ν) := mul_lt_mul_of_pos_left hbu hνpos
    _ = ν - 1 := by field_simp
  have hcoeff : 0 < ν * (1 - (b : ℝ)) - 1 := by nlinarith
  have hδtop : 0 < min (1 : ℝ) ((2 * (b : ℝ) - 1) / ((b : ℝ) * b)) :=
    lt_min (by norm_num) (div_pos (by linarith) (mul_pos hbpos hbpos))
  obtain ⟨δ, hδpos, hδtop⟩ := exists_rat_btwn hδtop
  have hδ1 : (δ : ℝ) < 1 := lt_of_lt_of_le hδtop (min_le_left _ _)
  have hδsmall : (δ : ℝ) < (2 * (b : ℝ) - 1) / ((b : ℝ) * b) :=
    lt_of_lt_of_le hδtop (min_le_right _ _)
  have hδprod : (δ : ℝ) * ((b : ℝ) * b) < 2 * (b : ℝ) - 1 :=
    (lt_div_iff₀ (mul_pos hbpos hbpos)).mp hδsmall
  let θ : ℚ := 1 - δ
  let A : ℚ := 1 - b * δ
  have hθcast : (θ : ℝ) = 1 - (δ : ℝ) := by simp [θ]
  have hAcast : (A : ℝ) = 1 - (b : ℝ) * δ := by simp [A]
  have hθpos : 0 < (θ : ℝ) := by rw [hθcast]; linarith
  have hθA : (θ : ℝ) < A := by
    rw [hθcast, hAcast]
    nlinarith [mul_pos (sub_pos.mpr hb1) hδpos]
  have hApos : 0 < (A : ℝ) := lt_trans hθpos hθA
  have hA1 : (A : ℝ) < 1 := by
    rw [hAcast]
    nlinarith [mul_pos hbpos hδpos]
  have hAsq : (A : ℝ) ^ 2 < θ := by
    rw [hAcast, hθcast]
    nlinarith [mul_pos hδpos (sub_pos.mpr hδprod)]
  have hgap : 1 - (θ : ℝ) < ν * ((A : ℝ) - θ) := by
    rw [hAcast, hθcast]
    nlinarith [mul_pos hcoeff hδpos]
  have hCinterval : (A : ℝ) / θ < 1 / A := by
    apply (div_lt_div_iff₀ hθpos hApos).2
    nlinarith
  obtain ⟨C, hClo, hChi⟩ := exists_rat_btwn hCinterval
  have hC1 : 1 < (C : ℝ) := by
    have : (1 : ℝ) < (A : ℝ) / θ := (lt_div_iff₀ hθpos).2 (by simpa using hθA)
    exact lt_trans this hClo
  have hCpos : 0 < (C : ℝ) := by linarith
  have hACθ : (A : ℝ) < (C : ℝ) * θ := (div_lt_iff₀ hθpos).mp hClo
  have hCA : (C : ℝ) * A < 1 := (lt_div_iff₀ hApos).mp hChi
  have hAinvC : (A : ℝ) < 1 / C := (lt_div_iff₀ hCpos).2 (by nlinarith)
  have hCθ1 : (C : ℝ) * θ < 1 := by nlinarith [mul_lt_mul_of_pos_left hθA hCpos]
  have hBinterval : (A : ℝ) < min (1 / (C : ℝ)) ((C : ℝ) * θ) :=
    lt_min hAinvC hACθ
  obtain ⟨B, hBlo, hBhi⟩ := exists_rat_btwn hBinterval
  have hBinv : (B : ℝ) < 1 / C := lt_of_lt_of_le hBhi (min_le_left _ _)
  have hBCθ : (B : ℝ) < (C : ℝ) * θ := lt_of_lt_of_le hBhi (min_le_right _ _)
  exact ⟨θ, A, B, C, hθpos, hθA, hBlo, lt_trans hBCθ hCθ1,
    hgap, hC1, hBinv, hBCθ, hCθ1⟩

theorem exists_eta_preserving_exponent_gap
    (nu theta A : ℝ) (hnu : 2 < nu) (hA : 0 < A)
    (hgap : 1 - theta < nu * (A - theta)) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      0 < nu * (A * (1 - eta) - theta) - (1 - theta) := by
  let gap : ℝ := nu * (A - theta) - (1 - theta)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hnu_pos : 0 < nu := by linarith
  have hden_pos : 0 < 2 * nu * A := by positivity
  let eta : ℝ := min (1 / 2) (gap / (2 * nu * A))
  have heta_pos : 0 < eta := by
    dsimp [eta]
    exact lt_min (by norm_num) (div_pos hgap_pos hden_pos)
  have heta_half : eta ≤ 1 / 2 := min_le_left _ _
  have heta_lt_one : eta < 1 := by linarith
  have heta_gap : eta ≤ gap / (2 * nu * A) := min_le_right _ _
  have hscaled : eta * (2 * nu * A) ≤ gap :=
    (le_div_iff₀ hden_pos).mp heta_gap
  refine ⟨eta, heta_pos, heta_lt_one, ?_⟩
  dsimp [gap] at hgap_pos hscaled
  nlinarith



end PiExponent

end OAI

namespace OAI

namespace PiExponent

theorem exists_small_rational_sigma
    (m : ℕ) (α β θ : ℝ) (hα : α < 1) (hβ : β < 1) (hθ : θ < 1) :
    ∃ σ : ℚ, 0 < (σ : ℝ) ∧
      (1 + 3 * (σ : ℝ)) ^ (m + 1) * α < 1 ∧
      (1 + 3 * (σ : ℝ)) ^ m * β < 1 ∧
      (1 + (σ : ℝ)) * θ < 1 := by
  have hopenα : IsOpen {s : ℝ | (1 + 3 * s) ^ (m + 1) * α < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenβ : IsOpen {s : ℝ | (1 + 3 * s) ^ m * β < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenθ : IsOpen {s : ℝ | (1 + s) * θ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopen : IsOpen {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} :=
    hopenα.inter (hopenβ.inter hopenθ)
  have hzero : (0 : ℝ) ∈ {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} := by
    simpa using And.intro hα (And.intro hβ hθ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨σ, hσ0, hσε⟩ := exists_rat_btwn hε
  have hσmem : (σ : ℝ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ0]
    exact hσε
  exact ⟨σ, hσ0, hball hσmem⟩

end PiExponent

end OAI

namespace OAI

open Filter Topology

namespace PiExponent

 theorem tendsto_nat_add_one_div_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  simpa only [pow_one, pow_zero, ← add_div, zero_add] using h₁.add h₀

 theorem tendsto_pow_div_nat_add_one {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => r ^ n / ((n : ℝ) + 1)) atTop atTop := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) + 1) / r ^ n :=
    Filter.Eventually.of_forall fun n =>
      div_pos (by positivity) (pow_pos (zero_lt_one.trans hr) n)
  have hwithin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n)
      atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nat_add_one_div_pow hr, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n : ℕ => (((n : ℝ) + 1) / r ^ n)⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

end PiExponent

end OAI

namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace PiExponent

theorem dimensionK_le (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) ≤ C ^ m :=
  Nat.floor_le (pow_nonneg hC m)

theorem dimensionK_one_le (C : ℝ) (hC : 1 ≤ C) (m : ℕ) :
    1 ≤ ⌊C ^ m⌋₊ := by
  exact (Nat.one_le_floor_iff _).2 (one_le_pow₀ hC)

theorem dimensionW_pos (B : ℝ) (hB : 0 < B) (m : ℕ) :
    0 < (B ^ m)⁻¹ := by
  exact inv_pos.mpr (pow_pos hB m)

theorem dimensionV_pos (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    0 < (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) := by
  have hK : 0 < (⌊C ^ m⌋₊ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m))
  exact mul_pos (mul_pos (mul_pos (by norm_num) hK) (pow_pos htheta m))
    (dimensionW_pos B hB m)

theorem dimension_volume (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) * ((B ^ m)⁻¹ / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹)) *
      theta ^ m = 1 / 2 := by
  have hK : (⌊C ^ m⌋₊ : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hw : (B ^ m)⁻¹ ≠ 0 := ne_of_gt (dimensionW_pos B hB m)
  field_simp

theorem dimensionK_div_W_le (B C : ℝ) (hB : 0 < B) (hC : 0 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ ≤ (C * B) ^ m := by
  rw [div_inv_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos hB m).le

theorem dimensionV_geometric_lower (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (C * theta / B) ^ m ≤ (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) := by
  have hfloor : C ^ m < (⌊C ^ m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : C ^ m ≤ 2 * (⌊C ^ m⌋₊ : ℝ) := by linarith
  rw [div_pow, mul_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (pow_pos htheta m).le)
    (inv_pos.mpr (pow_pos hB m)).le

theorem dimension_volume_lt_one (theta C : ℝ) (htheta : 0 < theta)
    (hC : 0 ≤ C) (hsmall : C * theta < 1) (m : ℕ) (hm : 1 ≤ m) :
    (⌊C ^ m⌋₊ : ℝ) * theta ^ m < 1 := by
  calc
    (⌊C ^ m⌋₊ : ℝ) * theta ^ m ≤ C ^ m * theta ^ m :=
      mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos htheta m).le
    _ = (C * theta) ^ m := (mul_pow _ _ _).symm
    _ < 1 := pow_lt_one₀ (mul_nonneg hC htheta.le) hsmall (by omega)

theorem dimension_error_le (theta B C a b : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ ≤
      (a * (m : ℝ) + b) / (C * theta / B) ^ m + 100 * (C * B) ^ m := by
  have hr : 0 < (C * theta / B) ^ m := by
    have hCp : 0 < C := by
      by_contra hn
      have hz : C = 0 := le_antisymm (le_of_not_gt hn) hC
      subst C
      rcases m with _ | m <;> norm_num at hlarge
    positivity
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) hr
      (dimensionV_geometric_lower theta B C htheta hB m hlarge)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dimensionK_div_W_le B C hB hC m) (by norm_num)

theorem dimension_collision_identity (theta A B C eta : ℝ)
    (htheta : 0 < theta) (hA : 0 < A) (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    eta ^ 2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m /
        (((m : ℝ) + 1) * (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) * A ^ m) =
      eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have hK : (⌊C ^ m⌋₊ : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hA' : A ^ m ≠ 0 := ne_of_gt (pow_pos hA m)
  have hB' : B ^ m ≠ 0 := ne_of_gt (pow_pos hB m)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow]
  field_simp

theorem tendsto_dimension_error_majorant (theta B C a b : ℝ)
    (hB : 0 < B) (hC : 0 < C) (hsmall : C * B < 1)
    (hlarge : 1 < C * theta / B) :
    Tendsto (fun m : ℕ => (a * (m : ℝ) + b) / (C * theta / B) ^ m +
      100 * (C * B) ^ m) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hlarge
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hlarge
  have hlin : Tendsto (fun m : ℕ => (a * (m : ℝ) + b) /
      (C * theta / B) ^ m) atTop (𝓝 0) := by
    convert (h₁.const_mul a).add (h₀.const_mul b) using 1
    · ext m
      simp only [pow_one, pow_zero]
      ring
    · simp
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos hC hB).le hsmall
  simpa only [mul_zero, add_zero] using hlin.add (hgeom.const_mul 100)

theorem tendsto_dimension_collision (A B eta : ℝ)
    (hratio : 1 < B / A) (heta : 0 < eta) :
    Tendsto (fun m : ℕ => eta ^ 2 * (B / A) ^ m /
      (2 * ((m : ℝ) + 1))) atTop atTop := by
  have h := (tendsto_pow_div_nat_add_one hratio).const_mul_atTop
    (show 0 < eta ^ 2 / 2 by positivity)
  convert h using 1
  ext m
  rw [mul_div_mul_comm]

theorem exists_dimension_margin (theta A B C eta a b epsilon target : ℝ)
    (htheta : 0 < theta) (hB : 0 < B) (hC : 1 < C)
    (hsmall : C * B < 1) (hlarge : 1 < C * theta / B)
    (hratio : 1 < B / A) (heta : 0 < eta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, 1 ≤ m ∧
      (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have herrors := (tendsto_dimension_error_majorant theta B C a b hB
    (zero_lt_one.trans hC) hsmall hlarge).eventually (gt_mem_nhds hepsilon)
  have hcollision := (tendsto_dimension_collision A B eta hratio heta).eventually
    (eventually_gt_atTop target)
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hgood : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
    filter_upwards [herrors, hcollision, hfloor, eventually_ge_atTop 1]
      with m herror hcollision hfloor hm
    exact ⟨hm, (dimension_error_le theta B C a b htheta hB
      (zero_lt_one.trans hC).le ha hb m hfloor).trans_lt herror, hcollision⟩
  exact hgood.exists

end PiExponent

end

end OAI

namespace OAI.PiExponent

theorem exists_initial_scale (nu theta epsilon : ℝ) (_htheta : 0 < theta)
    (hepsilon : 0 < epsilon) :
    ∃ F0 : ℝ, 0 < F0 ∧ 2 / theta < F0 ∧ nu / F0 < epsilon / 3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (2 / theta) (3 * nu / epsilon)))
  have hF : 1 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hthetaF : 2 / theta < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hnuF : 3 * nu / epsilon < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  refine ⟨N, by linarith, hthetaF, ?_⟩
  apply (div_lt_iff₀ (show (0 : ℝ) < N by linarith)).2
  have := (div_lt_iff₀ hepsilon).mp hnuF
  nlinarith

end OAI.PiExponent


open OAI.PiExponent in
theorem params :
  ∀ ν : ℝ, 2 < ν → ∃ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1 := by
  intro nu hnu
  obtain ⟨tQ, AQ, BQ, CQ, htheta, hthetaA, hAB, hB1, hgap0, hC1, hBinv, hBC, hCtheta⟩ :=
    exists_rational_parameters nu hnu
  obtain ⟨etaR, heta, heta1, hgapeta⟩ := exists_eta_preserving_exponent_gap
    nu tQ AQ hnu (lt_trans htheta hthetaA) hgap0
  have A_pos : 0 < (AQ : ℝ) := lt_trans htheta hthetaA
  have B_pos : 0 < (BQ : ℝ) := lt_trans A_pos hAB
  have C_pos : 0 < (CQ : ℝ) := lt_trans zero_lt_one hC1
  have A_lt_one : (AQ : ℝ) < 1 := lt_trans hAB hB1
  have theta_lt_one : (tQ : ℝ) < 1 := lt_trans hthetaA A_lt_one
  have CB_lt_one : (CQ : ℝ) * BQ < 1 := by
    have h := (lt_div_iff₀ C_pos).mp hBinv
    simpa only [mul_comm] using h
  have one_lt_C_theta_div_B : 1 < (CQ : ℝ) * tQ / BQ := by
    apply (lt_div_iff₀ B_pos).2
    simpa using hBC
  have one_lt_B_div_A : 1 < (BQ : ℝ) / AQ := by
    apply (lt_div_iff₀ A_pos).2
    simpa using hAB
  let gap : ℝ := nu * ((AQ : ℝ) * (1 - etaR) - tQ) - (1 - tQ)
  have hgap : 0 < gap := hgapeta
  let eps : ℝ := min (gap / 2) (1 / 2)
  have epsPos : 0 < eps := lt_min (by positivity) (by norm_num)
  have epsGap : eps < gap := (min_le_left _ _).trans_lt (by linarith)
  have epsHalf : eps ≤ 1 / 2 := min_le_right _ _
  obtain ⟨F, Fpos, Ftheta, Fmargin⟩ := exists_initial_scale nu tQ eps htheta epsPos
  let lambda := Real.log 4 + 4
  let coeff := Real.log 2 / 4
  have lambdaPos : 0 < lambda := by dsimp [lambda]; positivity
  have coeffPos : 0 < coeff := by dsimp [coeff]; positivity
  obtain ⟨m, hm, dim, coll⟩ := exists_dimension_margin
    tQ AQ BQ CQ etaR (lambda * F) (2 * Real.log 2)
    (eps / 3) (2 / coeff) htheta B_pos hC1
    CB_lt_one one_lt_C_theta_div_B one_lt_B_div_A heta
    (mul_pos lambdaPos Fpos).le (by positivity) (by positivity)
  let K := ⌊(CQ : ℝ) ^ m⌋₊
  have centers : (K : ℝ) * (tQ : ℝ) ^ m < 1 :=
    dimension_volume_lt_one tQ CQ htheta C_pos.le hCtheta m hm
  obtain ⟨sig, sigPos, sigVol, sigK, sigTheta⟩ :=
    exists_small_rational_sigma m (1 / 2) ((K : ℝ) * (tQ : ℝ) ^ m)
      tQ (by norm_num) centers theta_lt_one
  have collision : 2 < coeff *
      (etaR ^ 2 * (K : ℝ) * (tQ : ℝ) ^ m /
        (((m : ℝ) + 1) * (2 * (⌊(CQ : ℝ) ^ m⌋₊ : ℝ) * (tQ : ℝ) ^ m * ((BQ : ℝ) ^ m)⁻¹) * (AQ : ℝ) ^ m)) := by
    dsimp only [K]
    rw [dimension_collision_identity tQ AQ BQ CQ etaR
      htheta A_pos B_pos hC1.le]
    exact (div_lt_iff₀ coeffPos).mp coll |>.trans_eq (mul_comm _ _)
  exact ⟨tQ, AQ, BQ, CQ, sig, etaR, eps, F, m,
    htheta, hthetaA, hAB, hB1, hC1, hBinv,
    hBC, hCtheta, heta, heta1, epsPos, epsHalf,
    epsGap, Ftheta, Fmargin, hm, dim, collision, sigPos, sigVol, sigK, sigTheta⟩


theorem select :
  ∀ ν : ℝ, 0 < ν →
    (∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)) →
    ∀ (m : ℕ) (X D : ℝ), ∃ (p : ℕ → ℤ) (q : ℕ → ℕ), ∀ n < m,
      let w := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      2 ≤ q n ∧ p n ≠ 0 ∧
        |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-ν) ∧
        X < w n ∧ D * ((List.range n).reverse.map w).prod < w n := by
  intro ν hν happ m X D
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨p, q, hpq⟩ := ih
    set P : ℝ := D * ((List.range m).reverse.map (fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ))).prod with hP
    set M : ℝ := max X P + 1 with hM
    obtain ⟨p', q', hQ, happr⟩ := happ (⌈Real.exp M⌉₊ + 2)
    have hq2 : 2 ≤ q' := by omega
    have hq'pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have hlog : M < (Nat.ceil (Real.log q') : ℝ) := by
      have h1 : Real.exp M < (q' : ℝ) := by
        have := Nat.le_ceil (Real.exp M)
        have h2 : ((⌈Real.exp M⌉₊ + 2 : ℕ) : ℝ) ≤ q' := by exact_mod_cast hQ
        push_cast at h2
        linarith
      have h3 : M < Real.log q' := by
        rw [Real.lt_log_iff_exp_lt hq'pos]; exact h1
      exact lt_of_lt_of_le h3 (Nat.le_ceil _)
    have hp' : p' ≠ 0 := by
      rintro rfl
      have hle : (q' : ℝ) ^ (-ν) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ q')) (by linarith)
      simp at happr
      have := Real.pi_gt_three
      rw [abs_of_pos Real.pi_pos] at happr
      linarith
    refine ⟨Function.update p m p', Function.update q m q', ?_⟩
    intro n hn
    have hprod : ∀ k ≤ m, ((List.range k).reverse.map
        (fun i : ℕ => (Nat.ceil (Real.log ((Function.update q m q' i : ℕ) : ℝ)) : ℝ))).prod =
        ((List.range k).reverse.map (fun i : ℕ => (Nat.ceil (Real.log (q i : ℝ)) : ℝ))).prod := by
      intro k hk
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_reverse, List.mem_range] at hi
      rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · have := hpq n hlt
      simp only [] at this ⊢
      rw [hprod n hlt.le, Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
      exact this
    · simp only []
      rw [hprod n le_rfl, Function.update_self, Function.update_self]
      refine ⟨hq2, hp', happr, ?_, ?_⟩
      · have := le_max_left X P; linarith
      · have := le_max_right X P; rw [← hP]; linarith


theorem excl (hfull : H1) (hloss : H2) :
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∃ i < m, (q i : ℝ) ^ (-ν) < |Real.pi - (p i : ℝ) / q i| := by
  revert hfull hloss
  intro hfull hloss ν hν θ A B C σ η ε F m
  dsimp only
  intro hpar p q hblock
  by_contra h
  push Not at h
  obtain ⟨L, hL⟩ := hloss ν hν θ A B C σ η ε F m hpar p q hblock h
  obtain ⟨H, hHL, hH⟩ := hfull ν hν θ A B C σ η ε F m hpar p q hblock L
  exact hL H hHL hH

theorem pi_exp (hexcl :
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∃ i < m, (q i : ℝ) ^ (-ν) < |Real.pi - (p i : ℝ) / q i|) :
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
    ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
  revert hexcl
  have hpar := params
  have hselect := select
  revert hpar hselect
  intro hpar hselect hexcl
  intro ν hν
  by_contra h
  push Not at h
  have hbad (Q : ℕ) : ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) := by
    obtain ⟨p, q, hq, he⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, le_trans (le_max_left _ _) hq, he.le⟩
  obtain ⟨θ, A, B, C, σ, η, ε, F, m, hm⟩ := hpar ν hν
  have noBlock := hexcl ν hν θ A B C σ η ε F m hm
  let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
  let w : ℝ := ((B : ℝ) ^ m)⁻¹
  let v : ℝ := 2 * K * (θ : ℝ)^m * w
  let S : ℝ := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
  let X : ℝ := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
  let D : ℝ := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
    (max 1 (max v (1 / θ) / min w 1))^(m+1)
  obtain ⟨p, q, hq⟩ := hselect ν (by linarith) hbad m X D
  obtain ⟨i, hi, hlarge⟩ := noBlock p q (fun i hi => by
    obtain ⟨hden, hnum, _, hx, hd⟩ := hq i hi
    exact ⟨hden, hnum, hx, hd⟩)
  exact (not_lt_of_ge (hq i hi).2.2.1) hlarge

namespace OMA.FCH

lemma sep (α c ν : ℝ)
    (h : ∀ q : ℕ, 0 < q → c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|)
    (q1 q2 : ℕ) (hlt : q1 < q2) :
    c * ((q2 - q1 : ℕ) : ℝ) ^ (1 - ν) ≤
      |((q2 : ℝ) * α - (round ((q2 : ℝ) * α) : ℝ)) - ((q1 : ℝ) * α - (round ((q1 : ℝ) * α) : ℝ))| := by
  refine (h (q2 - q1) (by omega)).trans ?_
  rw [Nat.cast_sub hlt.le]
  refine (round_le (((q2 : ℝ) - q1) * α) (round ((q2 : ℝ) * α) - round ((q1 : ℝ) * α))).trans ?_
  apply le_of_eq
  congr 1
  push_cast
  ring

lemma blk (c ν : ℝ) (hc : 0 < c) (hν : 1 < ν) (j m : ℕ) (hm : 0 < m) (hmj : m ≤ 2 ^ (j + 1)) :
    c * ((2 : ℝ) ^ (1 - ν)) ^ (j + 1) ≤ c * (m : ℝ) ^ (1 - ν) := by
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.rpow_pow_comm (by norm_num)]
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmj) (by linarith)

lemma floor_close (a b δ : ℝ) (hδ : 0 < δ) (h : ⌊a / δ⌋ = ⌊b / δ⌋) : |b - a| < δ := by
  have h1 := Int.floor_le (a / δ)
  have h2 := Int.lt_floor_add_one (a / δ)
  have h3 := Int.floor_le (b / δ)
  have h4 := Int.lt_floor_add_one (b / δ)
  rw [h] at h1 h2
  have h5 : |b / δ - a / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5

lemma floor_bound (t δ : ℝ) (hδ : 0 < δ) (ht : δ ≤ |t|) :
    (⌊t / δ⌋ : ℝ) ≠ 0 ∧ δ * |(⌊t / δ⌋ : ℝ)| ≤ 2 * |t| := by
  have h1 := Int.floor_le (t / δ)
  have h2 := Int.lt_floor_add_one (t / δ)
  have hq : 1 ≤ |t| / δ := by rwa [le_div_iff₀ hδ, one_mul]
  have habs : |t / δ| = |t| / δ := by rw [abs_div, abs_of_pos hδ]
  have hle : t / δ ≤ |t| / δ := habs ▸ le_abs_self _
  have hge : -(|t| / δ) ≤ t / δ := habs ▸ neg_abs_le _
  constructor
  · intro h0
    rw [h0] at h1 h2
    have : |t / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  · have hk : |(⌊t / δ⌋ : ℝ)| ≤ 2 * (|t| / δ) := by
      rw [abs_le]; constructor <;> linarith
    calc δ * |(⌊t / δ⌋ : ℝ)| ≤ δ * (2 * (|t| / δ)) := mul_le_mul_of_nonneg_left hk hδ.le
      _ = 2 * |t| := by field_simp

end OMA.FCH


open OMA.FCH in
theorem dyadic :
  ∀ α c ν : ℝ, 0 < c → 1 < ν → ν < 5 / 2 →
    (∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|) →
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 3 * |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| ^ 2)) := by
  intro α c ν hc hν1 hν2 h
  set r : ℝ := (2 : ℝ) ^ (1 - ν) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  set δ : ℕ → ℝ := fun j => c * r ^ (j + 1) with hδdef
  have hδ : ∀ j, 0 < δ j := fun j => mul_pos hc (pow_pos hr0 _)
  set T : ℕ → ℝ := fun q => (q : ℝ) * α - (round ((q : ℝ) * α) : ℝ) with hT
  set J : ℕ → ℕ := fun n => Nat.log 2 (n + 1) with hJ
  set key : ℕ → ℕ × ℤ := fun n => (J n, ⌊T (n + 1) / δ (J n)⌋) with hkey
  set a : ℕ → ℝ := fun j => 4 / ((2 : ℝ) ^ (3 * j) * (δ j) ^ 2) with ha
  set b : ℤ → ℝ := fun k => 1 / (k : ℝ) ^ 2 with hb
  have hJ1 : ∀ n, 2 ^ (J n) ≤ n + 1 := fun n => Nat.pow_log_le_self 2 (by omega)
  have hJ2 : ∀ n, n + 1 < 2 ^ (J n + 1) := fun n => Nat.lt_pow_succ_log_self (by norm_num) _
  have hlow : ∀ j m : ℕ, 0 < m → m ≤ 2 ^ (j + 1) → δ j ≤ c * (m : ℝ) ^ (1 - ν) :=
    fun j m hm hmj => blk c ν hc hν1 j m hm hmj
  have hTlow : ∀ n, δ (J n) ≤ |T (n + 1)| := fun n =>
    (hlow _ _ (by omega) (hJ2 n).le).trans (h (n + 1) (by omega))
  -- the key map is injective
  have hinj : Function.Injective key := by
    have one : ∀ n1 n2 : ℕ, n1 < n2 → key n1 = key n2 → False := by
      intro n1 n2 hlt hk
      simp only [hkey, Prod.mk.injEq] at hk
      obtain ⟨hj, hfl⟩ := hk
      rw [hj] at hfl
      have hc1 := floor_close _ _ _ (hδ (J n2)) hfl
      have hs := sep α c ν h (n1 + 1) (n2 + 1) (by omega)
      have hd : δ (J n2) ≤ c * (((n2 + 1) - (n1 + 1) : ℕ) : ℝ) ^ (1 - ν) :=
        hlow _ _ (by omega) (by have := hJ2 n2; omega)
      have : δ (J n2) ≤ |T (n2 + 1) - T (n1 + 1)| := hd.trans hs
      linarith
    intro n1 n2 hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact one n1 n2 hlt hk
    · exact one n2 n1 hlt hk.symm
  -- termwise bound
  have hbound : ∀ n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) ^ 3 * |((n + 1 : ℕ) : ℝ) * α - (round (((n + 1 : ℕ) : ℝ) * α) : ℝ)| ^ 2)
      ≤ (fun p : ℕ × ℤ => a p.1 * b p.2) (key n) := by
    intro n
    obtain ⟨hk0, hk⟩ := floor_bound (T (n + 1)) (δ (J n)) (hδ _) (hTlow n)
    simp only [hkey, ha, hb]
    set k : ℝ := (⌊T (n + 1) / δ (J n)⌋ : ℝ) with hkdef
    set t : ℝ := T (n + 1) with htdef
    have ht0 : 0 < |t| := lt_of_lt_of_le (hδ _) (hTlow n)
    have hk2 : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk0))
    have hq3 : (2 : ℝ) ^ (3 * J n) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
      rw [pow_mul']
      have : ((2 : ℝ) ^ (J n)) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hJ1 n
      exact pow_le_pow_left₀ (by positivity) this 3
    have hdk : (δ (J n)) ^ 2 * k ^ 2 ≤ 4 * |t| ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hk
      nlinarith [abs_mul_abs_self k, abs_mul_abs_self t, sq_abs k, sq_abs t]
    change 1 / (((n + 1 : ℕ) : ℝ) ^ 3 * |t| ^ 2) ≤ 4 / ((2 : ℝ) ^ (3 * J n) * δ (J n) ^ 2) * (1 / k ^ 2)
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hδ2 : 0 < δ (J n) ^ 2 := by have := hδ (J n); positivity
    calc 1 * ((2 : ℝ) ^ (3 * J n) * δ (J n) ^ 2 * k ^ 2)
        = (2 : ℝ) ^ (3 * J n) * (δ (J n) ^ 2 * k ^ 2) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (4 * |t| ^ 2) :=
          mul_le_mul hq3 hdk (by positivity) (by positivity)
      _ = 4 * (((n + 1 : ℕ) : ℝ) ^ 3 * |t| ^ 2) := by ring
  -- summability of the majorant
  have h8 : 1 < 8 * r ^ 2 := by
    have e : 8 * r ^ 2 = (2 : ℝ) ^ ((3 : ℝ) + (1 - ν) * 2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), hr]
      norm_num
    rw [e]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hasum : Summable a := by
    have e : a = fun j => (4 / (c ^ 2 * r ^ 2)) * ((8 * r ^ 2)⁻¹) ^ j := by
      funext j
      simp only [ha, hδdef]
      rw [pow_mul, inv_pow]
      field_simp
      ring
    rw [e]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h8)).mul_left _
  have hbsum : Summable b := by
    simpa [hb] using (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  have hgsum : Summable (fun p : ℕ × ℤ => a p.1 * b p.2) :=
    hasum.mul_of_nonneg hbsum (fun j => by simp only [ha]; have := hδ j; positivity)
      (fun k => by simp only [hb]; positivity)
  have hF : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 3 *
      |((n + 1 : ℕ) : ℝ) * α - (round (((n + 1 : ℕ) : ℝ) * α) : ℝ)| ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hbound (hgsum.comp_injective hinj)
  exact (summable_nat_add_iff 1).mp hF

theorem dist_mul_pos {α : ℝ} (hα : Irrational α) {q : ℕ}
    (hq : 0 < q) : 0 < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  exact abs_pos.mpr (sub_ne_zero.mpr ((hα.natCast_mul hq.ne').ne_int _))

theorem finite_relative_lower_bound (f g : ℕ → ℝ)
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n < N, c * g n ≤ f n := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | succ N ih =>
    rcases ih with ⟨c, hc, hc1, hbound⟩
    refine ⟨min c (f N / g N), lt_min hc (div_pos (hf N) (hg N)),
      (min_le_left _ _).trans hc1, ?_⟩
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg n).le).trans (hbound n hn)
    · exact (le_div_iff₀ (hg n)).mp (min_le_right _ _)

theorem uniform_relative_lower_bound (f g : ℕ → ℝ)
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n)
    (htail : ∃ N : ℕ, ∀ n, N ≤ n → g n ≤ f n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n, c * g n ≤ f n := by
  rcases htail with ⟨N, hN⟩
  rcases finite_relative_lower_bound f g hf hg N with ⟨c, hc, hc1, hbound⟩
  refine ⟨c, hc, hc1, fun n => ?_⟩
  by_cases hn : n < N
  · exact hbound n hn
  · exact (mul_le_of_le_one_left (hg n).le hc1).trans (hN n (Nat.le_of_not_gt hn))

theorem dist_lower_bound {α ν : ℝ} {q : ℕ} (hq : 0 < q)
    (h : ∀ p : ℤ, (q : ℝ) ^ (-ν) ≤ |α - p / (q : ℝ)|) :
    (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := mul_le_mul_of_nonneg_left (h (round ((q : ℝ) * α))) hqR.le
  have heq : (q : ℝ) * |α - (round ((q : ℝ) * α) : ℝ) / q| =
      |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
    calc
      _ = |(q : ℝ) * (α - (round ((q : ℝ) * α) : ℝ) / q)| := by
        rw [abs_mul, abs_of_pos hqR]
      _ = _ := by
        congr 1
        field_simp
  rw [heq] at hh
  simpa only [sub_eq_add_neg, Real.rpow_add hqR, Real.rpow_one] using hh

theorem uniform_dist_lower_bound {α ν : ℝ} (hα : Irrational α)
    (h : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 0 < q →
      ∀ p : ℤ, (q : ℝ) ^ (-ν) ≤ |α - p / (q : ℝ)|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  let f : ℕ → ℝ := fun n =>
    |((n + 1 : ℕ) : ℝ) * α - (round (((n + 1 : ℕ) : ℝ) * α) : ℝ)|
  let g : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (1 - ν)
  have hf : ∀ n, 0 < f n := fun n => dist_mul_pos hα (Nat.succ_pos n)
  have hg : ∀ n, 0 < g n := fun n => Real.rpow_pos_of_pos (by positivity) _
  have htail : ∃ N : ℕ, ∀ n, N ≤ n → g n ≤ f n := by
    rcases h with ⟨Q, hQ⟩
    exact ⟨Q, fun n hn => dist_lower_bound (Nat.succ_pos n)
      (hQ (n + 1) (Nat.le_trans hn (Nat.le_succ n)) (Nat.succ_pos n))⟩
  rcases uniform_relative_lower_bound f g hf hg htail with ⟨c, hc, hc1, hbound⟩
  refine ⟨c, hc, hc1, ?_⟩
  rintro (_ | q) hq
  · exact False.elim (Nat.not_lt_zero _ hq)
  · exact hbound q

theorem round_div_pi_nonneg (n : ℕ) : 0 ≤ round ((n : ℝ) / Real.pi) := by
  have h := sub_half_lt_round ((n : ℝ) / Real.pi)
  have hn : (0 : ℝ) ≤ (n : ℝ) / Real.pi := by positivity
  have hh : (-1 : ℝ) < (round ((n : ℝ) / Real.pi) : ℝ) := by linarith
  have : (-1 : ℤ) < round ((n : ℝ) / Real.pi) := by exact_mod_cast hh
  omega

theorem grp_cast (n : ℕ) :
    (((round ((n : ℝ) / Real.pi)).toNat : ℕ) : ℝ) = round ((n : ℝ) / Real.pi) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (round_div_pi_nonneg n)]

theorem grp_distance (n : ℕ) :
    |(n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi| ≤ Real.pi / 2 := by
  have hh := mul_le_mul_of_nonneg_right (abs_sub_round ((n : ℝ) / Real.pi)) Real.pi_pos.le
  rw [grp_cast]
  calc
    |(n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi| =
        |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)| * Real.pi := by
      calc
        _ = |((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)) * Real.pi| := by
          congr 1
          field_simp
        _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ Real.pi / 2 := by linarith

theorem grp_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (round ((n : ℝ) / Real.pi)).toNat := by
  have hh := grp_distance n
  have hlow := (abs_le.mp hh).2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra h
  have hz : (round ((n : ℝ) / Real.pi)).toNat = 0 := Nat.eq_zero_of_not_pos h
  rw [hz] at hlow
  norm_num at hlow
  linarith [Real.pi_lt_four]

theorem grp_lower {n : ℕ} (hn : 2 ≤ n) :
    Real.pi * ((round ((n : ℝ) / Real.pi)).toNat : ℝ) / 2 ≤ n := by
  have hh := (abs_le.mp (grp_distance n)).1
  have hq : (1 : ℝ) ≤ ((round ((n : ℝ) / Real.pi)).toNat : ℝ) := by
    exact_mod_cast grp_pos hn
  nlinarith [Real.pi_pos]

theorem abs_sin_lower_dist (n : ℕ) :
    (2 / Real.pi) * |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
      (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ≤
      |Real.sin n| := by
  have hs := Real.mul_abs_le_abs_sin (grp_distance n)
  have hd := round_le (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) (n : ℤ)
  have heq : |Real.sin ((n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi)| =
      |Real.sin n| := by
    rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow]
    norm_num
  rw [heq] at hs
  have : |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
      (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ≤
      |(n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi| := by
    simpa only [Int.cast_natCast, abs_sub_comm] using hd
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans hs

theorem grp_residue_injective : Function.Injective
    (fun n : ℕ => ((round ((n : ℝ) / Real.pi)).toNat,
      (⟨n % 4, Nat.mod_lt n (by norm_num)⟩ : Fin 4))) := by
  intro a b hab
  have hg : (round ((a : ℝ) / Real.pi)).toNat = (round ((b : ℝ) / Real.pi)).toNat :=
    congrArg Prod.fst hab
  have hm : a % 4 = b % 4 := congrArg (fun x : ℕ × Fin 4 => (x.2 : ℕ)) hab
  have ha := abs_le.mp (grp_distance a)
  have hb := abs_le.mp (grp_distance b)
  rw [hg] at ha
  have habR : (a : ℝ) - b < 4 := by linarith [Real.pi_lt_four]
  have hbaR : (b : ℝ) - a < 4 := by linarith [Real.pi_lt_four]
  have habN : a < b + 4 := by exact_mod_cast (show (a : ℝ) < b + 4 by linarith)
  have hbaN : b < a + 4 := by exact_mod_cast (show (b : ℝ) < a + 4 by linarith)
  omega

theorem flint_term_le_dist_term {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) ≤
      4 / (((round ((n : ℝ) / Real.pi)).toNat : ℝ) ^ 3 *
        |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
          (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ^ 2) := by
  set m : ℕ := (round ((n : ℝ) / Real.pi)).toNat with hmdef
  set D : ℝ := |(m : ℝ) * Real.pi - (round ((m : ℝ) * Real.pi) : ℝ)| with hDdef
  have hqN : 0 < m := grp_pos hn
  have hq : (0 : ℝ) < m := by exact_mod_cast hqN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < D := dist_mul_pos irrational_pi hqN
  have hlow : (2 / Real.pi) * D ≤ |Real.sin n| := abs_sin_lower_dist n
  have h2 : D ≤ 2 * |Real.sin n| := by
    have hp : 0 < Real.pi := Real.pi_pos
    have hm := (div_le_iff₀ hp).mp (show 2 * D / Real.pi ≤ |Real.sin n| by
      simpa only [div_mul_eq_mul_div] using hlow)
    nlinarith [Real.pi_lt_four]
  have hs : 0 < Real.sin n ^ 2 := by
    have : Real.sin n ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero, mul_zero] at h2
      linarith
    exact sq_pos_of_ne_zero this
  have hqle : (m : ℝ) ≤ n := by
    have h := grp_lower hn
    nlinarith [Real.pi_gt_three]
  have hcube := pow_le_pow_left₀ hq.le hqle 3
  have hd2 : D ^ 2 ≤ 4 * Real.sin n ^ 2 := by
    nlinarith [sq_abs (Real.sin n), sq_nonneg (2 * |Real.sin n| - D)]
  have hp : (m : ℝ) ^ 3 * D ^ 2 ≤ 4 * ((n : ℝ) ^ 3 * Real.sin n ^ 2) := by
    calc
      _ ≤ (m : ℝ) ^ 3 * (4 * Real.sin n ^ 2) :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ ≤ (n : ℝ) ^ 3 * (4 * Real.sin n ^ 2) :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = _ := by ring
  exact (div_le_div_iff₀ (mul_pos (pow_pos hnR 3) hs)
    (mul_pos (pow_pos hq 3) (sq_pos_of_pos hd))).mpr (by simpa using hp)

theorem summable_grp_comp {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : Summable f) :
    Summable (fun n : ℕ => f (round ((n : ℝ) / Real.pi)).toNat) := by
  have hp : Summable (fun p : ℕ × Fin 4 => f p.1) := by
    apply (summable_prod_of_nonneg (fun p => hf0 p.1)).mpr
    constructor
    · intro n
      exact Summable.of_finite
    · simpa using hf.mul_left 4
  exact hp.comp_injective grp_residue_injective

theorem flint_of_dist_summable
    (h : Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 3 * |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| ^ 2))) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) := by
  have hh : Summable (fun q : ℕ =>
      4 / ((q : ℝ) ^ 3 * |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| ^ 2)) := by
    simpa only [mul_one_div] using h.mul_left 4
  have hcomp := summable_grp_comp (fun q => by positivity) hh
  have htail := (summable_nat_add_iff 2).mpr hcomp
  apply (summable_nat_add_iff 2).mp
  exact Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => flint_term_le_dist_term (show 2 ≤ n + 2 by omega)) htail

theorem flint_of_H1_H2 (h1 :
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
    ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    (h2 :
  ∀ α c ν : ℝ, 0 < c → 1 < ν → ν < 5 / 2 →
    (∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|) →
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 3 * |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| ^ 2))) :
    Summable (fun n : ℕ => 1 / ((((n + 1) : ℝ)^3) * (Real.sin (n + 1)^2))) := by
  have hν : (2 : ℝ) < 9 / 4 := by norm_num
  obtain ⟨Q, _, hbound⟩ := h1 (9 / 4) hν
  obtain ⟨c, hc, _, hlow⟩ :=
    uniform_dist_lower_bound (ν := 9 / 4) irrational_pi ⟨Q, fun q hq _ p => hbound p q hq⟩
  have hd := h2 Real.pi c (9 / 4) hc (by norm_num) (by norm_num) hlow
  have hf := flint_of_dist_summable hd
  have := (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) 1).mpr hf
  simpa only [Nat.cast_add, Nat.cast_one] using this

theorem sin_natCast_ne_zero {m : ℕ} (hm : 0 < m) : Real.sin (m : ℝ) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    exact (Nat.cast_ne_zero.mpr hm.ne') hk.symm
  · exact (irrational_pi.intCast_mul hk0).ne_int (m : ℤ) (by simpa using hk)

theorem cookson_term_le (x : ℝ) (hx : 0 < x) (hs : Real.sin (2 * x) ≠ 0) :
    1 / (x ^ 3 * Real.cos x ^ 2) ≤ 32 * (1 / ((2 * x) ^ 3 * Real.sin (2 * x) ^ 2)) := by
  by_cases hc : Real.cos x = 0
  · rw [hc]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero]
    positivity
  · have hsin2 : Real.sin (2 * x) ^ 2 ≤ 4 * Real.cos x ^ 2 := by
      rw [Real.sin_two_mul]
      nlinarith [Real.sin_sq_le_one x, sq_nonneg (Real.cos x)]
    have hpos : 0 < (2 * x) ^ 3 * Real.sin (2 * x) ^ 2 := by positivity
    have hpos' : 0 < x ^ 3 * Real.cos x ^ 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos' hpos]
    have hx3 : 0 < x ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsin2 hx3.le]

theorem cookson_of_flint
    (h : Summable (fun n : ℕ => 1 / ((((n + 1) : ℝ)^3) * (Real.sin (n + 1)^2)))) :
    Summable (fun n : ℕ => 1 / ((((n + 1) : ℝ)^3) * (Real.cos (n + 1)^2))) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro a b hab
    simp only at hab
    omega
  have hsub := (h.comp_injective hinj).mul_left 32
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsub
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : Real.sin (2 * ((n : ℝ) + 1)) ≠ 0 := by
    have := sin_natCast_ne_zero (m := 2 * n + 2) (by omega)
    push_cast at this
    convert this using 2
    ring
  have key := cookson_term_le ((n : ℝ) + 1) hx hs
  simp only [Function.comp_apply]
  push_cast
  have e : (2 * (n : ℝ) + 1 + 1) = 2 * ((n : ℝ) + 1) := by ring
  rw [e]
  exact key

theorem main : H1 → H2 → type_of% @FlintCooksonHills.cookson_hills_series_converges := by
  intro h1 h2
  exact cookson_of_flint (flint_of_H1_H2 (pi_exp (excl h1 h2)) dyadic)

end OMA.R_FlintCooksonHills_cookson_hills_series_converges_R2
