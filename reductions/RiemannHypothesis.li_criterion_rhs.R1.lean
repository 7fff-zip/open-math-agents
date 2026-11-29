import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

-- Reduction RiemannHypothesis.li_criterion_rhs.R1 of RiemannHypothesis.li_criterion_rhs
-- Credit: @Narden91

/-!
# Critical-line unit-circle reduction for `RiemannHypothesis.li_criterion_rhs`

Reduces `RiemannHypothesis.li_criterion_rhs` (`0 < lambda n` for every `n > 0`) to three
standard, mutually independent theorems:
1. `H1`: the Riemann Hypothesis on `nontrivialPosZeros` (`∀ ρ ∈ nontrivialPosZeros, ρ.re = 1 / 2`).
2. `H2`: Hardy's theorem (1914) that `nontrivialPosZeros` is infinite.
3. `H3`: Hadamard's absolute convergence bound `Summable (fun ρ : nontrivialPosZeros => ‖ρ.1‖⁻¹ ^ 2)`.

In `main`, we unconditionally prove:
- `norm_one_sub_inv_eq_one`: every critical-line zero `ρ` (`ρ.re = 1 / 2`) maps to the unit
  circle `‖1 - 1 / ρ‖ = 1` under the Cayley–Li transform `ρ ↦ 1 - 1 / ρ`.
- `two_mul_one_sub_re_eq_norm_sq`: for any `w : ℂ` with `‖w‖ = 1`, `2 * (1 - w).re = ‖1 - w‖ ^ 2 ≥ 0`.
- `norm_one_sub_pow_le`: `‖1 - (1 - 1 / ρ) ^ n‖ ≤ n * ‖ρ‖⁻¹`, giving the uniform majorant
  `0 ≤ 2 * (1 - (1 - 1 / ρ) ^ n).re ≤ n ^ 2 * ‖ρ‖⁻¹ ^ 2` and hence `Summable` from `H3`.
- `finite_pow_eq_one`: for any `n > 0`, at most finitely many nonzero `ρ : ℂ` satisfy
  `(1 - 1 / ρ) ^ n = 1` (injectivity of `ρ ↦ 1 - 1 / ρ` + finiteness of roots of `X ^ n - 1`).
- Combining `H2` and `finite_pow_eq_one` yields a strictly positive term in the nonnegative
  summable series defining `lambda n`, proving `0 < lambda n`.
-/

namespace OMA.R_RiemannHypothesis_li_criterion_rhs_R1

private lemma norm_one_sub_inv_eq_one {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖(1 : ℂ) - 1 / ρ‖ = 1 := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    norm_num at hre
  have hdiv : (1 : ℂ) - 1 / ρ = (ρ - 1) / ρ := by
    field_simp [hρ0]
  have hns : Complex.normSq ((1 : ℂ) - 1 / ρ) = 1 := by
    rw [hdiv, map_div₀, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre]
    have hden : (1 / 2 : ℝ) * (1 / 2) + ρ.im * ρ.im ≠ 0 := by nlinarith [mul_self_nonneg ρ.im]
    field_simp [hden]
    ring
  have hsq : ‖(1 : ℂ) - 1 / ρ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, hns]
  nlinarith [norm_nonneg ((1 : ℂ) - 1 / ρ)]

private lemma two_mul_one_sub_re_eq_norm_sq {w : ℂ} (hw : ‖w‖ = 1) :
    2 * (1 - w).re = ‖(1 : ℂ) - w‖ ^ 2 := by
  have hns : w.re * w.re + w.im * w.im = 1 := by
    have h := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at h
    exact h.symm
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linarith

private lemma norm_one_sub_pow_le {ρ : ℂ} (hre : ρ.re = 1 / 2) (n : ℕ) :
    ‖(1 : ℂ) - (1 - 1 / ρ) ^ n‖ ≤ (n : ℝ) * ‖ρ‖⁻¹ := by
  let w : ℂ := 1 - 1 / ρ
  have hw : ‖w‖ = 1 := norm_one_sub_inv_eq_one hre
  have hfac : (1 : ℂ) - w ^ n = (∑ i ∈ Finset.range n, w ^ i) * (1 - w) := by
    calc (1 : ℂ) - w ^ n = -(w ^ n - 1) := by ring
      _ = -((∑ i ∈ Finset.range n, w ^ i) * (w - 1)) := by rw [geom_sum_mul]
      _ = (∑ i ∈ Finset.range n, w ^ i) * (1 - w) := by ring
  have h1w : (1 : ℂ) - w = 1 / ρ := by
    dsimp only [w]
    ring
  have hsum : ‖∑ i ∈ Finset.range n, w ^ i‖ ≤ (n : ℝ) := by
    calc
      ‖∑ i ∈ Finset.range n, w ^ i‖
          ≤ ∑ i ∈ Finset.range n, ‖w ^ i‖ := norm_sum_le _ _
      _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_pow, hw, one_pow]
      _ = (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  calc
    ‖(1 : ℂ) - w ^ n‖ = ‖∑ i ∈ Finset.range n, w ^ i‖ * ‖1 / ρ‖ := by
      rw [hfac, h1w, norm_mul]
    _ = ‖∑ i ∈ Finset.range n, w ^ i‖ * ‖ρ‖⁻¹ := by
      rw [one_div, norm_inv]
    _ ≤ (n : ℝ) * ‖ρ‖⁻¹ := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (norm_nonneg ρ))

private lemma finite_pow_eq_one (n : ℕ) (hn : 0 < n) :
    {ρ : ℂ | ρ ≠ 0 ∧ ((1 : ℂ) - 1 / ρ) ^ n = 1}.Finite := by
  classical
  let P : Polynomial ℂ := Polynomial.X ^ n - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc1 : P.coeff n = 1 := by
      dsimp only [P]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
        if_neg hn.ne', sub_zero]
    exact one_ne_zero (hc1.symm.trans hc)
  have hroots_fin : {w : ℂ | w ^ n = 1}.Finite := by
    refine (P.roots.toFinset.finite_toSet).subset ?_
    intro w hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    exact sub_eq_zero.mpr hw
  let f : ℂ → ℂ := fun ρ => 1 - 1 / ρ
  have hinj : Set.InjOn f {ρ : ℂ | ρ ≠ 0 ∧ ((1 : ℂ) - 1 / ρ) ^ n = 1} := by
    intro a ha b hb hab
    have h1 : (1 : ℂ) / a = 1 / b := by
      dsimp only [f] at hab
      linear_combination -hab
    have h2 : a⁻¹ = b⁻¹ := by simpa only [one_div] using h1
    exact inv_injective h2
  have himg : (f '' {ρ : ℂ | ρ ≠ 0 ∧ ((1 : ℂ) - 1 / ρ) ^ n = 1}).Finite := by
    refine hroots_fin.subset ?_
    rintro w ⟨ρ, hρ, rfl⟩
    exact hρ.2
  exact Set.Finite.of_finite_image himg hinj

/-- The Riemann Hypothesis on `nontrivialPosZeros`: every nontrivial zero in the upper critical strip has real part `1 / 2`. -/
def H1 : Prop :=
  ∀ ρ ∈ RiemannHypothesis.nontrivialPosZeros, ρ.re = 1 / 2

/-- Hardy's theorem (1914): there are infinitely many nontrivial zeros of `riemannZeta` in the upper critical strip. -/
def H2 : Prop :=
  RiemannHypothesis.nontrivialPosZeros.Infinite

/-- Hadamard's convergence bound (1893): the inverse squared moduli of nontrivial zeros in the upper critical strip are summable. -/
def H3 : Prop :=
  Summable fun ρ : RiemannHypothesis.nontrivialPosZeros => ‖ρ.1‖⁻¹ ^ 2

theorem main : H1 → H2 → H3 → type_of% @RiemannHypothesis.li_criterion_rhs := by
  intro hRH hInf hSum n hn
  let g : RiemannHypothesis.nontrivialPosZeros → ℝ :=
    fun ρ => 2 * (1 - (1 - 1 / ρ.1) ^ n).re
  have hterm_eq : ∀ ρ : RiemannHypothesis.nontrivialPosZeros,
      g ρ = ‖(1 : ℂ) - (1 - 1 / ρ.1) ^ n‖ ^ 2 := by
    intro ρ
    have hw : ‖(1 : ℂ) - 1 / ρ.1‖ = 1 := norm_one_sub_inv_eq_one (hRH ρ.1 ρ.2)
    have hwn : ‖((1 : ℂ) - 1 / ρ.1) ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
    exact two_mul_one_sub_re_eq_norm_sq hwn
  have hnonneg : ∀ ρ : RiemannHypothesis.nontrivialPosZeros, 0 ≤ g ρ := by
    intro ρ
    rw [hterm_eq ρ]
    positivity
  have hle : ∀ ρ : RiemannHypothesis.nontrivialPosZeros,
      g ρ ≤ (n : ℝ) ^ 2 * ‖ρ.1‖⁻¹ ^ 2 := by
    intro ρ
    rw [hterm_eq ρ]
    have hb : ‖(1 : ℂ) - (1 - 1 / ρ.1) ^ n‖ ≤ (n : ℝ) * ‖ρ.1‖⁻¹ :=
      norm_one_sub_pow_le (hRH ρ.1 ρ.2) n
    have hnn : 0 ≤ ‖(1 : ℂ) - (1 - 1 / ρ.1) ^ n‖ := norm_nonneg _
    nlinarith
  have hgsummable : Summable g :=
    Summable.of_nonneg_of_le hnonneg hle (hSum.mul_left ((n : ℝ) ^ 2))
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_not⟩ := (hInf.sdiff (finite_pow_eq_one n hn)).nonempty
  have hρ₀_ne0 : ρ₀ ≠ 0 := by
    intro h0
    have hpos : 0 < ρ₀.re := hρ₀_mem.1
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hpow_ne1 : ((1 : ℂ) - 1 / ρ₀) ^ n ≠ 1 := fun h1 => hρ₀_not ⟨hρ₀_ne0, h1⟩
  have hdiff_ne0 : (1 : ℂ) - (1 - 1 / ρ₀) ^ n ≠ 0 := sub_ne_zero.mpr hpow_ne1.symm
  have hpos_term : 0 < g ⟨ρ₀, hρ₀_mem⟩ := by
    rw [hterm_eq ⟨ρ₀, hρ₀_mem⟩]
    exact sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne0)
  have hle_tsum : g ⟨ρ₀, hρ₀_mem⟩ ≤ ∑' ρ : RiemannHypothesis.nontrivialPosZeros, g ρ :=
    hgsummable.le_tsum ⟨ρ₀, hρ₀_mem⟩ (fun ρ _ => hnonneg ρ)
  exact lt_of_lt_of_le hpos_term hle_tsum

end OMA.R_RiemannHypothesis_li_criterion_rhs_R1
