import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R2_H1_R1
import Mathlib
-- ported from openai/math (Apache-2.0), lean/OAI/Combinatorics/Progressions (Lattices/AbsoluteCRTWindow.lean and the files it depends on, listed below);
-- the last sections (names ending in _of_grid or _bridge) are rewritten: grid bounds replace the niltest comparison hypothesis.

-- ==== OAI.Combinatorics.Progressions.Fourier.RectangularGridCharacter ====
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

abbrev Circle := UnitAddCircle

abbrev circleHaar : Measure Circle := AddCircle.haarAddCircle

def integerDistance (x : Circle) : ℝ := ‖x‖

theorem integerDistance_nonneg (x : Circle) : 0 ≤ integerDistance x := norm_nonneg x

theorem integerDistance_le_half (x : Circle) : integerDistance x ≤ 1 / 2 := by
  simpa [integerDistance] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)

@[simp]
theorem integerDistance_zero : integerDistance (0 : Circle) = 0 := by
  simp [integerDistance]

@[simp]
theorem integerDistance_neg (x : Circle) : integerDistance (-x) = integerDistance x := by
  simp [integerDistance]

@[simp]
theorem integerDistance_coe (x : ℝ) :
    integerDistance (x : Circle) = |x - round x| := by
  simp [integerDistance, UnitAddCircle.norm_eq]

def character (x : Circle) : ℂ := AddCircle.toCircle x

@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]

@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl

@[simp]
theorem character_neg (x : Circle) : character (-x) = star (character x) := by
  unfold character
  rw [AddCircle.toCircle_neg, _root_.Circle.coe_inv, Complex.inv_def,
    _root_.Circle.normSq_coe]
  simp

@[simp]
theorem character_nsmul (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl

@[simp]
theorem character_zsmul (n : ℤ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_zsmul]
  rfl

@[simp]
theorem character_finset_sum {I : Type*} (s : Finset I) (f : I → Circle) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, character_add]

@[simp]
theorem character_fintype_sum {I : Type*} [Fintype I] (f : I → Circle) :
    character (∑ i, f i) = ∏ i, character (f i) := by
  simp

@[simp]
theorem norm_character (x : Circle) : ‖character x‖ = 1 := by
  exact Circle.norm_coe _

def geometricCharacterSum (N : ℕ) (x : Circle) : ℂ :=
  ∑ n ∈ range N, character (n • x)

theorem geometricCharacterSum_mul (N : ℕ) (x : Circle) :
    geometricCharacterSum N x * (character x - 1) = character (N • x) - 1 := by
  simp only [geometricCharacterSum, character_nsmul]
  exact geom_sum_mul (character x) N

theorem norm_character_sub_one_le_two (x : Circle) : ‖character x - 1‖ ≤ 2 := by
  calc
    ‖character x - 1‖ ≤ ‖character x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

theorem four_mul_integerDistance_le_norm_character_sub_one (x : Circle) :
    4 * integerDistance x ≤ ‖character x - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hyabs : |y| ≤ 1 / 2 := by
    simpa [y] using abs_sub_round r
  have hypi_abs : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : 2 * |y| ≤ |Real.sin (π * y)| := by
    have h := Real.mul_abs_le_abs_sin hypi_abs
    calc
      2 * |y| = (2 / π) * |π * y| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ |Real.sin (π * y)| := h
  have hry : (r : Circle) = (y : Circle) := by
    simp [y, sub_eq_add_neg]
  have hcharacter :
      character (y : Circle) = Complex.exp (Complex.I * (2 * π * y : ℝ)) := by
    unfold character
    rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [integerDistance_coe]
  change 4 * |y| ≤ _
  rw [hry, hcharacter, Complex.norm_exp_I_mul_ofReal_sub_one]
  change 4 * |y| ≤ |2 * Real.sin ((2 * π * y) / 2)|
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    4 * |y| = 2 * (2 * |y|) := by ring
    _ ≤ 2 * |Real.sin (π * y)| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)
    _ = 2 * |Real.sin ((2 * π * y) / 2)| := by ring_nf

theorem two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (N : ℕ) (x : Circle) :
    2 * integerDistance x * ‖geometricCharacterSum N x‖ ≤ 1 := by
  have hprod :
      ‖geometricCharacterSum N x‖ * ‖character x - 1‖ ≤ 2 := by
    rw [← norm_mul, geometricCharacterSum_mul]
    exact norm_character_sub_one_le_two _
  have hden := four_mul_integerDistance_le_norm_character_sub_one x
  have hnorm : 0 ≤ ‖geometricCharacterSum N x‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hden hnorm]

theorem geometricCharacterSum_eq_sum_fin (N : ℕ) (x : Circle) :
    geometricCharacterSum N x = ∑ n : Fin N, character ((n : ℕ) • x) := by
  rw [Finset.sum_fin_eq_sum_range]
  rw [geometricCharacterSum]
  apply Finset.sum_congr rfl
  intro n hn
  simp [Finset.mem_range.mp hn]

end

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.ComplexFiniteMeans ====
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem expect_fin_cons {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]
    {n : ℕ} (F : (Fin (n + 1) → G) → M) :
    (𝔼 x, F x) = 𝔼 a : G, 𝔼 y : Fin n → G, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ G)).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset G)
        (Finset.univ : Finset (Fin n → G)) (fun a y ↦ F (Fin.cons a y)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem centered_product_mean_expansion {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (F : I → X → ℝ) :
    (𝔼 x, ∏ i ∈ S, (F i x - 1)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * ((𝔼 x, ∏ i ∈ S \ U, F i x) - 1) := by
  have hpoint (x : X) : (∏ i ∈ S, (F i x - 1)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * (∏ i ∈ S \ U, F i x) := by
    simpa only [Finset.prod_const_one, mul_one] using
      Finset.prod_sub (fun i => F i x) (fun _ => (1 : ℝ)) S
  have hzero : (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card) = 0 := by
    have h := (Finset.prod_sub (fun _ : I => (1 : ℝ)) (fun _ => (1 : ℝ)) S).symm
    simpa [hS.ne_empty] using h
  simp only [hpoint, Finset.expect_sum_comm, ← Finset.mul_expect]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hzero, sub_zero]

theorem centered_product_mean_abs_le {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (F : I → X → ℝ) {error : ℝ}
    (hmean : ∀ U ⊆ S, |(𝔼 x, ∏ i ∈ U, F i x) - 1| ≤ error) :
    |𝔼 x, ∏ i ∈ S, (F i x - 1)| ≤ (2 : ℝ) ^ S.card * error := by
  rw [centered_product_mean_expansion S hS F]
  calc
    _ ≤ ∑ U ∈ S.powerset,
        |(-1 : ℝ) ^ U.card * ((𝔼 x, ∏ i ∈ S \ U, F i x) - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ S.powerset, error := by
      apply Finset.sum_le_sum
      intro U _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hmean (S \ U) Finset.sdiff_subset
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem complex_ofReal_expect {X : Type*} [Fintype X] (f : X → ℝ) :
    (((𝔼 x, f x) : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem real_mean_le_of_complex_mean_close {X : Type*} [Fintype X]
    (f : X → ℝ) {epsilon : ℝ} (h : ‖(𝔼 x, (f x : ℂ)) - 1‖ ≤ epsilon) :
    (𝔼 x, f x) ≤ 1 + epsilon := by
  rw [← complex_ofReal_expect, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Probability.FiniteProbabilityLipschitz ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

structure FiniteProbabilityWeights (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteProbabilityWeights

variable {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)

noncomputable def mean (f : Ω → ℝ) : ℝ := ∑ x, p.weight x * f x

theorem mean_nonneg {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ p.mean f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (hf x))

theorem mean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x))

theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

theorem mean_mul_sq_le (f g : Ω → ℝ) :
    (p.mean (fun x => f x * g x)) ^ 2 ≤
      p.mean (fun x => f x ^ 2) * p.mean (fun x => g x ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg (f x)))
    (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg (g x)))
  intro x _
  exact le_of_eq (by ring)

theorem mean_square_le (f : Ω → ℝ) : (p.mean f) ^ 2 ≤ p.mean (fun x => f x ^ 2) := by
  have h := p.mean_mul_sq_le f (fun _ => 1)
  simpa only [mul_one, one_pow, p.mean_const] using h

end FiniteProbabilityWeights

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.CorrelationDerivative ====
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : J → Type*} [∀ j, Fintype (Ω j)]

noncomputable def pi (p : ∀ j, FiniteProbabilityWeights (Ω j)) :
    FiniteProbabilityWeights (∀ j, Ω j) := by
  classical
  exact {
    weight := fun x => ∏ j, (p j).weight (x j)
    nonneg := fun x => Finset.prod_nonneg (fun j _ => (p j).nonneg (x j))
    total := by
      calc
        _ = ∏ j, ∑ x, (p j).weight x := (Fintype.prod_sum _).symm
        _ = ∏ _j : J, (1 : ℝ) := Finset.prod_congr rfl (fun j _ => (p j).total)
        _ = 1 := by simp }

end Erdos3.FiniteProbabilityWeights

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Probability.FiniteConditionedMass ====
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteProbabilityWeights Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem uniform_mean {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (uniform Ω).mean f = 𝔼 x, f x := by
  simp only [mean, uniform, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact mul_comm _ _

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem mean_pi_product {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (v : ∀ j, Ω j → ℝ) :
    (pi p).mean (fun x => ∏ j, v j (x j)) = ∏ j, (p j).mean (v j) := by
  classical
  change (∑ x : ∀ j, Ω j, (∏ j, (p j).weight (x j)) * (∏ j, v j (x j))) =
    ∏ j, ∑ x, (p j).weight x * v j x
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (x : Ω j) => (p j).weight x * v j x)).symm

end Erdos3.FiniteProbabilityWeights

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.EmbeddedFiniteConditioning ====
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def ofPositiveWeights {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) : FiniteProbabilityWeights X where
  weight x := w x / ∑ y, w y
  nonneg x := div_nonneg (hw x) hmass.le
  total := by rw [← Finset.sum_div, div_self hmass.ne']

end Erdos3.FiniteProbabilityWeights

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.DenseProductApproximation ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_dependent_fin_cons {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = 𝔼 a : X 0, 𝔼 y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset (X 0))
        (Finset.univ : Finset (∀ i : Fin n, X i.succ)) (fun a y => F (Fin.cons a y)))

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Geometry.BoxDifferenceHom ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem expect_prod_split {X Y M : Type*} [Fintype X] [Fintype Y]
    [AddCommMonoid M] [Module ℚ≥0 M] (F : X × Y → M) :
    (𝔼 p, F p) = 𝔼 x, 𝔼 y, F (x,y) := by
  simpa using (Finset.expect_product' (Finset.univ : Finset X)
    (Finset.univ : Finset Y) (fun x y => F (x,y)))

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Linear.CircleFejerKernel ====
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

def fejerPairFrequency {N : ℕ} (p : Fin N × Fin N) : ℤ :=
  (p.1.val : ℤ) - p.2.val

def fejerFrequencies (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.univ : Finset (Fin N × Fin N)).image fejerPairFrequency

def fejerCoefficient (N : ℕ) (h : ℤ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : Fin N × Fin N =>
    fejerPairFrequency p = h).card : ℝ) / N

def fejerPolynomial (N : ℕ) (x : Circle) : ℝ :=
  (∑ h ∈ fejerFrequencies N,
    (fejerCoefficient N h : ℂ) * character (h • x)).re

private lemma fejer_grouped (N : ℕ) (x : Circle) :
    ∑ h ∈ fejerFrequencies N,
        (∑ p ∈ (Finset.univ.filter fun p : Fin N × Fin N =>
          fejerPairFrequency p = h), character (fejerPairFrequency p • x)) =
      ∑ p : Fin N × Fin N, character (fejerPairFrequency p • x) := by
  classical
  rw [Finset.sum_fiberwise_eq_sum_filter]
  rw [Finset.filter_eq_self.2]
  intro p hp
  simp only [fejerFrequencies, Finset.mem_image]
  exact ⟨p, Finset.mem_univ _, rfl⟩

private lemma fejer_pair_sum_eq (N : ℕ) (x : Circle) :
    ∑ p : Fin N × Fin N, character (fejerPairFrequency p • x) =
      (∑ j : Fin N, character ((j.val : ℤ) • x)) *
        (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) := by
  calc
    _ = ∑ j : Fin N, ∑ k : Fin N,
        character (fejerPairFrequency (j, k) • x) := by
      exact Fintype.sum_prod_type (γ := ℂ)
        (fun p : Fin N × Fin N => character (fejerPairFrequency p • x))
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← character_add]
      congr 2
      simp only [fejerPairFrequency, sub_eq_add_neg, add_smul]

private lemma fejer_neg_sum_eq_conj (N : ℕ) (x : Circle) :
    (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) =
      star (∑ k : Fin N, character ((k.val : ℤ) • x)) := by
  change (∑ k : Fin N, character ((-(k.val : ℤ)) • x)) =
    (starRingEnd ℂ) (∑ k : Fin N, character ((k.val : ℤ) • x))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change AddCircle.toCircle ((-(k.val : ℤ)) • x) =
    (starRingEnd ℂ) (AddCircle.toCircle ((k.val : ℤ) • x))
  rw [neg_smul, AddCircle.toCircle_neg]
  exact _root_.Circle.coe_inv_eq_conj _

private lemma fejer_fin_sum_eq_geo (N : ℕ) (x : Circle) :
    (∑ k : Fin N, character ((k.val : ℤ) • x)) =
      geometricCharacterSum N x := by
  rw [geometricCharacterSum_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro k hk
  rw [natCast_zsmul]

private lemma fejer_pair_sum_eq_norm_sq (N : ℕ) (x : Circle) :
    ∑ p : Fin N × Fin N, character (fejerPairFrequency p • x) =
      (‖geometricCharacterSum N x‖ ^ 2 : ℝ) := by
  rw [fejer_pair_sum_eq, fejer_neg_sum_eq_conj, fejer_fin_sum_eq_geo]
  change geometricCharacterSum N x *
    (starRingEnd ℂ) (geometricCharacterSum N x) = _
  rw [Complex.mul_conj]
  norm_cast
  exact Complex.sq_norm _ |>.symm

lemma complex_fejerPolynomial_eq (N : ℕ) (x : Circle) :
    ∑ h ∈ fejerFrequencies N,
        (fejerCoefficient N h : ℂ) * character (h • x) =
      ((‖geometricCharacterSum N x‖ ^ 2 / N : ℝ) : ℂ) := by
  classical
  rw [Complex.ofReal_div]
  push_cast
  have hpair := fejer_pair_sum_eq_norm_sq N x
  rw [← Complex.ofReal_pow, ← hpair, ← fejer_grouped N x, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  rw [fejerCoefficient, Complex.ofReal_div]
  push_cast
  rw [div_mul_eq_mul_div]
  congr 1
  calc
    (#{p : Fin N × Fin N | fejerPairFrequency p = h} : ℂ) *
        character (h • x) =
        ∑ p with fejerPairFrequency p = h, character (h • x) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p with fejerPairFrequency p = h,
        character (fejerPairFrequency p • x) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]

lemma fejerPolynomial_eq (N : ℕ) (x : Circle) :
    fejerPolynomial N x = ‖geometricCharacterSum N x‖ ^ 2 / N := by
  have h := congrArg Complex.re (complex_fejerPolynomial_eq N x)
  simpa only [fejerPolynomial, Complex.ofReal_re] using h

lemma fejerPolynomial_nonneg (N : ℕ) (x : Circle) :
    0 ≤ fejerPolynomial N x := by
  rw [fejerPolynomial_eq]
  positivity

lemma fejerPolynomial_le_of_distance {N : ℕ} (hN : 0 < N)
    {η : ℝ} (hη : 0 < η) {x : Circle} (hx : η ≤ integerDistance x) :
    fejerPolynomial N x ≤ 1 / (4 * N * η ^ 2) := by
  rw [fejerPolynomial_eq]
  have hgeom :=
    two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one N x
  have hnorm := norm_nonneg (geometricCharacterSum N x)
  have hdist := integerDistance_nonneg x
  have hbound : 2 * η * ‖geometricCharacterSum N x‖ ≤ 1 := by nlinarith
  have hsquare : 4 * η ^ 2 * ‖geometricCharacterSum N x‖ ^ 2 ≤ 1 := by
    have hs := mul_self_le_mul_self (mul_nonneg (by positivity) hnorm) hbound
    nlinarith
  have hn2 : ‖geometricCharacterSum N x‖ ^ 2 ≤ 1 / (4 * η ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * η ^ 2)]
    nlinarith
  calc
    ‖geometricCharacterSum N x‖ ^ 2 / (N : ℝ) ≤
        (1 / (4 * η ^ 2)) / N := by gcongr
    _ = 1 / (4 * N * η ^ 2) := by field_simp

private lemma integral_character (h : ℤ) :
    ∫ x : Circle, character (h • x) ∂circleHaar = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp
  · simp only [hh, ↓reduceIte]
    exact integral_eq_zero_of_add_right_eq_neg (μ := circleHaar)
      (fourier_add_half_inv_index hh (by norm_num))

lemma integral_fejerPolynomial {N : ℕ} (hN : 0 < N) :
    ∫ x : Circle, fejerPolynomial N x ∂circleHaar = 1 := by
  simp_rw [fejerPolynomial]
  have hterm : ∀ h ∈ fejerFrequencies N,
      Integrable (fun x : Circle =>
        (fejerCoefficient N h : ℂ) * character (h • x)) circleHaar := by
    intro h hh
    apply Integrable.const_mul
    apply Integrable.of_bound (fourier h).continuous.aestronglyMeasurable 1
    exact ae_of_all _ fun x => (norm_character (h • x)).le
  have hint : Integrable (fun x : Circle =>
      ∑ h ∈ fejerFrequencies N,
        (fejerCoefficient N h : ℂ) * character (h • x)) circleHaar := by
    have hi := integrable_finsetSum' (fejerFrequencies N) hterm
    have heq : (∑ h ∈ fejerFrequencies N,
        fun x : Circle => (fejerCoefficient N h : ℂ) * character (h • x)) =
        fun x : Circle => ∑ h ∈ fejerFrequencies N,
          (fejerCoefficient N h : ℂ) * character (h • x) := by
      funext x
      exact Finset.sum_apply x (fejerFrequencies N) _
    rw [← heq]
    exact hi
  calc
    (∫ x : Circle, (∑ h ∈ fejerFrequencies N,
        (fejerCoefficient N h : ℂ) * character (h • x)).re ∂circleHaar) =
        (∫ x : Circle, ∑ h ∈ fejerFrequencies N,
          (fejerCoefficient N h : ℂ) * character (h • x) ∂circleHaar).re :=
      integral_re hint
    _ = 1 := by
      rw [integral_finsetSum (fejerFrequencies N) hterm]
      simp_rw [integral_const_mul, integral_character]
      rw [Finset.sum_eq_single 0]
      · rw [if_pos rfl, mul_one]
        unfold fejerCoefficient fejerPairFrequency
        have hdiag : (Finset.univ.filter fun p : Fin N × Fin N =>
            (p.1.val : ℤ) - p.2.val = 0).card = N := by
          rw [show (Finset.univ.filter fun p : Fin N × Fin N =>
              (p.1.val : ℤ) - p.2.val = 0) =
              Finset.univ.image (fun j : Fin N => (j, j)) by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image]
            constructor
            · intro hp
              have : p.1 = p.2 := by
                apply Fin.ext
                omega
              exact ⟨p.1, by ext <;> simp [this]⟩
            · rintro ⟨j, -, rfl⟩
              simp]
          calc
            (Finset.univ.image (fun j : Fin N => (j, j))).card =
                (Finset.univ : Finset (Fin N)).card :=
              Finset.card_image_of_injective _ fun i j h => by
                simpa using congrArg Prod.fst h
            _ = N := by simp
        rw [hdiag, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
        norm_num
      · intro h hh hne
        rw [if_neg hne, mul_zero]
      · intro hz
        exfalso
        apply hz
        unfold fejerFrequencies
        apply Finset.mem_image.2
        exact ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _,
          by simp [fejerPairFrequency]⟩

private lemma fejer_fiber_card_le (N : ℕ) (h : ℤ) :
    (Finset.univ.filter fun p : Fin N × Fin N =>
      fejerPairFrequency p = h).card ≤ N := by
  let s := Finset.univ.filter fun p : Fin N × Fin N => fejerPairFrequency p = h
  calc
    s.card ≤ (Finset.univ : Finset (Fin N)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact Finset.mem_univ _
      · intro p hp q hq hpq
        apply Prod.ext hpq
        apply Fin.ext
        have hpf := (Finset.mem_filter.mp hp).2
        have hqf := (Finset.mem_filter.mp hq).2
        unfold fejerPairFrequency at hpf hqf
        omega
    _ = N := by simp

lemma fejerCoefficient_nonneg (N : ℕ) (h : ℤ) :
    0 ≤ fejerCoefficient N h := by
  unfold fejerCoefficient
  positivity

lemma fejerCoefficient_le_one {N : ℕ} (hN : 0 < N) (h : ℤ) :
    fejerCoefficient N h ≤ 1 := by
  unfold fejerCoefficient
  rw [div_le_one (Nat.cast_pos.mpr hN)]
  exact_mod_cast fejer_fiber_card_le N h

lemma continuous_fejerPolynomial (N : ℕ) : Continuous (fejerPolynomial N) := by
  rw [show fejerPolynomial N = fun x =>
      ‖geometricCharacterSum N x‖ ^ 2 / N by
    funext x
    exact fejerPolynomial_eq N x]
  apply Continuous.div_const
  apply Continuous.pow
  apply Continuous.norm
  unfold geometricCharacterSum
  apply continuous_finsetSum
  intro n hn
  unfold character
  exact continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_nsmul n))

end

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.CircleFejerAverage ====
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory

open scoped BigOperators

theorem abs_lt_of_mem_fejerFrequencies {N : ℕ} {h : ℤ} (hh : h ∈ fejerFrequencies N) :
    |h| < (N : ℤ) := by
  classical
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hh
  unfold fejerPairFrequency
  rw [abs_lt]
  constructor <;> omega

theorem card_fejerFrequencies_le (N : ℕ) : (fejerFrequencies N).card ≤ N ^ 2 := by
  classical
  exact (Finset.card_image_le).trans_eq (by simp [pow_two])

theorem circle_integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : Circle → E} (hf : Continuous f) : Integrable f circleHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def fejerFirstMoment (N : ℕ) : ℝ :=
  ∫ x : Circle, ‖x‖ * fejerPolynomial N x ∂circleHaar

theorem fejerFirstMoment_le {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    fejerFirstMoment N ≤ η + 1 / (8 * N * η ^ 2) := by
  have hpoint (x : Circle) : ‖x‖ * fejerPolynomial N x ≤
      η * fejerPolynomial N x + 1 / (8 * N * η ^ 2) := by
    by_cases hx : ‖x‖ < η
    · have h := mul_le_mul_of_nonneg_right hx.le (fejerPolynomial_nonneg N x)
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have htail := fejerPolynomial_le_of_distance hN hη (le_of_not_gt hx)
      have hnorm : ‖x‖ ≤ 1 / 2 := integerDistance_le_half x
      have hprod := mul_le_mul hnorm htail (fejerPolynomial_nonneg N x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (1 / 2 : ℝ) * (1 / (4 * N * η ^ 2)) = 1 / (8 * N * η ^ 2) := by ring
      rw [heq] at hprod
      exact hprod.trans (le_add_of_nonneg_left (mul_nonneg hη.le (fejerPolynomial_nonneg N x)))
  have hi : Integrable (fun x : Circle => ‖x‖ * fejerPolynomial N x) circleHaar :=
    circle_integrable_of_continuous (continuous_norm.mul (continuous_fejerPolynomial N))
  have hj : Integrable (fun x : Circle => η * fejerPolynomial N x + 1 / (8 * N * η ^ 2)) circleHaar :=
    circle_integrable_of_continuous ((continuous_const.mul (continuous_fejerPolynomial N)).add continuous_const)
  calc
    fejerFirstMoment N ≤ ∫ x : Circle,
        η * fejerPolynomial N x + 1 / (8 * N * η ^ 2) ∂circleHaar := integral_mono hi hj hpoint
    _ = η + 1 / (8 * N * η ^ 2) := by
      have hk : Integrable (fun x : Circle => η * fejerPolynomial N x) circleHaar :=
        circle_integrable_of_continuous (continuous_const.mul (continuous_fejerPolynomial N))
      rw [integral_add hk (integrable_const _),
        integral_const_mul, integral_fejerPolynomial hN]
      simp

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def fejerAverage (N : ℕ) (f : Circle → E) : E :=
  ∫ t : Circle, fejerPolynomial N t • f t ∂circleHaar

theorem fejerAverage_sub_const {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) (c : E) :
    fejerAverage N f - c = fejerAverage N (fun t => f t - c) := by
  unfold fejerAverage
  simp only [smul_sub]
  have hi : Integrable (fun t : Circle => fejerPolynomial N t • f t) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul hf)
  have hc : Integrable (fun t : Circle => fejerPolynomial N t • c) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul continuous_const)
  rw [integral_sub hi hc,
    integral_smul_const, integral_fejerPolynomial hN, one_smul]

theorem norm_fejerAverage_sub_le {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) {L : ℝ} (_hL : 0 ≤ L)
    (hbound : ∀ t, ‖f t - f 0‖ ≤ L * ‖t‖) :
    ‖fejerAverage N f - f 0‖ ≤ L * fejerFirstMoment N := by
  rw [fejerAverage_sub_const hN hf (f 0)]
  calc
    ‖fejerAverage N (fun t => f t - f 0)‖ ≤
        ∫ t : Circle, ‖fejerPolynomial N t • (f t - f 0)‖ ∂circleHaar :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : Circle, L * (‖t‖ * fejerPolynomial N t) ∂circleHaar := by
      apply integral_mono
      · exact circle_integrable_of_continuous
          (((continuous_fejerPolynomial N).smul (hf.sub continuous_const)).norm)
      · exact circle_integrable_of_continuous
          (continuous_const.mul (continuous_norm.mul (continuous_fejerPolynomial N)))
      · intro t
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fejerPolynomial_nonneg N t)]
        nlinarith [mul_le_mul_of_nonneg_left (hbound t) (fejerPolynomial_nonneg N t)]
    _ = L * fejerFirstMoment N := integral_const_mul L _

theorem norm_fejerAverage_sub_le_explicit {N : ℕ} (hN : 0 < N) {f : Circle → E}
    (hf : Continuous f) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hbound : ∀ t, ‖f t - f 0‖ ≤ L * ‖t‖) :
    ‖fejerAverage N f - f 0‖ ≤ L * (η + 1 / (8 * N * η ^ 2)) :=
  (norm_fejerAverage_sub_le hN hf hL hbound).trans
    (mul_le_mul_of_nonneg_left (fejerFirstMoment_le hN hη) hL)

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.CircleActionFourierMetric ====
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory

open scoped NNReal

variable {X : Type*} [AddAction Circle X]

noncomputable def circleFourierComponent (n : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ t : Circle, character ((-n) • t) * f (t +ᵥ x) ∂circleHaar

theorem circleFourierComponent_vadd (n : ℤ) (f : X → ℂ) (a : Circle) (x : X) :
    circleFourierComponent n f (a +ᵥ x) = character (n • a) * circleFourierComponent n f x := by
  unfold circleFourierComponent
  calc
    _ = ∫ t : Circle, character (n • a) *
        (character ((-n) • (t + a)) * f ((t + a) +ᵥ x)) ∂circleHaar := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [← add_vadd]
      have hchar : character ((-n) • t) = character (n • a) * character ((-n) • (t + a)) := by
        rw [← character_add]
        congr 1
        simp only [smul_add, neg_smul]
        abel
      rw [hchar, mul_assoc]
    _ = character (n • a) * ∫ t : Circle,
        character ((-n) • (t + a)) * f ((t + a) +ᵥ x) ∂circleHaar := integral_const_mul _ _
    _ = _ := by rw [integral_add_right_eq_self
      (fun t : Circle => character ((-n) • t) * f (t +ᵥ x)) a]

theorem norm_circleFourierComponent_le (n : ℤ) (f : X → ℂ) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖circleFourierComponent n f x‖ ≤ B := by
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Circle => norm_nonneg (character ((-n) • t) * f (t +ᵥ x))))
    (integrable_const B) (ae_of_all circleHaar (fun t : Circle => by
      simpa only [norm_mul, norm_character, one_mul] using hB (t +ᵥ x)))
  simpa using h

variable [TopologicalSpace X] [ContinuousVAdd Circle X]

theorem integrable_circleFourierComponent (n : ℤ) {f : X → ℂ} (hf : Continuous f) (x : X) :
    Integrable (fun t : Circle => character ((-n) • t) * f (t +ᵥ x)) circleHaar := by
  exact circle_integrable_of_continuous
    ((fourier (-n)).continuous.mul (hf.comp (continuous_id.vadd continuous_const)))

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

theorem lipschitz_circleFourierComponent (n : ℤ) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (circleFourierComponent n f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  unfold circleFourierComponent
  rw [← integral_sub (integrable_circleFourierComponent n hf.continuous x)
    (integrable_circleFourierComponent n hf.continuous y)]
  apply (norm_integral_le_integral_norm _).trans
  have hpoint (t : Circle) :
      ‖character ((-n) • t) * f (t +ᵥ x) - character ((-n) • t) * f (t +ᵥ y)‖ ≤
        (L : ℝ) * dist x y := by
    rw [← mul_sub, norm_mul, norm_character, one_mul, ← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(hact t).dist_eq])
  have h := integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Circle => norm_nonneg
      (character ((-n) • t) * f (t +ᵥ x) - character ((-n) • t) * f (t +ᵥ y))))
    (integrable_const ((L : ℝ) * dist x y)) (ae_of_all circleHaar hpoint)
  simpa using h

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.PeriodicIsometricAction ====
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory

open scoped BigOperators NNReal

theorem ofReal_fejerPolynomial_eq (N : ℕ) (t : Circle) :
    (fejerPolynomial N t : ℂ) =
      ∑ h ∈ fejerFrequencies N, (fejerCoefficient N h : ℂ) * character (h • t) := by
  rw [fejerPolynomial_eq, complex_fejerPolynomial_eq]

theorem fejerAverage_eq_sum (N : ℕ) {f : Circle → ℂ} (hf : Continuous f) :
    fejerAverage N f = ∑ h ∈ fejerFrequencies N,
      (fejerCoefficient N h : ℂ) * ∫ t : Circle, character (h • t) * f t ∂circleHaar := by
  classical
  unfold fejerAverage
  simp_rw [Complex.real_smul, ofReal_fejerPolynomial_eq, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro h _
    exact circle_integrable_of_continuous
      (continuous_const.mul ((fourier h).continuous.mul hf))

variable {X : Type*} [TopologicalSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

noncomputable def circleFejerSum (N : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ h ∈ fejerFrequencies N, (fejerCoefficient N h : ℂ) * circleFourierComponent (-h) f x

theorem circleFejerSum_eq_average (N : ℕ) {f : X → ℂ} (hf : Continuous f) (x : X) :
    circleFejerSum N f x = fejerAverage N (fun t : Circle => f (t +ᵥ x)) := by
  have hc : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.comp (continuous_id.vadd continuous_const)
  rw [fejerAverage_eq_sum N hc]
  simp only [circleFejerSum, circleFourierComponent, neg_neg]

theorem circleFejerSum_approximation {N : ℕ} (hN : 0 < N) {f : X → ℂ} (hf : Continuous f)
    {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (horbit : ∀ (t : Circle) x, ‖f (t +ᵥ x) - f x‖ ≤ L * ‖t‖) (x : X) :
    ‖circleFejerSum N f x - f x‖ ≤ L * (η + 1 / (8 * N * η ^ 2)) := by
  rw [circleFejerSum_eq_average N hf]
  have hc : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.comp (continuous_id.vadd continuous_const)
  have h := norm_fejerAverage_sub_le_explicit hN hc hL hη
    (fun t : Circle => by simpa only [zero_vadd] using horbit t x)
  simpa only [zero_vadd] using h

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

theorem fejer_error_le_of_cutoff {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {N : ℕ} (hN : 0 < N) (hcut : (L + 1) ^ 3 / δ ^ 3 ≤ (N : ℝ)) :
    L * (δ / (2 * (L + 1)) + 1 / (8 * N * (δ / (2 * (L + 1))) ^ 2)) ≤ δ := by
  have hS : 0 < L + 1 := by linarith
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (L + 1) ^ 3 ≤ (N : ℝ) * δ ^ 3 :=
    (div_le_iff₀ (pow_pos hδ 3)).mp hcut
  have hfirst : L * δ / (2 * (L + 1)) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hsecond : L * (L + 1) ^ 2 / (2 * N * δ ^ 2) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      L * (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by nlinarith [sq_nonneg (L + 1)]
      _ ≤ (N : ℝ) * δ ^ 3 := hpow
      _ = δ / 2 * (2 * N * δ ^ 2) := by ring
  have heq : L * (δ / (2 * (L + 1)) + 1 / (8 * N * (δ / (2 * (L + 1))) ^ 2)) =
      L * δ / (2 * (L + 1)) + L * (L + 1) ^ 2 / (2 * N * δ ^ 2) := by
    field_simp [ne_of_gt hS, ne_of_gt hδ, ne_of_gt hNr]
    ring
  rw [heq]
  linarith

theorem exists_fejer_cutoff {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ (L + 1) ^ 3 / δ ^ 3 ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (L + 1) ^ 3 / δ ^ 3 + 2 := by
  let R := (L + 1) ^ 3 / δ ^ 3
  refine ⟨⌈R⌉₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.le_ceil R
    push_cast
    linarith
  · have h := Nat.ceil_lt_add_one (show 0 ≤ R by dsimp [R]; positivity)
    push_cast
    linarith

theorem fejer_cutoff_bound {L δ p : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hLp : L ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    (L + 1) ^ 3 / δ ^ 3 + 2 ≤ Real.exp ((p + 2) ^ 4) := by
  have hexp : 1 ≤ Real.exp p := Real.one_le_exp hp
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hS : L + 1 ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    nlinarith
  have hR : (L + 1) ^ 3 / δ ^ 3 ≤ Real.exp (6 * p + 3) := by
    calc
      _ = (L + 1) ^ 3 * (δ⁻¹) ^ 3 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (Real.exp (p + 1)) ^ 3 * (Real.exp p) ^ 3 := by gcongr
      _ = Real.exp (6 * p + 3) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hbase : 1 ≤ Real.exp (6 * p + 3) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp (6 * p + 3) * Real.exp 2 := by nlinarith
    _ = Real.exp (6 * p + 5) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ 4) := by
      apply Real.exp_le_exp.mpr
      have hsq : 4 ≤ (p + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg p, mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (p + 2))]

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X : Type*} [AddAction Circle X]

noncomputable def fejerComponent (N : ℕ) (h : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  (fejerCoefficient N h : ℂ) * circleFourierComponent (-h) f x

theorem fejerComponent_vadd (N : ℕ) (h : ℤ) (f : X → ℂ) (a : Circle) (x : X) :
    fejerComponent N h f (a +ᵥ x) = character ((-h) • a) * fejerComponent N h f x := by
  unfold fejerComponent
  rw [circleFourierComponent_vadd]
  ring

theorem norm_fejerComponent_le {N : ℕ} (hN : 0 < N) (h : ℤ) {f : X → ℂ} {B : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖fejerComponent N h f x‖ ≤ B := by
  unfold fejerComponent
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerCoefficient_nonneg N h)]
  exact (mul_le_mul (fejerCoefficient_le_one hN h) (norm_circleFourierComponent_le (-h) f hf x)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable [PseudoMetricSpace X] [ContinuousVAdd Circle X]

theorem lipschitz_fejerComponent {N : ℕ} (hN : 0 < N) (h : ℤ) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (fejerComponent N h f) := by
  have hc := lipschitz_circleFourierComponent (-h) hf hact
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold fejerComponent
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejerCoefficient_nonneg N h), ← dist_eq_norm]
  exact (mul_le_mul (fejerCoefficient_le_one hN h) (hc.dist_le_mul x y)
    dist_nonneg zero_le_one).trans_eq (one_mul _)

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_fejerAverage_le {N : ℕ} (hN : 0 < N) (f : Circle → E) {B : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ B) : ‖fejerAverage N f‖ ≤ B := by
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun t : Circle => fejerPolynomial N t * B) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).mul continuous_const)
  have h := integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Circle => norm_nonneg (fejerPolynomial N t • f t))) hi
    (ae_of_all circleHaar (fun t : Circle => by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fejerPolynomial_nonneg N t)]
      exact mul_le_mul_of_nonneg_left (hf t) (fejerPolynomial_nonneg N t)))
  simpa only [integral_mul_const, integral_fejerPolynomial hN, one_mul] using h

theorem fejerAverage_sub (N : ℕ) {f g : Circle → E} (hf : Continuous f) (hg : Continuous g) :
    fejerAverage N (fun t => f t - g t) = fejerAverage N f - fejerAverage N g := by
  unfold fejerAverage
  simp only [smul_sub]
  have hi : Integrable (fun t : Circle => fejerPolynomial N t • f t) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul hf)
  have hj : Integrable (fun t : Circle => fejerPolynomial N t • g t) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul hg)
  exact integral_sub hi hj

theorem norm_fejerAverage_sub_average_le {N : ℕ} (hN : 0 < N) {f g : Circle → E}
    (hf : Continuous f) (hg : Continuous g) {B : ℝ} (hfg : ∀ t, ‖f t - g t‖ ≤ B) :
    ‖fejerAverage N f - fejerAverage N g‖ ≤ B := by
  rw [← fejerAverage_sub N hf hg]
  exact norm_fejerAverage_le hN _ hfg

variable {X : Type*} [PseudoMetricSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

theorem lipschitz_circleFejerSum {N : ℕ} (hN : 0 < N) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (circleFejerSum N f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, circleFejerSum_eq_average N hf.continuous, circleFejerSum_eq_average N hf.continuous]
  have hx : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.continuous.comp (continuous_id.vadd continuous_const)
  have hy : Continuous (fun t : Circle => f (t +ᵥ y)) :=
    hf.continuous.comp (continuous_id.vadd continuous_const)
  apply norm_fejerAverage_sub_average_le hN hx hy
  intro t
  rw [← dist_eq_norm]
  exact (hf.dist_le_mul _ _).trans_eq (by rw [(hact t).dist_eq])

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

open scoped NNReal BigOperators

structure IsometricCircleAction (X : Type*) [PseudoMetricSpace X] where
  act : Circle → X → X
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ t u x, act (t + u) x = act t (act u x)
  continuous_act : Continuous (fun p : Circle × X => act p.1 p.2)
  isometry_act : ∀ t, Isometry (act t)

namespace IsometricCircleAction

variable {X : Type*} [PseudoMetricSpace X]

def toAddAction (A : IsometricCircleAction X) : AddAction Circle X where
  vadd := A.act
  zero_vadd := A.zero_act
  add_vadd := A.add_act

theorem toContinuousVAdd (A : IsometricCircleAction X) :
    letI := A.toAddAction
    ContinuousVAdd Circle X := by
  let := A.toAddAction
  exact ⟨A.continuous_act⟩

noncomputable def component (A : IsometricCircleAction X) (N : ℕ) (h : ℤ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  fejerComponent N h f

noncomputable def smooth (A : IsometricCircleAction X) (N : ℕ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  circleFejerSum N f

theorem smooth_eq_sum (A : IsometricCircleAction X) (N : ℕ) (f : X → ℂ) (x : X) :
    A.smooth N f x = ∑ h ∈ fejerFrequencies N, A.component N h f x := rfl

theorem component_character (A : IsometricCircleAction X) (N : ℕ) (h : ℤ) (f : X → ℂ)
    (t : Circle) (x : X) :
    A.component N h f (A.act t x) = character ((-h) • t) * A.component N h f x := by
  let := A.toAddAction
  exact fejerComponent_vadd N h f t x

theorem component_lipschitz (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (A.component N h f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact lipschitz_fejerComponent hN h hf A.isometry_act

theorem component_norm_le (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f : X → ℂ} {B : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖A.component N h f x‖ ≤ B := by
  let := A.toAddAction
  exact norm_fejerComponent_le hN h hf x

theorem smooth_lipschitz (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) : LipschitzWith L (A.smooth N f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact lipschitz_circleFejerSum hN hf A.isometry_act

theorem smooth_error (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} (hf : Continuous f) {O η : ℝ} (hO : 0 ≤ O) (hη : 0 < η)
    (ho : ∀ t x, ‖f (A.act t x) - f x‖ ≤ O * ‖t‖) (x : X) :
    ‖A.smooth N f x - f x‖ ≤ O * (η + 1 / (8 * N * η ^ 2)) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact circleFejerSum_approximation hN hf hO hη ho x

end IsometricCircleAction

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.TorusCircleActions ====
namespace OAI

section

namespace Erdos3.CircleFourier.IsometricCircleAction

open MeasureTheory

open scoped BigOperators

variable {X : Type*} [PseudoMetricSpace X]

def Commutes (A B : IsometricCircleAction X) : Prop :=
  ∀ t u x, A.act t (B.act u x) = B.act u (A.act t x)

theorem Commutes.symm {A B : IsometricCircleAction X} (h : A.Commutes B) : B.Commutes A :=
  fun t u x => (h u t x).symm

theorem component_equivariant (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    {f : X → ℂ} (g : X → X) (z : ℂ)
    (hg : ∀ t x, A.act t (g x) = g (A.act t x))
    (hf : ∀ x, f (g x) = z * f x) (x : X) :
    A.component N h f (g x) = z * A.component N h f x := by
  unfold component fejerComponent circleFourierComponent
  change (fejerCoefficient N h : ℂ) *
      (∫ t : Circle, character ((-(-h)) • t) * f (A.act t (g x)) ∂circleHaar) =
    z * ((fejerCoefficient N h : ℂ) *
      (∫ t : Circle, character ((-(-h)) • t) * f (A.act t x) ∂circleHaar))
  have heq : (∫ t : Circle, character ((-(-h)) • t) * f (A.act t (g x)) ∂circleHaar) =
      z * (∫ t : Circle, character ((-(-h)) • t) * f (A.act t x) ∂circleHaar) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hg, hf]
    ring
  rw [heq]
  ring

theorem component_preserves_character (A B : IsometricCircleAction X) (hAB : A.Commutes B)
    (N : ℕ) (h n : ℤ) {f : X → ℂ}
    (hf : ∀ t x, f (B.act t x) = character (n • t) * f x) (t : Circle) (x : X) :
    A.component N h f (B.act t x) = character (n • t) * A.component N h f x :=
  A.component_equivariant N h (B.act t) (character (n • t)) (fun u x => hAB u t x) (hf t) x

theorem component_sum {ι : Type*} (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (x : X) :
    A.component N h (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, A.component N h (f i) x := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  unfold component fejerComponent circleFourierComponent
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.mul_sum s _ _
  · intro i hi
    exact integrable_circleFourierComponent (-h) (hf i hi) x

end Erdos3.CircleFourier.IsometricCircleAction

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
  [AddAction (ι → Circle) X] [ContinuousVAdd (ι → Circle) X]

def torusCoordinateAction (hact : ∀ t : ι → Circle, Isometry (fun x : X => t +ᵥ x))
    (i : ι) : IsometricCircleAction X where
  act t x := (Pi.single i t : ι → Circle) +ᵥ x
  zero_act x := by simp
  add_act t u x := by simp only [Pi.single_add, add_vadd]
  continuous_act := by
    have hs : Continuous (fun p : Circle × X => (Pi.single i p.1 : ι → Circle)) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j
        simpa only [Pi.single_eq_same] using (continuous_fst : Continuous (fun p : Circle × X => p.1))
      · simpa only [Pi.single_eq_of_ne h] using
          (continuous_const : Continuous (fun _p : Circle × X => (0 : Circle)))
    exact hs.vadd continuous_snd
  isometry_act t := hact (Pi.single i t)

omit [Fintype ι] in
theorem torusCoordinateAction_commutes
    (hact : ∀ t : ι → Circle, Isometry (fun x : X => t +ᵥ x)) (i j : ι) :
    (torusCoordinateAction hact i).Commutes (torusCoordinateAction hact j) := by
  intro t u x
  change (Pi.single i t : ι → Circle) +ᵥ ((Pi.single j u : ι → Circle) +ᵥ x) =
    (Pi.single j u : ι → Circle) +ᵥ ((Pi.single i t : ι → Circle) +ᵥ x)
  rw [← add_vadd, ← add_vadd, add_comm]

omit [PseudoMetricSpace X] [ContinuousVAdd (ι → Circle) X] in

theorem torus_character_of_coordinate_characters (f : X → ℂ) (n : ι → ℤ)
    (hf : ∀ (i : ι) (t : Circle) x,
      f ((Pi.single i t : ι → Circle) +ᵥ x) = character (n i • t) * f x)
    (t : ι → Circle) (x : X) :
    f (t +ᵥ x) = (∏ i, character (n i • t i)) * f x := by
  have hs (s : Finset ι) : ∀ x, f ((∑ i ∈ s, Pi.single i (t i) : ι → Circle) +ᵥ x) =
      (∏ i ∈ s, character (n i • t i)) * f x := by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | @insert i s hi ih =>
      intro x
      rw [Finset.sum_insert hi, add_vadd, hf, ih, Finset.prod_insert hi, mul_assoc]
  simpa only [Finset.univ_sum_single] using hs Finset.univ x

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.FiniteDependentPMFBind ====
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X : Type*} [Fintype X]

noncomputable def toPMF (p : FiniteProbabilityWeights X) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.total, ENNReal.ofReal_one])

@[simp] theorem toPMF_apply (p : FiniteProbabilityWeights X) (x : X) :
    p.toPMF x = ENNReal.ofReal (p.weight x) := rfl

end Erdos3.FiniteProbabilityWeights

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Probability.IntervalDivisorProbability ====
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

noncomputable def reweightPositive {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) : FiniteProbabilityWeights X :=
  ofPositiveWeights (fun x => p.weight x * w x) (fun x => mul_nonneg (p.nonneg x) (hw x)) hm

theorem reweightPositive_weight {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) (x : X) :
    (p.reweightPositive w hw hm).weight x = p.weight x * w x / p.mean w := rfl

theorem reweightPositive_mean {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : 0 < p.mean w) (f : X → ℝ) :
    (p.reweightPositive w hw hm).mean f = p.mean (fun x => w x * f x) / p.mean w := by
  simp only [mean, reweightPositive_weight, div_mul_eq_mul_div, mul_assoc, Finset.sum_div]

end Erdos3.FiniteProbabilityWeights

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.InteriorIntervalCutoff ====
namespace OAI

section

namespace Erdos3

theorem abs_sub_le_of_circle_dist_from_interior_center {x c δ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (x : UnitAddCircle) (c : UnitAddCircle) ≤ δ) :
    |x - c| ≤ δ := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
  have hxc : |x - c| < 1 - δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : |(round (x - c) : ℝ)| ≤ |x - c - (round (x - c) : ℝ)| + |x - c| := by
    calc
      _ = |((round (x - c) : ℝ) - (x - c)) + (x - c)| := by ring_nf
      _ ≤ |(round (x - c) : ℝ) - (x - c)| + |x - c| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (round (x - c) : ℝ) (x - c)]
  have hzlt : |(round (x - c) : ℝ)| < 1 := by linarith
  have hzlo : (-1 : ℤ) < round (x - c) := by exact_mod_cast (abs_lt.mp hzlt).1
  have hzhi : round (x - c) < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hzlt).2
  have hz0 : round (x - c) = 0 := by omega
  simpa only [hz0, Int.cast_zero, sub_zero] using hdist

theorem residue_fraction_mem_unit_interval {N : ℕ} [NeZero N] (x : ZMod N) :
    0 ≤ (x.val : ℝ) / N ∧ (x.val : ℝ) / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast x.val_lt.le)⟩

theorem residue_fraction_close_to_interior_center {N : ℕ} [NeZero N]
    (x : ZMod N) {c δ : ℝ} (hc : δ < c ∧ c < 1 - δ)
    (hdist : dist (ZMod.toAddCircle x) (c : UnitAddCircle) ≤ δ) :
    |(x.val : ℝ) / N - c| ≤ δ := by
  rw [ZMod.toAddCircle_apply] at hdist
  exact abs_sub_le_of_circle_dist_from_interior_center (residue_fraction_mem_unit_interval x) hc hdist

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.SimultaneousDirichlet ====
namespace OAI

section

namespace Erdos3

noncomputable def fractionalPartBin (Q : ℕ) (hQ : 0 < Q) (x : ℝ) : Fin Q :=
  ⟨⌊(Q : ℝ) * Int.fract x⌋₊, by
    apply (Nat.floor_lt' hQ.ne').mpr
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hQR⟩

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.UniformCommutingCircleDecomposition ====
namespace OAI

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def iteratedCircleSmooth (N : ℕ) (A : α → IsometricCircleAction X) :
    List α → (X → ℂ) → X → ℂ
  | [], f => f
  | i :: is, f => (A i).smooth N (iteratedCircleSmooth N A is f)

theorem iteratedCircleSmooth_lipschitz {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith L (iteratedCircleSmooth N A is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).smooth_lipschitz hN ih

theorem iteratedCircleSmooth_error {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0} {ε : ℝ}
    (hf : LipschitzWith L f)
    (hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ x,
      ‖(A i).smooth N g x - g x‖ ≤ ε) (x : X) :
    ‖iteratedCircleSmooth N A is f x - f x‖ ≤ is.length * ε := by
  induction is with
  | nil => simp [iteratedCircleSmooth]
  | cons i is ih =>
    have ht := ih (fun j hj => hstep j (List.mem_cons_of_mem i hj))
    have hs := hstep i (List.mem_cons_self) (iteratedCircleSmooth N A is f)
      (iteratedCircleSmooth_lipschitz hN A is hf) x
    change ‖(A i).smooth N (iteratedCircleSmooth N A is f) x - f x‖ ≤ _
    calc
      _ ≤ ‖(A i).smooth N (iteratedCircleSmooth N A is f) x - iteratedCircleSmooth N A is f x‖ +
          ‖iteratedCircleSmooth N A is f x - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + is.length * ε := add_le_add hs ht
      _ = (i :: is).length * ε := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def iteratedCircleComponent (N : ℕ) (A : α → IsometricCircleAction X) :
    (is : List α) → (Fin is.length → ℤ) → (X → ℂ) → X → ℂ
  | [], _, f => f
  | i :: is, k, f => (A i).component N (k 0)
      (iteratedCircleComponent N A is (fun j => k j.succ) f)

theorem iteratedCircleComponent_lipschitz {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (iteratedCircleComponent N A is k f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).component_lipschitz hN (k 0) (ih (fun j => k j.succ))

theorem iteratedCircleComponent_norm_le {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f : X → ℂ} {B : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ B) :
    ∀ x, ‖iteratedCircleComponent N A is k f x‖ ≤ B := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).component_norm_le hN (k 0) (ih (fun j => k j.succ))

theorem iteratedCircleComponent_character (N : ℕ)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j)) (f : X → ℂ)
    (j : Fin is.length) : ∀ (t : Circle) x,
    iteratedCircleComponent N A is k f ((A (is.get j)).act t x) =
      character ((-k j) • t) * iteratedCircleComponent N A is k f x := by
  induction is with
  | nil => exact Fin.elim0 j
  | cons i is ih =>
    have ht : ∀ a ∈ is, ∀ b ∈ is, (A a).Commutes (A b) :=
      fun a ha b hb => hcomm a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    refine Fin.cases ?_ (fun q => ?_) j
    · exact (A i).component_character N (k 0) (iteratedCircleComponent N A is (fun q => k q.succ) f)
    · have hm : is.get q ∈ is := List.get_mem is q
      exact (A i).component_preserves_character (A (is.get q))
        (hcomm i (List.mem_cons_self) (is.get q) (List.mem_cons_of_mem i hm))
        N (k 0) (-(k q.succ)) (ih (fun r => k r.succ) ht q)

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

abbrev FejerChoice (N : ℕ) := ↥(fejerFrequencies N)

theorem sum_fin_tuple_cons {β : Type*} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℂ) :
    ∑ k, f k = ∑ b : β, ∑ k : Fin n → β, f (Fin.cons b k) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp f]
  exact Fintype.sum_prod_type _

variable {X α : Type*} [PseudoMetricSpace X]

theorem iteratedCircleSmooth_eq_sum {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : X) :
    iteratedCircleSmooth N A is f x =
      ∑ k : Fin is.length → FejerChoice N,
        iteratedCircleComponent N A is (fun j => (k j : ℤ)) f x := by
  classical
  induction is generalizing x with
  | nil => simp [iteratedCircleSmooth, iteratedCircleComponent]
  | cons i is ih =>
    have ht : iteratedCircleSmooth N A is f = fun y =>
        ∑ k : Fin is.length → FejerChoice N,
          iteratedCircleComponent N A is (fun j => (k j : ℤ)) f y := funext ih
    change (A i).smooth N (iteratedCircleSmooth N A is f) x = _
    rw [ht, (A i).smooth_eq_sum]
    apply Eq.trans ?_ (sum_fin_tuple_cons is.length (fun k : Fin (is.length + 1) → FejerChoice N =>
      iteratedCircleComponent N A (i :: is) (fun j => (k j : ℤ)) f x)).symm
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    rw [(A i).component_sum N (b : ℤ) Finset.univ
      (fun k : Fin is.length → FejerChoice N =>
        iteratedCircleComponent N A is (fun j => (k j : ℤ)) f)
      (fun k _ => (iteratedCircleComponent_lipschitz hN A is (fun j => (k j : ℤ)) hf).continuous) x]
    apply Finset.sum_congr rfl
    intro k _
    rfl

theorem card_fejerChoices (N d : ℕ) :
    Fintype.card (Fin d → FejerChoice N) ≤ N ^ (2 * d) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  apply (Nat.pow_le_pow_left (card_fejerFrequencies_le N) d).trans_eq
  rw [pow_mul]

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X α : Type*} [PseudoMetricSpace X]

theorem iteratedCircleComponent_equivariant (N : ℕ) (A : α → IsometricCircleAction X)
    (is : List α) (k : Fin is.length → ℤ) (g : X → X) (z : ℂ)
    (hg : ∀ i ∈ is, ∀ t x, (A i).act t (g x) = g ((A i).act t x))
    {f : X → ℂ} (hf : ∀ x, f (g x) = z * f x) :
    ∀ x, iteratedCircleComponent N A is k f (g x) = z * iteratedCircleComponent N A is k f x := by
  induction is with
  | nil => exact hf
  | cons i is ih =>
    exact (A i).component_equivariant N (k 0) g z (hg i List.mem_cons_self)
      (ih (fun j => k j.succ) (fun a ha => hg a (List.mem_cons_of_mem i ha)))

theorem exists_controlled_finite_circle_decomposition
    (A : α → IsometricCircleAction X) (is : List α)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j))
    (f : X → ℂ) (L B D : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ i ∈ is, ∀ (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (is.length : ℝ) ≤ p)
    (hLp : (L : ℝ) ≤ Real.exp p) (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) ∧
      (Fintype.card (Fin is.length → FejerChoice N) : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ k : Fin is.length → FejerChoice N,
        (∀ j, (|(k j : ℤ)| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
        LipschitzWith L (iteratedCircleComponent N A is (fun j => (k j : ℤ)) f) ∧
        (∀ x, ‖iteratedCircleComponent N A is (fun j => (k j : ℤ)) f x‖ ≤ B) ∧
        ∀ (j : Fin is.length) (t : Circle) x,
          iteratedCircleComponent N A is (fun r => (k r : ℤ)) f ((A (is.get j)).act t x) =
            character ((-(k j : ℤ)) • t) *
              iteratedCircleComponent N A is (fun r => (k r : ℤ)) f x) ∧
      ∀ x, ‖(∑ k : Fin is.length → FejerChoice N,
        iteratedCircleComponent N A is (fun j => (k j : ℤ)) f x) - f x‖ ≤ δ := by
  let O : ℝ := (L : ℝ) * D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (is.length + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hOp : O ≤ Real.exp (2 * p) := by
    calc
      O ≤ Real.exp p * Real.exp p := mul_le_mul hLp hDp D.coe_nonneg (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hεp : ε⁻¹ ≤ Real.exp (2 * p) := by
    have hlen : (is.length : ℝ) + 1 ≤ Real.exp p :=
      (by linarith : (is.length : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
    calc
      ε⁻¹ = ((is.length : ℝ) + 1) * δ⁻¹ := by dsimp [ε]; rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hlen hδp (inv_nonneg.mpr hδ.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨N, hN, hcut, hNb⟩ := exists_fejer_cutoff hO hε
  have hNe : (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) :=
    hNb.trans (fejer_cutoff_bound (by linarith : 0 ≤ 2 * p) hO hε hOp hεp)
  refine ⟨N, hN, hNe, ?_, ?_, ?_⟩
  · apply (Nat.cast_le.mpr (card_fejerChoices N is.length)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hNe _).trans
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))
  · intro k
    refine ⟨?_, iteratedCircleComponent_lipschitz hN A is _ hf,
      iteratedCircleComponent_norm_le hN A is _ hb, ?_⟩
    · intro j
      have hk : (|(k j : ℤ)| : ℝ) < N := by
        exact_mod_cast abs_lt_of_mem_fejerFrequencies (k j).property
      exact hk.le.trans hNe
    · exact fun j => iteratedCircleComponent_character N A is _ hcomm f j
  · intro x
    rw [← iteratedCircleSmooth_eq_sum hN A is hf x]
    have hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ y,
        ‖(A i).smooth N g y - g y‖ ≤ ε := by
      intro i hi g hg y
      have hη : 0 < ε / (2 * (O + 1)) := by positivity
      apply ((A i).smooth_error hN hg.continuous hO hη ?_ y).trans
        (fejer_error_le_of_cutoff hO hε hN hcut)
      intro t z
      rw [← dist_eq_norm]
      exact (hg.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (horbit i hi t z) L.coe_nonneg).trans_eq
        (by dsimp [O]; ring))
    apply (iteratedCircleSmooth_error hN A is hf hstep x).trans
    change (is.length : ℝ) * (δ / (is.length + 1)) ≤ δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

theorem exists_controlled_commuting_circle_decomposition
    (A : ι → IsometricCircleAction X) (hcomm : ∀ i j, (A i).Commutes (A j))
    (f : X → ℂ) (L B D : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ i (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hLp : (L : ℝ) ≤ Real.exp p) (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (ν : J → ι → ℤ) (v : J → X → ℂ),
      (Fintype.card J : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ j i, (|ν j i| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      (∀ j, LipschitzWith L (v j) ∧ (∀ x, ‖v j x‖ ≤ B)) ∧
      (∀ j i (t : Circle) x, v j ((A i).act t x) = character (ν j i • t) * v j x) ∧
      (∀ (g : X → X) (z : ℂ),
        (∀ i t x, (A i).act t (g x) = g ((A i).act t x)) →
        (∀ x, f (g x) = z * f x) → ∀ j x, v j (g x) = z * v j x) ∧
      ∀ x, ‖(∑ j, v j x) - f x‖ ≤ δ := by
  classical
  let is := (Finset.univ : Finset ι).toList
  have hd' : (is.length : ℝ) ≤ p := by simpa [is] using hd
  obtain ⟨N, _, _, hcard, hprops, herr⟩ := exists_controlled_finite_circle_decomposition A is
    (fun i _ j _ => hcomm i j) f L B D hf hb (fun i _ => horbit i)
    δ p hδ hp hd' hLp hDp hδp
  have hcover : ∀ i : ι, ∃ r : Fin is.length, is.get r = i := by
    intro i
    apply List.mem_iff_get.mp
    simp [is]
  choose index hindex using hcover
  let J := Fin is.length → FejerChoice N
  let ν : J → ι → ℤ := fun k i => -(k (index i) : ℤ)
  let v : J → X → ℂ := fun k => iteratedCircleComponent N A is (fun r => (k r : ℤ)) f
  refine ⟨J, inferInstance, ν, v, hcard, ?_, ?_, ?_, ?_, herr⟩
  · intro k i
    simpa only [ν, Int.cast_neg, abs_neg] using (hprops k).1 (index i)
  · intro k
    exact ⟨(hprops k).2.1, (hprops k).2.2.1⟩
  · intro k i t x
    have hi := (hprops k).2.2.2 (index i) t x
    rw [hindex i] at hi
    exact hi
  · intro g z hg hf k x
    exact iteratedCircleComponent_equivariant N A is (fun r => (k r : ℤ))
      g z (fun i _ => hg i) hf x

end Erdos3.CircleFourier

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.CRTConfigurationTorus ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def crtConfigurationEquiv {J : Type*} [Fintype J] (N : J → ℕ)
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ≃+ ((t : J × Bool) → ZMod (N t.1)) where
  toFun z t := if t.2 then ZMod.prodEquivPi N hN z.2 t.1 else ZMod.prodEquivPi N hN z.1 t.1
  invFun w := ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false)),
    (ZMod.prodEquivPi N hN).symm (fun j => w (j, true)))
  left_inv z := by
    apply Prod.ext
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.1) = z.1
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.1
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.2) = z.2
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.2
  right_inv w := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, true))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
  map_add' z v := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN (z.1 + v.1) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.1 v.1) j
    · change ZMod.prodEquivPi N hN (z.2 + v.2) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.2 v.2) j

noncomputable def crtConfigurationTorus {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) →+ ((J × Bool) → UnitAddCircle) where
  toFun z t := ZMod.toAddCircle (crtConfigurationEquiv N hN z t)
  map_zero' := by ext t; simp
  map_add' z v := by ext t; simp

theorem crt_configuration_expect {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
    [∀ j, NeZero (N j)] [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    (f : ((t : J × Bool) → ZMod (N t.1)) → ℝ) :
    (𝔼 z : ZMod (∏ j, N j) × ZMod (∏ j, N j), f (crtConfigurationEquiv N hN z)) = 𝔼 w, f w :=
  Fintype.expect_equiv (crtConfigurationEquiv N hN).toEquiv _ _ (fun _ => rfl)

noncomputable def crtConfigurationCharacter {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (frequency : J × Bool → ℤ) :
    AddChar (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ℂ where
  toFun z := ∏ t, CircleFourier.character (frequency t • crtConfigurationTorus N hN z t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z v := by
    simp only [map_add, Pi.add_apply, smul_add, CircleFourier.character_add, Finset.prod_mul_distrib]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.TorusCellBudget ====
namespace OAI

section

namespace Erdos3

theorem fractionalPartBin_center_error {q : ℕ} (hq : 0 < q) (x : ℝ) :
    |((fractionalPartBin q hq x).val : ℝ) / q - Int.fract x| ≤ 1 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((fractionalPartBin q hq x).val : ℝ) ≤ (q : ℝ) * Int.fract x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg x))
  have hhi : (q : ℝ) * Int.fract x < ((fractionalPartBin q hq x).val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : ((fractionalPartBin q hq x).val : ℝ) / q ≤ Int.fract x :=
    (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hlo)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  apply (le_div_iff₀ hqR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
  nlinarith

end Erdos3

end

section

namespace Erdos3

open CircleFourier

theorem circle_grid_cover {q : ℕ} (hq : 0 < q) (x : UnitAddCircle) :
    ∃ a : Fin q, dist x (((a.val : ℝ) / q : ℝ) : UnitAddCircle) ≤ 1 / (q : ℝ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  refine ⟨fractionalPartBin q hq r, ?_⟩
  calc
    _ = ‖((Int.fract r - (fractionalPartBin q hq r).val / (q : ℝ) : ℝ) : UnitAddCircle)‖ := by
      rw [dist_eq_norm, AddCircle.coe_sub, AddCircle.coe_fract]
      rfl
    _ ≤ |Int.fract r - (fractionalPartBin q hq r).val / (q : ℝ)| := by
      exact QuotientAddGroup.norm_mk_le_norm
    _ ≤ 1 / (q : ℝ) := by
      simpa only [abs_sub_comm] using fractionalPartBin_center_error hq r

end Erdos3

end

section

namespace Erdos3

open CircleFourier

open scoped NNReal

noncomputable def ambientTorusTent {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) : ℝ :=
  max 0 (1 - (q : ℝ) / 4 * ‖x‖)

theorem ambientTorusTent_range {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) :
    0 ≤ ambientTorusTent q x ∧ ambientTorusTent q x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h : 0 ≤ (q : ℝ) / 4 * ‖x‖ := by positivity
  linarith

theorem ambientTorusTent_ge_half {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) (hx : ‖x‖ ≤ 2 / (q : ℝ)) : 1 / 2 ≤ ambientTorusTent q x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := (le_div_iff₀ hq').mp hx
  apply le_trans _ (le_max_right _ _)
  nlinarith

theorem ambientTorusTent_support {J : Type*} [Fintype J] {q : ℕ} (hq : 0 < q)
    (x : J → UnitAddCircle) (hx : ambientTorusTent q x ≠ 0) : ‖x‖ < 4 / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < 1 - (q : ℝ) / 4 * ‖x‖ := by
    by_contra h
    exact hx (max_eq_left (by linarith))
  apply (lt_div_iff₀ hq').mpr
  nlinarith

theorem ambientTorusTent_lipschitz {J : Type*} [Fintype J] (q : ℕ) :
    LipschitzWith ((q : ℝ≥0) / 4) (ambientTorusTent (J := J) q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |max 0 (1 - (q : ℝ) / 4 * ‖x‖) - max 0 (1 - (q : ℝ) / 4 * ‖y‖)| ≤ _
  calc
    _ ≤ |(1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖)| := by
      rw [max_comm 0 _, max_comm 0 _]
      exact abs_max_sub_max_le_abs _ _ _
    _ = (q : ℝ) / 4 * |‖x‖ - ‖y‖| := by
      rw [show (1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖) =
        -((q : ℝ) / 4) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / 4)]
    _ ≤ _ := by
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, dist_eq_norm] using
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity : 0 ≤ (q : ℝ) / 4)

end Erdos3

end

section

namespace Erdos3

theorem residue_quotient_double_bound {N q : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    N ≤ 2 * q * (N / q) := by
  have hpos : 1 ≤ N / q := Nat.le_div_iff_mul_le hq |>.mpr (by simpa using hN)
  have hlt := Nat.lt_mul_div_succ N hq
  nlinarith

theorem exists_residue_circle_neighborhood_embedding {N q : ℕ} [NeZero N]
    (hq : 0 < q) (hN : q ≤ N) (c : UnitAddCircle) :
    ∃ e : Fin (N / q) ↪ ZMod N,
      ∀ a, dist (ZMod.toAddCircle (e a)) c ≤ 2 / (q : ℝ) := by
  obtain ⟨b, hb⟩ := circle_grid_cover (NeZero.pos N) c
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : N / q ≤ N := Nat.div_le_self N q
  let e : Fin (N / q) ↪ ZMod N :=
    ⟨fun a => (b.val : ZMod N) + a.val, by
      intro a a' h
      have hh : (a.val : ZMod N) = a'.val := add_left_cancel h
      have ha : a.val < N := a.isLt.trans_le hdiv
      have ha' : a'.val < N := a'.isLt.trans_le hdiv
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt ha'] at hv
      exact Fin.ext hv⟩
  refine ⟨e, fun a => ?_⟩
  have haq : (a.val : ℝ) * q ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right q a.isLt.le).trans (Nat.div_mul_le_self N q)
  have ha : (a.val : ℝ) / N ≤ 1 / q := by
    apply (div_le_div_iff₀ hNR hqR).mpr
    simpa only [one_mul] using haq
  have hd : dist (ZMod.toAddCircle (e a)) (ZMod.toAddCircle (b.val : ZMod N)) ≤
      (a.val : ℝ) / N := by
    change dist (ZMod.toAddCircle ((b.val : ZMod N) + (a.val : ZMod N))) _ ≤ _
    rw [map_add, dist_eq_norm, add_sub_cancel_left, ZMod.toAddCircle_natCast]
    calc
      _ ≤ ‖(a.val : ℝ) / N‖ := QuotientAddGroup.norm_mk_le_norm
      _ = _ := Real.norm_of_nonneg (by positivity)
  have hb' : dist (ZMod.toAddCircle (b.val : ZMod N)) c ≤ 1 / (N : ℝ) := by
    simpa only [ZMod.toAddCircle_natCast, dist_comm] using hb
  have hi : 1 / (N : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqR hqN
  exact (dist_triangle _ _ _).trans ((add_le_add (hd.trans ha) (hb'.trans hi)).trans
    (by ring_nf; exact le_rfl))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def centeredTorusTent {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : ℝ := ambientTorusTent q (x - c)

theorem centeredTorusTent_range {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : 0 ≤ centeredTorusTent q c x ∧ centeredTorusTent q c x ≤ 1 :=
  ambientTorusTent_range q (x - c)

theorem centeredTorusTent_lipschitz {J : Type*} [Fintype J] (q : ℕ)
    (c : J → UnitAddCircle) : LipschitzWith ((q : ℝ≥0) / 4) (centeredTorusTent q c) := by
  unfold centeredTorusTent
  simpa only [mul_one, Function.comp_def, sub_eq_add_neg] using
    (ambientTorusTent_lipschitz (J := J) q).comp (isometry_add_right (-c)).lipschitz

theorem centeredTorusTent_coordinate_support {J : Type*} [Fintype J] {q : ℕ}
    (hq : 0 < q) (c x : J → UnitAddCircle) (h : centeredTorusTent q c x ≠ 0) (j : J) :
    dist (x j) (c j) < 4 / (q : ℝ) := by
  have hnorm := ambientTorusTent_support hq (x - c) h
  calc
    dist (x j) (c j) = ‖(x - c) j‖ := dist_eq_norm _ _
    _ ≤ ‖x - c‖ := norm_le_pi_norm (x - c) j
    _ < _ := hnorm

theorem centeredTorusTent_residue_mean {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
    [∀ j, NeZero (N j)] {q : ℕ} (hq : 0 < q) (hN : ∀ j, q ≤ N j)
    (c : J → UnitAddCircle) :
    1 / (2 * (2 * (q : ℝ)) ^ Fintype.card J) ≤
      𝔼 u : (j : J) → ZMod (N j), centeredTorusTent q c (fun j => ZMod.toAddCircle (u j)) := by
  classical
  choose e he using fun j => exists_residue_circle_neighborhood_embedding hq (hN j) (c j)
  let E : ((j : J) → Fin (N j / q)) → ((j : J) → ZMod (N j)) := fun a j => e j (a j)
  have hinj : Function.Injective E := by
    intro a b h
    funext j
    exact (e j).injective (congrFun h j)
  let W : ((j : J) → ZMod (N j)) → ℝ :=
    fun u => centeredTorusTent q c (fun j => ZMod.toAddCircle (u j))
  have hhalf (a : (j : J) → Fin (N j / q)) : 1 / 2 ≤ W (E a) := by
    apply ambientTorusTent_ge_half hq
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa only [Pi.sub_apply, ← dist_eq_norm] using he j (a j)
  have hsum : (Fintype.card ((j : J) → Fin (N j / q)) : ℝ) / 2 ≤ ∑ u, W u := by
    have h : (∑ _a : (j : J) → Fin (N j / q), (1 / 2 : ℝ)) ≤ ∑ u, W u := by
      calc (∑ _a : (j : J) → Fin (N j / q), (1 / 2 : ℝ)) ≤ ∑ a, W (E a) :=
            Finset.sum_le_sum (fun a _ => hhalf a)
        _ = ∑ u ∈ Finset.univ.image E, W u := (Finset.sum_image (fun a _ b _ hab => hinj hab)).symm
        _ ≤ ∑ u, W u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun u _ _ => (centeredTorusTent_range q c _).1)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] using h
  have hcard : (Fintype.card ((j : J) → ZMod (N j)) : ℝ) ≤
      (2 * (q : ℝ)) ^ Fintype.card J * (Fintype.card ((j : J) → Fin (N j / q)) : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin, Nat.cast_prod]
    calc
      (∏ j, (N j : ℝ)) ≤ ∏ j, 2 * (q : ℝ) * (N j / q : ℕ) := by
        apply Finset.prod_le_prod
        · intro j _; positivity
        · intro j _; exact_mod_cast residue_quotient_double_bound hq (hN j)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hd : (0 : ℝ) < Fintype.card ((j : J) → ZMod (N j)) := by
    exact_mod_cast Fintype.card_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Fintype.expect_eq_sum_div_card]
  change 1 / (2 * (2 * (q : ℝ)) ^ Fintype.card J) ≤ (∑ u, W u) / _
  apply (le_div_iff₀ hd).mpr
  calc
    _ = (Fintype.card ((j : J) → ZMod (N j)) : ℝ) /
        (2 * (2 * (q : ℝ)) ^ Fintype.card J) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (2 * (q : ℝ)) ^ Fintype.card J)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsum
        (by positivity : 0 ≤ 2 * (2 * (q : ℝ)) ^ Fintype.card J)]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Lattices.CRTProgressionVanishing ====
namespace OAI

section

namespace Erdos3

theorem progression_window_radius_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (16 * (k : ℝ)) ∧ 1 / (16 * (k : ℝ)) ≤ 1 / 16 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem residue_base_window_bound {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (x : ZMod N)
    (hx : dist (ZMod.toAddCircle x) ((1 / 4 : ℝ) : UnitAddCircle) ≤ 1 / (16 * (k : ℝ))) :
    2 * x.val < N := by
  obtain ⟨_, hr⟩ := progression_window_radius_bounds hk
  have hc : 1 / (16 * (k : ℝ)) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 - 1 / (16 * (k : ℝ)) := by
    constructor <;> linarith
  have he := residue_fraction_close_to_interior_center x hc hx
  have hfrac : (x.val : ℝ) / N < 1 / 2 := by linarith [(abs_le.mp he).2]
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hmul : 2 * (x.val : ℝ) < N := by linarith [(div_lt_iff₀ hNR).mp hfrac]
  exact_mod_cast hmul

theorem residue_step_window_bounds {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (d : ZMod N)
    (hd : dist (ZMod.toAddCircle d) ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) ≤
      1 / (16 * (k : ℝ))) :
    0 < d.val ∧ 2 * k * d.val < N := by
  obtain ⟨hr0, hr⟩ := progression_window_radius_bounds hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have heq : 1 / (4 * (k : ℝ)) = 4 * (1 / (16 * (k : ℝ))) := by ring
  have hc : 1 / (16 * (k : ℝ)) < 1 / (4 * (k : ℝ)) ∧
      1 / (4 * (k : ℝ)) < 1 - 1 / (16 * (k : ℝ)) := by
    rw [heq]
    constructor <;> linarith
  have he := residue_fraction_close_to_interior_center d hc hd
  have hf0 : 0 < (d.val : ℝ) / N := by rw [heq] at he; linarith [(abs_le.mp he).1]
  have heq' : 1 / (2 * (k : ℝ)) = 8 * (1 / (16 * (k : ℝ))) := by ring
  have hf1 : (d.val : ℝ) / N < 1 / (2 * (k : ℝ)) := by
    rw [heq] at he
    rw [heq']
    linarith [(abs_le.mp he).2]
  have hNR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  constructor
  · have h := (lt_div_iff₀ hNR).mp hf0
    simpa only [zero_mul, Nat.cast_pos] using h
  · have h := (div_lt_div_iff₀ hNR (by positivity : 0 < 2 * (k : ℝ))).mp hf1
    have hh : 2 * (k : ℝ) * d.val < N := by nlinarith
    exact_mod_cast hh

theorem residue_progression_val_of_windows {N k : ℕ} [NeZero N]
    (x d : ZMod N) (hx : 2 * x.val < N) (hd : 2 * k * d.val < N)
    {i : ℕ} (hi : i < k) :
    (x + (i : ZMod N) * d).val = x.val + i * d.val := by
  have hid : i * d.val ≤ k * d.val := Nat.mul_le_mul_right _ hi.le
  have hsum : x.val + i * d.val < N := by nlinarith
  have he : x + (i : ZMod N) * d = ((x.val + i * d.val : ℕ) : ZMod N) := by simp
  rw [he, ZMod.val_natCast_of_lt hsum]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def progressionTorusCenter {J : Type*} (k : ℕ) : J × Bool → UnitAddCircle :=
  fun t => if t.2 then ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) else ((1 / 4 : ℝ) : UnitAddCircle)

noncomputable def progressionTorusCutoff {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) : ℝ :=
  centeredTorusTent (64 * k) (progressionTorusCenter k) w

theorem progressionTorusCutoff_range {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) :
    0 ≤ progressionTorusCutoff k w ∧ progressionTorusCutoff k w ≤ 1 :=
  centeredTorusTent_range _ _ _

theorem progressionTorusCutoff_lipschitz {J : Type*} [Fintype J] (k : ℕ) :
    LipschitzWith (((64 * k : ℕ) : ℝ≥0) / 4) (progressionTorusCutoff (J := J) k) :=
  centeredTorusTent_lipschitz _ _

theorem progressionTorusCutoff_residue_support {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] {k : ℕ} (hk : 1 ≤ k)
    (u : (t : J × Bool) → ZMod (N t.1))
    (hu : progressionTorusCutoff k (fun t => ZMod.toAddCircle (u t)) ≠ 0) (j : J) :
    2 * (u (j, false)).val < N j ∧
      0 < (u (j, true)).val ∧ 2 * k * (u (j, true)).val < N j := by
  have hk0 : 0 < 64 * k := by omega
  have hr : 4 / ((64 * k : ℕ) : ℝ) = 1 / (16 * (k : ℝ)) := by push_cast; ring
  have hx := centeredTorusTent_coordinate_support hk0 (progressionTorusCenter k)
    (fun t => ZMod.toAddCircle (u t)) hu (j, false)
  have hd := centeredTorusTent_coordinate_support hk0 (progressionTorusCenter k)
    (fun t => ZMod.toAddCircle (u t)) hu (j, true)
  rw [hr] at hx hd
  simp only [progressionTorusCenter, Bool.false_eq_true, ↓reduceIte] at hx
  simp only [progressionTorusCenter, ↓reduceIte] at hd
  exact ⟨residue_base_window_bound hk _ hx.le, residue_step_window_bounds hk _ hd.le⟩

theorem progressionTorusCutoff_residue_mean {J : Type*} [Fintype J] [DecidableEq J]
    (N : J → ℕ) [∀ j, NeZero (N j)] {k : ℕ} (hk : 1 ≤ k) (hN : ∀ j, 64 * k ≤ N j) :
    1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)) ≤
      𝔼 u : (t : J × Bool) → ZMod (N t.1),
        progressionTorusCutoff k (fun t => ZMod.toAddCircle (u t)) := by
  have h := centeredTorusTent_residue_mean (fun t : J × Bool => N t.1)
    (show 0 < 64 * k by omega) (fun t => hN t.1) (progressionTorusCenter k)
  simpa only [progressionTorusCutoff, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, show (2 : ℝ) * (64 * (k : ℝ)) = 128 * k by ring] using h

noncomputable def crtProgressionWeight {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (k : ℕ)
    (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)) : ℝ :=
  progressionTorusCutoff k (crtConfigurationTorus N hN z)

theorem crtProgressionWeight_mean {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    {k : ℕ} (hk : 1 ≤ k) (hsize : ∀ j, 64 * k ≤ N j) :
    1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)) ≤
      𝔼 z, crtProgressionWeight N hN k z := by
  classical
  have he := crt_configuration_expect N hN
    (fun u => progressionTorusCutoff k (fun t => ZMod.toAddCircle (u t)))
  change (𝔼 z, crtProgressionWeight N hN k z) = _ at he
  rw [he]
  exact progressionTorusCutoff_residue_mean N hk hsize

theorem crtProgressionWeight_support {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) {k : ℕ} (hk : 1 ≤ k)
    (x d : ZMod (∏ j, N j)) (h : crtProgressionWeight N hN k (x, d) ≠ 0) :
    (∀ j, 0 < (ZMod.prodEquivPi N hN d j).val) ∧
    ∀ i : ℕ, i < k → ∀ j,
      (ZMod.prodEquivPi N hN (x + (i : ZMod (∏ j, N j)) * d) j).val =
        (ZMod.prodEquivPi N hN x j).val + i * (ZMod.prodEquivPi N hN d j).val := by
  have hb (j : J) := progressionTorusCutoff_residue_support N hk
    (crtConfigurationEquiv N hN (x, d)) h j
  change ∀ j, 2 * (ZMod.prodEquivPi N hN x j).val < N j ∧
    0 < (ZMod.prodEquivPi N hN d j).val ∧
      2 * k * (ZMod.prodEquivPi N hN d j).val < N j at hb
  refine ⟨fun j => (hb j).2.1, fun i hi j => ?_⟩
  have hv := residue_progression_val_of_windows (ZMod.prodEquivPi N hN x j)
    (ZMod.prodEquivPi N hN d j) (hb j).1 (hb j).2.2 hi
  simpa only [map_add, map_mul, map_natCast, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply] using hv

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def IntegerVectorAPFree {J : Type*} (A : Set (J → ℤ)) (k : ℕ) : Prop :=
  ∀ a d : J → ℤ, d ≠ 0 → ∃ i : Fin k, a + (i.val : ℤ) • d ∉ A

noncomputable def residueBoxIntegerPoint {J : Type*} (N : J → ℕ)
    (u : (j : J) → ZMod (N j)) : J → ℤ := fun j => (u j).val

theorem crtProgressionWeight_mul_prod_eq_zero {J : Type*} [Fintype J] [Nonempty J]
    (N : J → ℕ) [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    {k : ℕ} (hk : 1 ≤ k) (f : ((j : J) → ZMod (N j)) → ℝ)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k)
    (x d : ZMod (∏ j, N j)) :
    crtProgressionWeight N hN k (x, d) *
      (∏ i : Fin k, f (ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d))) = 0 := by
  classical
  by_cases hw : crtProgressionWeight N hN k (x, d) = 0
  · rw [hw, zero_mul]
  obtain ⟨hstep, hval⟩ := crtProgressionWeight_support N hN hk x d hw
  let a := residueBoxIntegerPoint N (ZMod.prodEquivPi N hN x)
  let b := residueBoxIntegerPoint N (ZMod.prodEquivPi N hN d)
  have hb : b ≠ 0 := by
    intro h
    let j : J := Classical.choice inferInstance
    have hj : b j = 0 := congrFun h j
    have hpos : (0 : ℤ) < b j := by
      dsimp [b, residueBoxIntegerPoint]
      exact_mod_cast hstep j
    omega
  obtain ⟨i, hi⟩ := hfree a b hb
  have hzero : f (ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d)) = 0 := by
    by_contra h
    apply hi
    refine ⟨ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d), h, ?_⟩
    funext j
    change ((ZMod.prodEquivPi N hN (x + (i.val : ZMod (∏ j, N j)) * d) j).val : ℤ) =
      ((ZMod.prodEquivPi N hN x j).val : ℤ) + (i.val : ℤ) * (ZMod.prodEquivPi N hN d j).val
    exact_mod_cast hval i.val i.isLt j
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.CanonicalDensityFourier ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_ambient_torus_fourier_approximation {J : Type*} [Fintype J]
    (f : (J → UnitAddCircle) → ℂ) (L B : ℝ≥0) (hf : LipschitzWith L f)
    (hB : ∀ x, ‖f x‖ ≤ B) {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hJ : (Fintype.card J : ℝ) ≤ P) (hL : (L : ℝ) ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j, |(frequency a j : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * B ∧
      ∀ x, ‖f x - ∑ a, c a * ∏ j, CircleFourier.character (frequency a j • x j)‖ ≤ δ := by
  classical
  have hact : ∀ t : J → UnitAddCircle, Isometry (fun x : J → UnitAddCircle => t +ᵥ x) :=
    fun t => isometry_add_left t
  let A := CircleFourier.torusCoordinateAction hact
  have horbit : ∀ i (t : UnitAddCircle) x, dist ((A i).act t x) x ≤ (1 : ℝ≥0) * ‖t‖ := by
    intro i t x
    change dist ((Pi.single i t : J → UnitAddCircle) + x) x ≤ (1 : ℝ) * ‖t‖
    rw [one_mul, dist_eq_norm, add_sub_cancel_right]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr
    intro j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  obtain ⟨F, inst, frequency, v, hcard, hfrequency, hv, hchar, _, herr⟩ :=
    CircleFourier.exists_controlled_commuting_circle_decomposition A
      (CircleFourier.torusCoordinateAction_commutes hact) f L B 1 hf hB horbit δ P hδ hP hJ hL
      (by simpa using Real.one_le_exp hP) hδP
  let _ := inst
  have he (a : F) (x : J → UnitAddCircle) :
      v a x = (∏ j, CircleFourier.character (frequency a j • x j)) * v a 0 := by
    have hc : ∀ i (t : UnitAddCircle) z,
        v a ((Pi.single i t : J → UnitAddCircle) +ᵥ z) = CircleFourier.character (frequency a i • t) * v a z :=
      fun i t z => hchar a i t z
    have hh := CircleFourier.torus_character_of_coordinate_characters (v a) (frequency a) hc x 0
    change v a (x + 0) = _ at hh
    simpa only [add_zero] using hh
  refine ⟨F, inst, frequency, fun a => v a 0, hcard, hfrequency, ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : F, (B : ℝ) := Finset.sum_le_sum (fun a _ => (hv a).2 0)
      _ = (Fintype.card F : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard B.coe_nonneg
  · intro x
    have hs : (∑ a, v a x) = ∑ a, v a 0 * ∏ j, CircleFourier.character (frequency a j • x j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [he a x, mul_comm]
    simpa only [hs, norm_sub_rev] using herr x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_crtProgressionWeight_fourier {J : Type*} [Fintype J]
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J × Bool → ℤ) (c : F → ℂ),
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
        (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)),
        ‖(crtProgressionWeight N hN k z : ℂ) -
          ∑ a, c a * crtConfigurationCharacter N hN (frequency a) z‖ ≤ δ := by
  let L : ℝ≥0 := ((64 * k : ℕ) : ℝ≥0) / 4
  let f : ((J × Bool) → UnitAddCircle) → ℂ := fun w => (progressionTorusCutoff k w : ℂ)
  have hf : LipschitzWith L f := by
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitz.comp (progressionTorusCutoff_lipschitz (J := J) k)
  have hB : ∀ w, ‖f w‖ ≤ (1 : ℝ≥0) := by
    intro w
    simpa only [f, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (progressionTorusCutoff_range k w).1, NNReal.coe_one] using
      (progressionTorusCutoff_range k w).2
  let P : ℝ := Fintype.card (J × Bool) + L + δ⁻¹
  have hi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hc : (0 : ℝ) ≤ Fintype.card (J × Bool) := Nat.cast_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ : (Fintype.card (J × Bool) : ℝ) ≤ P := by dsimp [P]; linarith [L.coe_nonneg]
  have hL : (L : ℝ) ≤ Real.exp P := by
    have he := Real.add_one_le_exp P
    dsimp [P] at he
    linarith
  have hδP : δ⁻¹ ≤ Real.exp P := by
    have he := Real.add_one_le_exp P
    dsimp [P] at he
    linarith [L.coe_nonneg]
  obtain ⟨F, inst, frequency, c, _, _, _, happ⟩ :=
    exists_ambient_torus_fourier_approximation f L 1 hf hB hδ hP hJ hL hδP
  refine ⟨F, inst, frequency, c, ?_⟩
  intro N _ hN z
  exact happ (crtConfigurationTorus N hN z)

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.AnchoredReferenceDomination ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

namespace FiniteProbabilityWeights

theorem mean_finset_expect {X Z : Type*} [Fintype Z] (p : FiniteProbabilityWeights Z)
    (A : Finset X) (f : Z → X → ℝ) :
    p.mean (fun z => 𝔼 x ∈ A, f z x) = 𝔼 x ∈ A, p.mean (fun z => f z x) := by
  unfold mean
  simp_rw [Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ _).symm

end FiniteProbabilityWeights

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Probability.BSGDensity ====
namespace OAI

section

section BSGCast

namespace NNRat

open scoped _root_.NNRat

variable {K : Type*} [DivisionRing K] [CharZero K]

@[simp] lemma cast_sub {p q : ℚ≥0} (h : p ≤ q) : (↑(q - p) : K) = q - p := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact tsub_add_cancel_of_le h

end NNRat

end BSGCast

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.PositiveWeightContradiction ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem weighted_comparison_of_uniform_approx {X : Type*} [Fintype X] [Nonempty X]
    (W H : X → ℂ) (F : X → ℝ) {eta B error : ℝ} (heta : 0 ≤ eta)
    (hF : ∀ x, 0 ≤ F x) (hmean : (𝔼 x, F x) ≤ B)
    (happrox : ∀ x, ‖W x - H x‖ ≤ eta)
    (hH : ‖(𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)‖ ≤ error) :
    ‖(𝔼 x, W x * (F x : ℂ)) - (𝔼 x, W x)‖ ≤ error + eta * (B + 1) := by
  have herror : ‖𝔼 x, (W x - H x) * ((F x : ℂ) - 1)‖ ≤ eta * (B + 1) := by
    calc
      _ ≤ 𝔼 x, ‖(W x - H x) * ((F x : ℂ) - 1)‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x, eta * (F x + 1) := by
        apply Finset.expect_le_expect
        intro x _
        have habs : |F x - 1| ≤ F x + 1 := abs_le.mpr ⟨by linarith [hF x], by linarith⟩
        have he : (F x : ℂ) - 1 = ((F x - 1 : ℝ) : ℂ) := by simp
        rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (happrox x) habs (abs_nonneg _) heta
      _ = eta * ((𝔼 x, F x) + 1) := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const]
      _ ≤ eta * (B + 1) := mul_le_mul_of_nonneg_left (add_le_add hmean le_rfl) heta
  have heq : (𝔼 x, W x * (F x : ℂ)) - (𝔼 x, W x) =
      ((𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)) +
        (𝔼 x, (W x - H x) * ((F x : ℂ) - 1)) := by
    calc
      _ = 𝔼 x, (W x * (F x : ℂ) - W x) := (Finset.expect_sub_distrib ..).symm
      _ = 𝔼 x, ((H x * (F x : ℂ) - H x) + (W x - H x) * ((F x : ℂ) - 1)) := by
        apply Finset.expect_congr rfl
        intro x _
        ring
      _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_sub_distrib]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hH herror)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem positive_weight_counting_contradiction {X : Type*} [Fintype X] [Nonempty X]
    (W F : X → ℝ) (H : X → ℂ) {beta eta B error : ℝ}
    (hbeta : 0 < beta) (hW : beta ≤ 𝔼 x, W x) (hF : ∀ x, 0 ≤ F x)
    (hmean : (𝔼 x, F x) ≤ B) (hvanish : ∀ x, W x * F x = 0)
    (heta : 0 ≤ eta) (happrox : ∀ x, ‖(W x : ℂ) - H x‖ ≤ eta)
    (hcount : ‖(𝔼 x, H x * (F x : ℂ)) - (𝔼 x, H x)‖ ≤ error)
    (hsmall : error + eta * (B + 1) < beta) : False := by
  have h := weighted_comparison_of_uniform_approx (fun x => (W x : ℂ)) H F
    heta hF hmean happrox hcount
  have hv (x : X) : (W x : ℂ) * (F x : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, hvanish, Complex.ofReal_zero]
  simp only [hv, Fintype.expect_const, zero_sub, norm_neg, ← complex_ofReal_expect,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbeta.le.trans hW)] at h
  linarith

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.ComplexPositiveMasks ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

def complexMaskComponent (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

def complexMaskSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def complexPositiveMask (t : Bool × Bool) (z : ℂ) : ℝ :=
  (1 + complexMaskSign t.2 * complexMaskComponent t.1 z) / 2

def complexMaskCoefficient (t : Bool × Bool) : ℂ :=
  (complexMaskSign t.2 : ℂ) * (if t.1 then 1 else Complex.I)

theorem complexMaskComponent_abs_le (b : Bool) (z : ℂ) :
    |complexMaskComponent b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem complexPositiveMask_bounds (t : Bool × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ complexPositiveMask t z ∧ complexPositiveMask t z ≤ 1 := by
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have h : |complexMaskSign t.2 * complexMaskComponent t.1 z| ≤ 1 := by
    rw [abs_mul, hs, one_mul]
    exact (complexMaskComponent_abs_le t.1 z).trans hz
  obtain ⟨hl, hu⟩ := abs_le.mp h
  dsimp [complexPositiveMask]
  constructor <;> linarith

theorem complexMaskCoefficient_norm (t : Bool × Bool) : ‖complexMaskCoefficient t‖ = 1 := by
  rcases t with ⟨b, c⟩
  cases b <;> cases c <;> norm_num [complexMaskCoefficient, complexMaskSign]

theorem complexPositiveMask_expansion (z : ℂ) :
    z = ∑ t : Bool × Bool, complexMaskCoefficient t * (complexPositiveMask t z : ℂ) := by
  apply Complex.ext <;>
    simp [Fintype.sum_prod_type, complexMaskCoefficient,
      complexPositiveMask, complexMaskSign, complexMaskComponent] <;> ring

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.FiniteProductSumEstimate ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_expect_product_sum_le {I J X : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype X]
    (c : I → J → ℂ) (A : I → J → X → ℂ) {error : ℝ}
    (hc : ∀ i j, ‖c i j‖ = 1)
    (hA : ∀ choice : I → J, ‖𝔼 x, ∏ i, A i (choice i) x‖ ≤ error) :
    ‖𝔼 x, ∏ i, ∑ j, c i j * A i j x‖ ≤ (Fintype.card J : ℝ) ^ Fintype.card I * error := by
  have he : (𝔼 x, ∏ i, ∑ j, c i j * A i j x) =
      ∑ choice : I → J, (∏ i, c i (choice i)) * (𝔼 x, ∏ i, A i (choice i) x) := by
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [he]
  calc
    _ ≤ ∑ choice : I → J, ‖(∏ i, c i (choice i)) * (𝔼 x, ∏ i, A i (choice i) x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _choice : I → J, error := by
      apply Finset.sum_le_sum
      intro choice _
      simpa only [norm_mul, norm_prod, hc, Finset.prod_const_one, one_mul] using hA choice
    _ = _ := by simp

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.FixedDensity.Energy ====
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  𝔼 x, f x

@[simp]
theorem mean_empty {α : Type*} [Fintype α] [IsEmpty α] (f : α → ℝ) :
    mean f = 0 := by
  simp [mean]

@[simp]
theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  exact Fintype.expect_const c

@[simp]
theorem mean_zero {α : Type*} [Fintype α] :
    mean (fun _ : α => (0 : ℝ)) = 0 := by
  simp [mean]

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem prod_mean
    {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β]
    (F : ι → β → ℝ) :
    (∏ i, mean (F i)) =
      mean (fun y : ι → β => ∏ i, F i (y i)) := by
  classical
  simp_rw [mean, Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp

end Erdos3.FixedDensity

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Linear.CountingKernelOuter ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingFeature (b t : ℝ) (sigma : Bool) (u : ℝ) : ℝ :=
  1 + (b + if sigma then t else -t) * (u - 1)

noncomputable def countingKernel (b u v : ℝ) : ℝ :=
  1 + b * (u + v - 2) + (2 * b ^ 2 - b) * (u - 1) * (v - 1)

noncomputable def positiveCountingKernel (b u v : ℝ) : ℝ := 1 - b + b * u * v

theorem countingFeature_pair (b t r u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b t sigma u * countingFeature b r sigma v) =
      1 + b * (u + v - 2) + (b ^ 2 + t * r) * (u - 1) * (v - 1) := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [countingFeature]
  ring

theorem countingFeature_opposite {b t : ℝ} (ht : t ^ 2 = b * (1 - b)) (u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b t sigma u * countingFeature b (-t) sigma v) =
      countingKernel b u v := by
  have hc : b ^ 2 + t * (-t) = 2 * b ^ 2 - b := by nlinarith
  rw [countingFeature_pair, hc]
  rfl

theorem countingFeature_same {b t : ℝ} (ht : t ^ 2 = b * (1 - b)) (u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b t sigma u * countingFeature b t sigma v) =
      positiveCountingKernel b u v := by
  have hc : b ^ 2 + t * t = b := by nlinarith
  rw [countingFeature_pair, hc]
  unfold positiveCountingKernel
  ring

theorem countingKernel_one (u v : ℝ) : countingKernel 1 u v = u * v := by
  unfold countingKernel
  ring

theorem countingKernel_quarter (u v : ℝ) :
    countingKernel (1 / 4) u v = 3 / 8 + (3 / 8) * u + (3 / 8) * v - (1 / 8) * u * v := by
  unfold countingKernel
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingFeatureProduct {I X : Type*} [Fintype I] [DecidableEq I]
    (b t : ℝ) (f : I → X → ℝ) (sigma : I → Bool) (x : X) : ℝ :=
  ∏ i, countingFeature b t (sigma i) (f i x)

noncomputable def countingKernelProductAverage {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] (b : ℝ) (f : I → X → ℝ) (g : I → Y → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, ∏ i, countingKernel b (f i x) (g i y)

noncomputable def positiveKernelGram {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (b : ℝ) (f : I → X → ℝ) : ℝ := 𝔼 x, 𝔼 y, ∏ i, positiveCountingKernel b (f i x) (f i y)

theorem countingFeatureProduct_pair {I X Y : Type*} [Fintype I] [DecidableEq I]
    (b t r : ℝ) (f : I → X → ℝ) (g : I → Y → ℝ) (x : X) (y : Y) :
    (𝔼 sigma : I → Bool, countingFeatureProduct b t f sigma x * countingFeatureProduct b r g sigma y) =
      ∏ i, (𝔼 sigma : Bool, countingFeature b t sigma (f i x) * countingFeature b r sigma (g i y)) := by
  classical
  simp only [countingFeatureProduct, ← Finset.prod_mul_distrib]
  exact (FixedDensity.prod_mean (fun i sigma => countingFeature b t sigma (f i x) *
    countingFeature b r sigma (g i y))).symm

theorem countingFeatureProduct_mean_pair {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] (b t r : ℝ)
    (f : I → X → ℝ) (g : I → Y → ℝ) :
    (𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) *
      (𝔼 y, countingFeatureProduct b r g sigma y)) =
      𝔼 x, 𝔼 y, ∏ i, (𝔼 sigma : Bool,
        countingFeature b t sigma (f i x) * countingFeature b r sigma (g i y)) := by
  simp_rw [Finset.expect_mul_expect]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact countingFeatureProduct_pair b t r f g x y

theorem countingKernelProductAverage_factorization {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] {b t : ℝ} (ht : t ^ 2 = b * (1 - b))
    (f : I → X → ℝ) (g : I → Y → ℝ) :
    countingKernelProductAverage b f g =
      𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) *
        (𝔼 y, countingFeatureProduct b (-t) g sigma y) := by
  simpa only [countingFeature_opposite ht, countingKernelProductAverage] using
    (countingFeatureProduct_mean_pair b t (-t) f g).symm

theorem countingFeatureProduct_square {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {b t : ℝ} (ht : t ^ 2 = b * (1 - b)) (f : I → X → ℝ) :
    (𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) ^ 2) = positiveKernelGram b f := by
  simpa only [pow_two, countingFeature_same ht, positiveKernelGram] using
    countingFeatureProduct_mean_pair b t t f f

theorem positiveKernelGram_nonneg {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (f : I → X → ℝ) : 0 ≤ positiveKernelGram b f := by
  rw [← countingFeatureProduct_square (Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))) f]
  exact Finset.expect_nonneg (fun _ _ => sq_nonneg _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingBernoulli {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    FiniteProbabilityWeights Bool where
  weight sigma := if sigma then b else 1 - b
  nonneg sigma := by cases sigma <;> simp <;> linarith
  total := by simp

theorem countingBernoulli_mean {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (u : ℝ) :
    (countingBernoulli hb hb1).mean (fun sigma => if sigma then u else 1) = 1 - b + b * u := by
  simpa [FiniteProbabilityWeights.mean, countingBernoulli] using add_comm (b * u) (1 - b)

theorem countingBernoulli_product {I : Type*} [Fintype I] [DecidableEq I]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (u : I → ℝ) :
    (FiniteProbabilityWeights.pi (fun _ : I => countingBernoulli hb hb1)).mean
      (fun choice => ∏ i, if choice i then u i else 1) = ∏ i, (1 - b + b * u i) := by
  rw [FiniteProbabilityWeights.mean_pi_product (fun _ : I => countingBernoulli hb hb1)
    (fun i sigma => if sigma then u i else 1)]
  simp only [countingBernoulli_mean]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem countingKernelProductAverage_outer_sq_le {I X Y Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (f : Z → I → X → ℝ) (g : Z → I → Y → ℝ) :
    (𝔼 z, countingKernelProductAverage b (f z) (g z)) ^ 2 ≤
      (𝔼 z, positiveKernelGram b (f z)) * (𝔼 z, positiveKernelGram b (g z)) := by
  let t := Real.sqrt (b * (1 - b))
  have ht : t ^ 2 = b * (1 - b) := Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))
  have hnt : (-t) ^ 2 = b * (1 - b) := by simpa only [neg_sq] using ht
  let U : Z × (I → Bool) → ℝ := fun q => 𝔼 x, countingFeatureProduct b t (f q.1) q.2 x
  let V : Z × (I → Bool) → ℝ := fun q => 𝔼 y, countingFeatureProduct b (-t) (g q.1) q.2 y
  have hleft : (𝔼 q, U q * V q) = 𝔼 z, countingKernelProductAverage b (f z) (g z) := by
    rw [expect_prod_split]
    simp only [U, V, ← countingKernelProductAverage_factorization ht]
  have hrightU : (𝔼 q, U q ^ 2) = 𝔼 z, positiveKernelGram b (f z) := by
    rw [expect_prod_split]
    simp only [U, countingFeatureProduct_square ht]
  have hrightV : (𝔼 q, V q ^ 2) = 𝔼 z, positiveKernelGram b (g z) := by
    rw [expect_prod_split]
    simp only [V, countingFeatureProduct_square hnt]
  simpa only [hleft, hrightU, hrightV] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ U V

theorem mean_positiveKernelGram_le_of_boolean_products {I X Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
    {b A : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (f : Z → I → X → ℝ)
    (h : ∀ choice : I → Bool,
      (𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then f z i x * f z i y else 1) ≤ A) :
    (𝔼 z, positiveKernelGram b (f z)) ≤ A := by
  classical
  let p := FiniteProbabilityWeights.pi (fun _ : I => countingBernoulli hb hb1)
  have hpoint (z : Z) (x y : X) : (∏ i, positiveCountingKernel b (f z i x) (f z i y)) =
      p.mean (fun choice => ∏ i, if choice i then f z i x * f z i y else 1) := by
    simpa only [positiveCountingKernel, mul_assoc] using
      (countingBernoulli_product hb hb1 (fun i => f z i x * f z i y)).symm
  calc
    (𝔼 z, positiveKernelGram b (f z)) =
        p.mean (fun choice => 𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then f z i x * f z i y else 1) := by
      simp only [positiveKernelGram, hpoint, FiniteProbabilityWeights.mean_finset_expect]
    _ ≤ p.mean (fun _ => A) := p.mean_mono h
    _ = A := p.mean_const A

theorem countingKernelProductAverage_outer_abs_le {I X Y Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
    {b A : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hA : 0 ≤ A)
    (f : Z → I → X → ℝ) (g : Z → I → Y → ℝ)
    (hf : ∀ choice : I → Bool,
      (𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then f z i x * f z i y else 1) ≤ A)
    (hg : ∀ choice : I → Bool,
      (𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then g z i x * g z i y else 1) ≤ A) :
    |𝔼 z, countingKernelProductAverage b (f z) (g z)| ≤ A := by
  have hsq := (countingKernelProductAverage_outer_sq_le hb hb1 f g).trans
    (mul_le_mul (mean_positiveKernelGram_le_of_boolean_products hb hb1 f hf)
      (mean_positiveKernelGram_le_of_boolean_products hb hb1 g hg)
      (Finset.expect_nonneg (fun z _ => positiveKernelGram_nonneg hb hb1 (g z))) hA)
  nlinarith [sq_abs (𝔼 z, countingKernelProductAverage b (f z) (g z)),
    abs_nonneg (𝔼 z, countingKernelProductAverage b (f z) (g z))]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.CountingDeficitDetection ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingKernelAverage {X : Type*} [Fintype X]
    (b : ℝ) (w f g : X → ℝ) : ℝ := 𝔼 x, w x * countingKernel b (f x) (g x)

theorem countingKernelAverage_one {X : Type*} [Fintype X] (w f g : X → ℝ) :
    countingKernelAverage 1 w f g = 𝔼 x, w x * f x * g x := by
  simp only [countingKernelAverage, countingKernel_one, mul_assoc]

theorem countingKernelAverage_quarter {X : Type*} [Fintype X] (w f g : X → ℝ) :
    countingKernelAverage (1 / 4) w f g =
      (3 / 8) * (𝔼 x, w x) + (3 / 8) * (𝔼 x, w x * f x) +
      (3 / 8) * (𝔼 x, w x * g x) - (1 / 8) * (𝔼 x, w x * f x * g x) := by
  have hpoint (x) : w x * countingKernel (1 / 4) (f x) (g x) =
      (3 / 8) * w x + (3 / 8) * (w x * f x) +
      (3 / 8) * (w x * g x) - (1 / 8) * (w x * f x * g x) := by
    rw [countingKernel_quarter]
    ring
  simp only [countingKernelAverage, hpoint, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect]

theorem quarterKernel_deficit_surplus {A00 A10 A01 A11 tau : ℝ}
    (h00 : |A00 - 1| ≤ tau / 18) (h10 : |A10 - 1| ≤ tau / 18)
    (h01 : |A01 - 1| ≤ tau / 18) (h11 : A11 < 1 - tau) :
    1 + tau / 16 < (3 / 8) * A00 + (3 / 8) * A10 + (3 / 8) * A01 - (1 / 8) * A11 := by
  obtain ⟨h00l, _⟩ := abs_le.mp h00
  obtain ⟨h10l, _⟩ := abs_le.mp h10
  obtain ⟨h01l, _⟩ := abs_le.mp h01
  linarith

theorem exists_countingKernel_surplus {X : Type*} [Fintype X] {tau : ℝ} (htau : 0 < tau)
    (w f g : X → ℝ) (h00 : |(𝔼 x, w x) - 1| ≤ tau / 18)
    (h10 : |(𝔼 x, w x * f x) - 1| ≤ tau / 18)
    (h01 : |(𝔼 x, w x * g x) - 1| ≤ tau / 18)
    (hbad : tau < |(𝔼 x, w x * f x * g x) - 1|) :
    ∃ b : ℝ, (b = 1 ∨ b = 1 / 4) ∧ 1 + tau / 16 < countingKernelAverage b w f g := by
  rcases lt_abs.mp hbad with hsurplus | hdeficit
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [countingKernelAverage_one]
    linarith
  · refine ⟨1 / 4, Or.inr rfl, ?_⟩
    rw [countingKernelAverage_quarter]
    exact quarterKernel_deficit_surplus h00 h10 h01 (by linarith)

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Linear.FiniteKernelCounting ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem subset_counting_error_scale {m n : ℕ} (hmn : m < n) {delta : ℝ} (hdelta : 0 ≤ delta) :
    (18 : ℝ) ^ m * delta ≤ ((18 : ℝ) ^ n * delta) / 18 := by
  calc
    (18 : ℝ) ^ m * delta = ((18 : ℝ) ^ (m + 1) * delta) / 18 := by rw [pow_succ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hdelta)
      (by norm_num)

theorem finite_products_near_one_of_kernel_bound {I X : Type*}
    [DecidableEq I] [Fintype X] [Nonempty X] (s : ℕ) {delta : ℝ} (hdelta : 0 < delta)
    (F : I → X → ℝ) (hmean : ∀ i, |(𝔼 x, F i x) - 1| ≤ delta)
    (hkernel : ∀ (S : Finset I), S.card ≤ s → ∀ i j : I, i ∉ S → j ∉ S → i ≠ j →
      ∀ b : ℝ, (b = 1 ∨ b = 1 / 4) →
        countingKernelAverage b (fun x => ∏ k ∈ S, F k x) (F i) (F j) ≤ 1 + delta / 16)
    (T : Finset I) (hT : T.card ≤ s + 2) :
    |(𝔼 x, ∏ i ∈ T, F i x) - 1| ≤ (18 : ℝ) ^ T.card * delta := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  rcases T.eq_empty_or_nonempty with rfl | hnonempty
  · simp only [Finset.prod_empty, Fintype.expect_const, sub_self, abs_zero,
      Finset.card_empty, pow_zero, one_mul]
    exact le_of_lt hdelta
  by_cases hsmall : T.card ≤ 1
  · obtain ⟨i, hi⟩ := hnonempty
    have heq : T = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => Finset.card_le_one.mp hsmall j hj i hi⟩
    rw [heq]
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one]
    exact (hmean i).trans (by linarith)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  let S := (T.erase i).erase j
  have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hSi : i ∉ S := by simp [S]
  have hSj : j ∉ S := by simp [S]
  have hSji : insert j S = T.erase i := Finset.insert_erase hj'
  have hSij : insert i S = T.erase j := by
    dsimp [S]
    rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, hi⟩)]
  have hform : T = insert i (insert j S) := by rw [hSji, Finset.insert_erase hi]
  have hScard : S.card ≤ s := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega
  have hproper (U : Finset I) (hU : U ⊂ T) :
      |(𝔼 x, ∏ k ∈ U, F k x) - 1| ≤ ((18 : ℝ) ^ T.card * delta) / 18 :=
    (ih U hU ((Finset.card_le_card (le_of_lt hU)).trans hT)).trans
      (subset_counting_error_scale (Finset.card_lt_card hU) (le_of_lt hdelta))
  have h00 := hproper S (lt_of_le_of_lt (Finset.erase_subset j (T.erase i))
    (Finset.erase_ssubset hi))
  have h10 : |(𝔼 x, (∏ k ∈ S, F k x) * F i x) - 1| ≤
      ((18 : ℝ) ^ T.card * delta) / 18 := by
    have h := hproper (insert i S) (by rw [hSij]; exact Finset.erase_ssubset hj)
    simpa only [Finset.prod_insert hSi, mul_comm] using h
  have h01 : |(𝔼 x, (∏ k ∈ S, F k x) * F j x) - 1| ≤
      ((18 : ℝ) ^ T.card * delta) / 18 := by
    have h := hproper (insert j S) (by rw [hSji]; exact Finset.erase_ssubset hi)
    simpa only [Finset.prod_insert hSj, mul_comm] using h
  have hprod (x : X) : (∏ k ∈ T, F k x) = (∏ k ∈ S, F k x) * F i x * F j x := by
    rw [hform, Finset.prod_insert (by simp [hij, hSi]), Finset.prod_insert hSj]
    ring
  by_contra! hbad
  simp only [hprod] at hbad
  obtain ⟨b, hb, hsurplus⟩ := exists_countingKernel_surplus
    (mul_pos (pow_pos (by norm_num) _) hdelta) (fun x => ∏ k ∈ S, F k x)
    (F i) (F j) h00 h10 h01 hbad
  have hu := hkernel S hScard i j hSi hSj hij b hb
  have hscale : delta ≤ (18 : ℝ) ^ T.card * delta := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1 : ℝ) ≤ 18 by norm_num)) (le_of_lt hdelta)
  linarith

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Sampling.PositiveGridFamily ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

abbrev PositiveGridVertex {j : ℕ} (a : Fin j → ℕ) := ∀ i, Fin (a i)

abbrev PositiveGridShifts {j : ℕ} (a : Fin j → ℕ) (G : Type*) := ∀ i, Fin (a i) → G

def positiveGridVolume {j : ℕ} (a : Fin j → ℕ) : ℕ := ∏ i, a i

noncomputable def positiveGridProduct {j : ℕ} (a : Fin j → ℕ) {G : Type*} [AddCommMonoid G]
    (f : PositiveGridVertex a → G → ℝ) (t : PositiveGridShifts a G) : ℝ :=
  ∏ b, f b (∑ i, t i (b i))

noncomputable def positiveGridMean {j : ℕ} (a : Fin j → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) : ℝ :=
  𝔼 t, positiveGridProduct a f t

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem prod_dependent_fin_cons {j : ℕ} {X : Fin (j + 1) → Type*} [∀ i, Fintype (X i)]
    {M : Type*} [CommMonoid M] (F : (∀ i, X i) → M) :
    (∏ x, F x) = ∏ y : ∀ i : Fin j, X i.succ, ∏ a : X 0, F (Fin.cons a y) := by
  calc
    _ = ∏ p : X 0 × (∀ i : Fin j, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by rw [Fintype.prod_prod_type, Finset.prod_comm]

theorem positiveGridMean_first_axis {j : ℕ} (a : Fin (j + 1) → ℕ) {G : Type*}
    [AddCommMonoid G] [Fintype G] (f : PositiveGridVertex a → G → ℝ) :
    positiveGridMean a f = 𝔼 t : Fin (a 0) → G,
      𝔼 u : PositiveGridShifts (fun i => a i.succ) G,
        positiveGridProduct a f (Fin.cons t u) := by
  exact expect_dependent_fin_cons (fun t => positiveGridProduct a f t)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rootGrid_product {R : Type*} [AddCommMonoid R] (r q l : ℕ)
    (F : Fin r → (Fin l → Fin q) → R → ℝ) (root : Fin r → R) (z : Fin l → Fin q → R) :
    positiveGridProduct (Fin.cons r (fun _ : Fin l => q))
      (fun beta => F (beta 0) (fun i => beta i.succ)) (Fin.cons root z) =
      ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, z a (beta a)) := by
  simp only [positiveGridProduct, prod_dependent_fin_cons, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rfl

theorem rootGrid_mean {R : Type*} [AddCommMonoid R] [Fintype R] (r q l : ℕ)
    (F : Fin r → (Fin l → Fin q) → R → ℝ) :
    positiveGridMean (Fin.cons r (fun _ : Fin l => q))
      (fun beta => F (beta 0) (fun i => beta i.succ)) =
      𝔼 z : Fin l → Fin q → R, 𝔼 root : Fin r → R,
        ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, z a (beta a)) := by
  rw [positiveGridMean_first_axis, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro root _
  exact rootGrid_product r q l F root z

theorem scaledRootGrid_mean {R : Type*} [CommRing R] [Fintype R] (r q l : ℕ)
    (coeff : Fin l → R) (hcoeff : ∀ i, IsUnit (coeff i))
    (F : Fin r → (Fin l → Fin q) → R → ℝ) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 root : Fin r → R,
      ∏ beta : Fin l → Fin q, ∏ j : Fin r, F j beta (root j + ∑ a, coeff a * z a (beta a))) =
      positiveGridMean (Fin.cons r (fun _ : Fin l => q))
        (fun beta => F (beta 0) (fun i => beta i.succ)) := by
  classical
  choose u hu using hcoeff
  let e : (Fin l → Fin q → R) ≃ (Fin l → Fin q → R) :=
    Equiv.piCongrRight (fun a => Equiv.piCongrRight (fun _ : Fin q => (u a).mulLeft))
  have he (z : Fin l → Fin q → R) (a : Fin l) (b : Fin q) : e z a b = coeff a * z a b := by
    change (u a : R) * z a b = coeff a * z a b
    rw [hu]
  rw [rootGrid_mean]
  apply Fintype.expect_equiv e
  intro z
  simp only [he]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.PivotStageBoundary ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_independent_product {G : Type*} [Fintype G] [Nonempty G]
    (q : ℕ) (f : G → ℝ) :
    (𝔼 t : Fin q → G, ∏ i, f (t i)) = (𝔼 x, f x) ^ q := by
  simpa [FixedDensity.mean] using (FixedDensity.prod_mean (fun _i : Fin q => f)).symm

theorem expect_common_shift_product {G : Type*} [AddGroup G] [Fintype G]
    (q : ℕ) (d : G) (f : G → ℝ) :
    (𝔼 t : Fin q → G, ∏ i, f (d + t i)) = (𝔼 x, f x) ^ q := by
  rw [expect_independent_product q (fun x => f (d + x))]
  congr 1
  apply Fintype.expect_equiv (Equiv.addLeft d)
  intro x
  rfl

theorem expect_pivot_change {R : Type*} [Ring R] [Fintype R]
    (p : R) (F : R → R → ℝ) :
    (𝔼 x, 𝔼 d, F x d) = 𝔼 w, 𝔼 d, F (w - p * d) d := by
  rw [Finset.expect_comm, Finset.expect_comm (Finset.univ : Finset R) (Finset.univ : Finset R)
    (fun w d => F (w - p * d) d)]
  apply Finset.expect_congr rfl
  intro d _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (-(p * d)))
  intro w
  change F (w - p * d) d = F (w + -(p * d)) d
  rw [sub_eq_add_neg]

theorem pivot_even_moment {R : Type*} [CommRing R] [Fintype R]
    (q : ℕ) (hq : Even q) (p : R) (H : R → R → ℝ) :
    (𝔼 x, 𝔼 d, 𝔼 t : Fin q → R, ∏ i, H (x - p * t i) (d + t i)) =
      𝔼 w, |𝔼 d, H (w - p * d) d| ^ q := by
  rw [expect_pivot_change p]
  apply Finset.expect_congr rfl
  intro w _
  have hpoint (d : R) :
      (𝔼 t : Fin q → R, ∏ i, H ((w - p * d) - p * t i) (d + t i)) =
        (𝔼 a, H (w - p * a) a) ^ q := by
    have heq (t : Fin q → R) (i : Fin q) :
        H ((w - p * d) - p * t i) (d + t i) = H (w - p * (d + t i)) (d + t i) := by
      congr 1
      ring
    simp_rw [heq]
    exact expect_common_shift_product q d (fun a => H (w - p * a) a)
  simp only [hpoint, Fintype.expect_const, hq.pow_abs]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem twoSlopeMap_bijective {R : Type*} [CommRing R] (a b : R) (hab : IsUnit (b - a)) :
    Function.Bijective (fun z : R × R => (z.1 + a * z.2, z.1 + b * z.2)) := by
  obtain ⟨u, hu⟩ := hab
  constructor
  · intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hd : (u : R) * x.2 = (u : R) * y.2 := by
      rw [hu]
      dsimp at h1 h2
      linear_combination h2 - h1
    have hxy : x.2 = y.2 := u.isUnit.mul_left_cancel hd
    apply Prod.ext
    · dsimp at h1
      rw [hxy] at h1
      exact add_right_cancel h1
    · exact hxy
  · rintro ⟨y, z⟩
    let d := (↑(u⁻¹) : R) * (z - y)
    refine ⟨(y - a * d, d), ?_⟩
    apply Prod.ext
    · dsimp
      ring
    · change y - a * d + b * d = z
      have hd : (b - a) * d = z - y := by
        rw [← hu]
        dsimp [d]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      linear_combination hd

theorem expect_two_slopes {R : Type*} [CommRing R] [Fintype R]
    (a b : R) (hab : IsUnit (b - a)) (F : R → R → ℝ) :
    (𝔼 x, 𝔼 d, F (x + a * d) (x + b * d)) = 𝔼 y, 𝔼 z, F y z := by
  let e := Equiv.ofBijective _ (twoSlopeMap_bijective a b hab)
  have h : (𝔼 q : R × R, F (q.1 + a * q.2) (q.1 + b * q.2)) =
      𝔼 q : R × R, F q.1 q.2 := by
    apply Fintype.expect_equiv e
    intro q
    rfl
  simpa only [expect_prod_split] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem FiniteProbabilityWeights.mean_pow_two_pow_le {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    p.mean f ^ (2 ^ n) ≤ p.mean (fun x => f x ^ (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (p.mean f ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (p.mean (fun x => f x ^ (2 ^ n))) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (p.mean_nonneg hf) _) ih 2
      _ ≤ p.mean (fun x => (f x ^ (2 ^ n)) ^ 2) := p.mean_square_le _
      _ = _ := by simp only [pow_succ, pow_mul]

theorem weighted_dyadic_holder {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (D F : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ x, 0 ≤ D x) (hcap : ∀ x, D x ≤ B) :
    |𝔼 x, D x * F x| ^ (2 ^ n) ≤
      (𝔼 x, D x) ^ (2 ^ n - 1) * B * (𝔼 x, |F x| ^ (2 ^ n)) := by
  have hq : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hq0 : 2 ^ n ≠ 0 := by positivity
  have hmean : 0 ≤ 𝔼 x, D x := Finset.expect_nonneg (fun x _ => hD x)
  by_cases hm : (𝔼 x, D x) = 0
  · have hsum : ∑ x, D x = 0 := by
      have h := Fintype.card_mul_expect D
      rw [hm, mul_zero] at h
      exact h.symm
    have hzero : ∀ x, D x = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hD y)).mp hsum x (Finset.mem_univ x)
    simp only [hzero, zero_mul, Fintype.expect_const, abs_zero, zero_pow hq0]
    positivity
  · have hmpos : 0 < 𝔼 x, D x := lt_of_le_of_ne hmean (Ne.symm hm)
    let p := FiniteProbabilityWeights.uniform X
    have hpm : 0 < p.mean D := by simpa only [p, FiniteProbabilityWeights.uniform_mean] using hmpos
    let w := p.reweightPositive D hD hpm
    have hnorm := w.mean_pow_two_pow_le n (fun x => |F x|) (fun x => abs_nonneg _)
    have hnorm' : ((𝔼 x, D x * |F x|) / (𝔼 x, D x)) ^ (2 ^ n) ≤
        (𝔼 x, D x * |F x| ^ (2 ^ n)) / (𝔼 x, D x) := by
      simpa only [w, FiniteProbabilityWeights.reweightPositive_mean, p,
        FiniteProbabilityWeights.uniform_mean] using hnorm
    rw [div_pow] at hnorm'
    have hweighted := (div_le_iff₀ (pow_pos hmpos (2 ^ n))).mp hnorm'
    have hfactor : (𝔼 x, D x) ^ (2 ^ n) = (𝔼 x, D x) ^ (2 ^ n - 1) * (𝔼 x, D x) := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    have hpoint (x : X) : |D x * F x| = D x * |F x| := by rw [abs_mul, abs_of_nonneg (hD x)]
    have habs : |𝔼 x, D x * F x| ≤ 𝔼 x, D x * |F x| := by
      simpa only [Real.norm_eq_abs, hpoint] using
        (RCLike.norm_expect_le (K := ℝ) (f := fun x => D x * F x))
    have hmoment : (𝔼 x, D x * |F x| ^ (2 ^ n)) ≤ B * (𝔼 x, |F x| ^ (2 ^ n)) := by
      calc
        _ ≤ 𝔼 x, B * |F x| ^ (2 ^ n) :=
          Finset.expect_le_expect (fun x _ => mul_le_mul_of_nonneg_right (hcap x) (pow_nonneg (abs_nonneg _) _))
        _ = _ := (Finset.mul_expect _ _ _).symm
    calc
      _ ≤ (𝔼 x, D x * |F x|) ^ (2 ^ n) := pow_le_pow_left₀ (abs_nonneg _) habs _
      _ ≤ ((𝔼 x, D x * |F x| ^ (2 ^ n)) / (𝔼 x, D x)) * (𝔼 x, D x) ^ (2 ^ n) := hweighted
      _ = (𝔼 x, D x) ^ (2 ^ n - 1) * (𝔼 x, D x * |F x| ^ (2 ^ n)) := by
        rw [hfactor]
        field_simp [hm]
      _ ≤ (𝔼 x, D x) ^ (2 ^ n - 1) * (B * (𝔼 x, |F x| ^ (2 ^ n))) :=
        mul_le_mul_of_nonneg_left hmoment (pow_nonneg hmean _)
      _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem expect_single_slope {R : Type*} [Ring R] [Fintype R] (a : R) (f : R → ℝ) :
    (𝔼 x, 𝔼 d, f (x + a * d)) = 𝔼 x, f x := by
  rw [Finset.expect_comm]
  have h (d : R) : (𝔼 x, f (x + a * d)) = 𝔼 x, f x := by
    apply Fintype.expect_equiv (Equiv.addRight (a * d))
    intro x
    rfl
  simp only [h, Fintype.expect_const]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def pivotCellForm {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (z : Fin l → Fin q → R) (x d : R) (beta : Fin l → Fin q) : R :=
  x + slope * d + ∑ a, (slope - v a) * z a (beta a)

noncomputable def pivotGridFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (x d : R) : ℝ :=
  ∏ beta : Fin l → Fin q, f (pivotCellForm v slope z x d beta)

noncomputable def pivotRootFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (w : R) : ℝ :=
  ∏ beta : Fin l → Fin q, f (w + ∑ a, (slope - v a) * z a (beta a))

noncomputable def pivotKernelFactor {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (a b : R) (parameter : ℝ) (f g : R → ℝ)
    (z : Fin l → Fin q → R) (x d : R) : ℝ :=
  ∏ beta : Fin l → Fin q, countingKernel parameter
    (f (pivotCellForm v a z x d beta)) (g (pivotCellForm v b z x d beta))

noncomputable def pivotStageIntegrand {I R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin l → Fin q → R) (x d : R) : ℝ :=
  (∏ i ∈ S, pivotGridFactor v (slopes i) (mu i) z x d) *
    pivotKernelFactor v a b parameter f g z x d

noncomputable def pivotStageCount {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) : ℝ :=
  𝔼 z : Fin l → Fin q → R, 𝔼 x, 𝔼 d, pivotStageIntegrand v S slopes mu a b parameter f g z x d

theorem pivotGridFactor_root {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (x d : R) :
    pivotGridFactor v slope f z x d = pivotRootFactor v slope f z (x + slope * d) := rfl

theorem pivotRootFactor_nonneg {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (hf : ∀ x, 0 ≤ f x)
    (z : Fin l → Fin q → R) (w : R) : 0 ≤ pivotRootFactor v slope f z w :=
  Finset.prod_nonneg (fun _ _ => hf _)

theorem pivotRootFactor_le_exp {R : Type*} [CommRing R] {l q : ℕ} {p : ℝ}
    (v : Fin l → R) (slope : R) (f : R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p)
    (z : Fin l → Fin q → R) (w : R) :
    pivotRootFactor v slope f z w ≤ Real.exp ((q ^ l : ℕ) * p) := by
  calc
    _ ≤ ∏ _beta : Fin l → Fin q, Real.exp p :=
      Finset.prod_le_prod (fun beta _ => (hf _).1) (fun beta _ => (hf _).2)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Real.exp_nat_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivot_weighted_dyadic_step {R Z : Type*} [CommRing R] [Fintype R]
    [Fintype Z] [Nonempty Z] (n : ℕ) (p : R) (D : Z → R → ℝ) (H : Z → R → R → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hD : ∀ z w, 0 ≤ D z w) (hcap : ∀ z w, D z w ≤ B) :
    |𝔼 z, 𝔼 x, 𝔼 d, D z (x + p * d) * H z x d| ^ (2 ^ (n + 1)) ≤
      (𝔼 z, 𝔼 w, D z w) ^ (2 ^ (n + 1) - 1) * B *
        (𝔼 z, 𝔼 x, 𝔼 d, 𝔼 t : Fin (2 ^ (n + 1)) → R, ∏ i, H z (x - p * t i) (d + t i)) := by
  have heven : Even (2 ^ (n + 1)) := by
    refine ⟨2 ^ n, ?_⟩
    rw [pow_succ]
    omega
  have hchange (z : Z) :
      (𝔼 x, 𝔼 d, D z (x + p * d) * H z x d) =
        𝔼 w, D z w * (𝔼 d, H z (w - p * d) d) := by
    rw [expect_pivot_change p]
    simp only [sub_add_cancel, ← Finset.mul_expect]
  let D' : Z × R → ℝ := fun u => D u.1 u.2
  let H' : Z × R → ℝ := fun u => 𝔼 d, H u.1 (u.2 - p * d) d
  have h := weighted_dyadic_holder (n + 1) D' H' hB (fun u => hD u.1 u.2) (fun u => hcap u.1 u.2)
  have hm (z : Z) := pivot_even_moment (2 ^ (n + 1)) heven p (H z)
  simpa only [D', H', expect_prod_split, hchange, hm] using h

end Erdos3

end

section

namespace Erdos3

def PivotCompatible {I R : Type*} [CommRing R] {l : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (a b : R) : Prop :=
  IsUnit (b - a) ∧
    (∀ i ∈ S, IsUnit (a - slopes i) ∧ IsUnit (b - slopes i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (slopes i - slopes j)) ∧
    (∀ j, IsUnit (a - v j) ∧ IsUnit (b - v j) ∧
      ∀ i ∈ S, IsUnit (slopes i - v j))

theorem PivotCompatible.cons_erase {I R : Type*} [DecidableEq I] [CommRing R] {l : ℕ}
    {v : Fin l → R} {S : Finset I} {slopes : I → R} {a b : R}
    (h : PivotCompatible v S slopes a b) {i : I} (hi : i ∈ S) :
    PivotCompatible (Fin.cons (slopes i) v) (S.erase i) slopes a b := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro j hj
    exact h.2.1 j (Finset.mem_of_mem_erase hj)
  · intro j hj k hk hjk
    exact h.2.2.1 j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨(h.2.1 i hi).1, (h.2.1 i hi).2, ?_⟩
      intro k hk
      exact h.2.2.1 k (Finset.mem_of_mem_erase hk) i hi (Finset.ne_of_mem_erase hk)
    · exact ⟨(h.2.2.2 j).1, (h.2.2.2 j).2.1,
        fun k hk => (h.2.2.2 j).2.2 k (Finset.mem_of_mem_erase hk)⟩

theorem pivotCompatible_zero {I R : Type*} [CommRing R]
    (v : Fin 0 → R) (S : Finset I) (slopes : I → R) (a b : R)
    (hab : IsUnit (b - a))
    (hends : ∀ i ∈ S, IsUnit (a - slopes i) ∧ IsUnit (b - slopes i))
    (hpairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (slopes i - slopes j)) :
    PivotCompatible v S slopes a b :=
  ⟨hab, hends, hpairs, fun j => Fin.elim0 j⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotCellForm_cons {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot slope : R) (z : Fin l → Fin q → R) (t : Fin q → R)
    (x d : R) (i : Fin q) (beta : Fin l → Fin q) :
    pivotCellForm (Fin.cons pivot v) slope (Fin.cons t z) x d (Fin.cons i beta) =
      pivotCellForm v slope z (x - pivot * t i) (d + t i) beta := by
  simp only [pivotCellForm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem pivotGridFactor_cons {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot slope : R) (f : R → ℝ) (z : Fin l → Fin q → R) (t : Fin q → R)
    (x d : R) :
    pivotGridFactor (Fin.cons pivot v) slope f (Fin.cons t z) x d =
      ∏ i : Fin q, pivotGridFactor v slope f z (x - pivot * t i) (d + t i) := by
  unfold pivotGridFactor
  rw [prod_dependent_fin_cons]
  simp only [pivotCellForm_cons]
  rw [Finset.prod_comm]

theorem pivotKernelFactor_cons {R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot a b : R) (parameter : ℝ) (f g : R → ℝ)
    (z : Fin l → Fin q → R) (t : Fin q → R) (x d : R) :
    pivotKernelFactor (Fin.cons pivot v) a b parameter f g (Fin.cons t z) x d =
      ∏ i : Fin q, pivotKernelFactor v a b parameter f g z (x - pivot * t i) (d + t i) := by
  unfold pivotKernelFactor
  rw [prod_dependent_fin_cons]
  simp only [pivotCellForm_cons]
  rw [Finset.prod_comm]

theorem pivotStageIntegrand_cons {I R : Type*} [CommRing R] {l q : ℕ}
    (v : Fin l → R) (pivot : R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin l → Fin q → R) (t : Fin q → R) (x d : R) :
    pivotStageIntegrand (Fin.cons pivot v) S slopes mu a b parameter f g (Fin.cons t z) x d =
      ∏ i : Fin q, pivotStageIntegrand v S slopes mu a b parameter f g z
        (x - pivot * t i) (d + t i) := by
  simp only [pivotStageIntegrand, pivotGridFactor_cons, pivotKernelFactor_cons, Finset.prod_mul_distrib]
  rw [Finset.prod_comm]

theorem pivotStageIntegrand_peel {I R : Type*} [DecidableEq I] [CommRing R] {l q : ℕ}
    (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin l → Fin q → R) (x d : R)
    {i : I} (hi : i ∈ S) :
    pivotStageIntegrand v S slopes mu a b parameter f g z x d =
      pivotRootFactor v (slopes i) (mu i) z (x + slopes i * d) *
        pivotStageIntegrand v (S.erase i) slopes mu a b parameter f g z x d := by
  unfold pivotStageIntegrand
  rw [← Finset.mul_prod_erase S _ hi, pivotGridFactor_root]
  ring

theorem pivotStageCount_cons {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (pivot : R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) :
    pivotStageCount (q := q) (Fin.cons pivot v) S slopes mu a b parameter f g =
      𝔼 z : Fin l → Fin q → R, 𝔼 x, 𝔼 d, 𝔼 t : Fin q → R,
        ∏ i : Fin q, pivotStageIntegrand v S slopes mu a b parameter f g z
          (x - pivot * t i) (d + t i) := by
  rw [pivotStageCount, expect_fin_cons]
  simp only [pivotStageIntegrand_cons]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotStageCount_step {I R : Type*} [DecidableEq I] [CommRing R] [Fintype R]
    {l : ℕ} (n : ℕ) (v : Fin l → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) {i : I} (hi : i ∈ S) {p : ℝ}
    (hmu : ∀ x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) :
    |pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g| ^ (2 ^ (n + 1)) ≤
      (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w, pivotRootFactor v (slopes i) (mu i) z w) ^
        (2 ^ (n + 1) - 1) * Real.exp (((2 ^ (n + 1)) ^ l : ℕ) * p) *
      pivotStageCount (q := 2 ^ (n + 1)) (Fin.cons (slopes i) v) (S.erase i) slopes mu a b parameter f g := by
  let D : (Fin l → Fin (2 ^ (n + 1)) → R) → R → ℝ := pivotRootFactor v (slopes i) (mu i)
  let H : (Fin l → Fin (2 ^ (n + 1)) → R) → R → R → ℝ :=
    pivotStageIntegrand v (S.erase i) slopes mu a b parameter f g
  have h := pivot_weighted_dyadic_step n (slopes i) D H (Real.exp_nonneg _)
    (fun z w => pivotRootFactor_nonneg v (slopes i) (mu i) (fun x => (hmu x).1) z w)
    (fun z w => pivotRootFactor_le_exp v (slopes i) (mu i) hmu z w)
  have hleft : (𝔼 z, 𝔼 x, 𝔼 d, D z (x + slopes i * d) * H z x d) =
      pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g := by
    unfold pivotStageCount
    apply Finset.expect_congr rfl
    intro z _
    apply Finset.expect_congr rfl
    intro x _
    apply Finset.expect_congr rfl
    intro d _
    exact (pivotStageIntegrand_peel v S slopes mu a b parameter f g z x d hi).symm
  have hright : (𝔼 z, 𝔼 x, 𝔼 d, 𝔼 t : Fin (2 ^ (n + 1)) → R,
      ∏ j, H z (x - slopes i * t j) (d + t j)) =
        pivotStageCount (q := 2 ^ (n + 1)) (Fin.cons (slopes i) v) (S.erase i) slopes mu a b parameter f g := by
    exact (pivotStageCount_cons v (slopes i) (S.erase i) slopes mu a b parameter f g).symm
  rw [hleft, hright] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotGridFactor_zero {R : Type*} [CommRing R] {q : ℕ}
    (v : Fin 0 → R) (slope : R) (f : R → ℝ) (z : Fin 0 → Fin q → R) (x d : R) :
    pivotGridFactor v slope f z x d = f (x + slope * d) := by
  unfold pivotGridFactor
  rw [Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp [pivotCellForm]

theorem pivotKernelFactor_zero {R : Type*} [CommRing R] {q : ℕ}
    (v : Fin 0 → R) (a b : R) (parameter : ℝ) (f g : R → ℝ) (z : Fin 0 → Fin q → R) (x d : R) :
    pivotKernelFactor v a b parameter f g z x d = countingKernel parameter (f (x + a * d)) (g (x + b * d)) := by
  unfold pivotKernelFactor
  rw [Fintype.prod_subsingleton _ (fun i => Fin.elim0 i)]
  simp [pivotCellForm]

theorem pivotStageCount_zero {I R : Type*} [CommRing R] [Fintype R] {q : ℕ}
    (v : Fin 0 → R) (S : Finset I) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) :
    pivotStageCount (q := q) v S slopes mu a b parameter f g =
      𝔼 x, 𝔼 d, (∏ i ∈ S, mu i (x + slopes i * d)) *
        countingKernel parameter (f (x + a * d)) (g (x + b * d)) := by
  simp only [pivotStageCount, pivotStageIntegrand, pivotGridFactor_zero,
    pivotKernelFactor_zero, Fintype.expect_const]

theorem pivotStageCount_terminal {I R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (hab : IsUnit (b - a)) (parameter : ℝ) (f g : R → ℝ) :
    pivotStageCount (q := q) v (∅ : Finset I) slopes mu a b parameter f g =
      𝔼 z : Fin l → Fin q → R, countingKernelProductAverage parameter
        (fun (beta : Fin l → Fin q) (u : R) => f (u + ∑ j, (a - v j) * z j (beta j)))
        (fun (beta : Fin l → Fin q) (w : R) => g (w + ∑ j, (b - v j) * z j (beta j))) := by
  simp only [pivotStageCount, pivotStageIntegrand, Finset.prod_empty, one_mul]
  apply Finset.expect_congr rfl
  intro z _
  exact expect_two_slopes a b hab (fun u w => ∏ beta : Fin l → Fin q,
    countingKernel parameter (f (u + ∑ j, (a - v j) * z j (beta j)))
      (g (w + ∑ j, (b - v j) * z j (beta j))))

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Sampling.PivotGridBounds ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem rootGrid_volume (r q l : ℕ) :
    positiveGridVolume (Fin.cons r (fun _ : Fin l => q)) = r * q ^ l := by
  simp [positiveGridVolume, Fin.prod_univ_succ]

theorem pivotRootFactor_mean_grid {R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (hunit : ∀ j, IsUnit (slope - v j)) (f : R → ℝ) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 w, pivotRootFactor v slope f z w) =
      positiveGridMean (Fin.cons 1 (fun _ : Fin l => q)) (fun _ => f) := by
  rw [← scaledRootGrid_mean 1 q l (fun j => slope - v j) hunit (fun _ _ => f)]
  apply Finset.expect_congr rfl
  intro z _
  symm
  rw [expect_fin_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.prod_univ_zero, mul_one,
    Fintype.expect_const, pivotRootFactor]

theorem pivot_boolean_product_mean_grid {R : Type*} [CommRing R] [Fintype R] {l q : ℕ}
    (v : Fin l → R) (slope : R) (hunit : ∀ j, IsUnit (slope - v j)) (f : R → ℝ)
    (choice : (Fin l → Fin q) → Bool) :
    (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
      if choice beta then
        f (u + ∑ j, (slope - v j) * z j (beta j)) *
        f (w + ∑ j, (slope - v j) * z j (beta j)) else 1) =
      positiveGridMean (Fin.cons 2 (fun _ : Fin l => q))
        (fun beta x => if choice (fun j => beta j.succ) then f x else 1) := by
  rw [← scaledRootGrid_mean 2 q l (fun j => slope - v j) hunit
    (fun _ beta x => if choice beta then f x else 1)]
  apply Finset.expect_congr rfl
  intro z _
  symm
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro u _
  rw [expect_fin_cons]
  apply Finset.expect_congr rfl
  intro w _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero, mul_one,
    Fintype.expect_const]
  apply Finset.prod_congr rfl
  intro beta _
  by_cases h : choice beta
  · simp only [h, ite_true]
  · simp only [h, Bool.false_eq_true, ite_false, mul_one]

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Dynamics.PivotNativeIteration ====
namespace OAI

section

namespace Erdos3

noncomputable def pivotIterationBound (q r m : ℕ) (p B : ℝ) : ℝ :=
  Real.exp ((r : ℝ) * p * m / q) * B ^ ((r + 2) * m)

theorem pivotIterationBound_nonneg (q r m : ℕ) (p : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ pivotIterationBound q r m p B :=
  mul_nonneg (Real.exp_nonneg _) (pow_nonneg hB _)

theorem pivotIterationBound_zero (q m : ℕ) (p B : ℝ) :
    pivotIterationBound q 0 m p B = B ^ (2 * m) := by
  simp [pivotIterationBound]

theorem pivotIterationBound_step {q : ℕ} (hq : 1 ≤ q) (r m : ℕ) (p : ℝ)
    {B : ℝ} (hB : 1 ≤ B) :
    (B ^ m) ^ (q - 1) * Real.exp ((m : ℝ) * p) *
        pivotIterationBound q r (q * m) p B ≤
      (pivotIterationBound q (r + 1) m p B) ^ q := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he : (m : ℝ) * p + r * p * (q * m) / q =
      q * (((r + 1 : ℕ) : ℝ) * p * m / q) := by
    push_cast
    field_simp [hq0]
    ring
  have hn : m * (q - 1) + (r + 2) * (q * m) ≤ ((r + 1 + 2) * m) * q := by
    have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hq
    nlinarith
  unfold pivotIterationBound
  simp only [Nat.cast_mul]
  rw [mul_pow, ← Real.exp_nat_mul]
  calc
    (B ^ m) ^ (q - 1) * Real.exp ((m : ℝ) * p) *
        (Real.exp ((r : ℝ) * p * (q * m) / q) * B ^ ((r + 2) * (q * m))) =
      (Real.exp ((m : ℝ) * p) * Real.exp ((r : ℝ) * p * (q * m) / q)) *
        ((B ^ m) ^ (q - 1) * B ^ ((r + 2) * (q * m))) := by ring
    _ = Real.exp (q * (((r + 1 : ℕ) : ℝ) * p * m / q)) *
        B ^ (m * (q - 1) + (r + 2) * (q * m)) := by
      rw [← Real.exp_add, he, ← pow_mul, ← pow_add]
    _ ≤ Real.exp (q * (((r + 1 : ℕ) : ℝ) * p * m / q)) *
        B ^ (((r + 1 + 2) * m) * q) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hn) (Real.exp_nonneg _)
    _ = _ := by rw [pow_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pivotStageCount_terminal_le {I R : Type*} [CommRing R] [Fintype R]
    {l q : ℕ} (v : Fin l → R) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (hab : IsUnit (b - a)) {parameter A : ℝ}
    (hparameter : 0 ≤ parameter) (hparameter1 : parameter ≤ 1) (hA : 0 ≤ A)
    (f g : R → ℝ)
    (hf : ∀ choice : (Fin l → Fin q) → Bool,
      (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
        if choice beta then
          f (u + ∑ j, (a - v j) * z j (beta j)) *
          f (w + ∑ j, (a - v j) * z j (beta j)) else 1) ≤ A)
    (hg : ∀ choice : (Fin l → Fin q) → Bool,
      (𝔼 z : Fin l → Fin q → R, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
        if choice beta then
          g (u + ∑ j, (b - v j) * z j (beta j)) *
          g (w + ∑ j, (b - v j) * z j (beta j)) else 1) ≤ A) :
    |pivotStageCount (q := q) v (∅ : Finset I) slopes mu a b parameter f g| ≤ A := by
  rw [pivotStageCount_terminal v slopes mu a b hab]
  exact countingKernelProductAverage_outer_abs_le hparameter hparameter1 hA _ _ hf hg

theorem pivotStageCount_iterate {I R : Type*} [DecidableEq I] [CommRing R] [Fintype R]
    (s n : ℕ) (slopes : I → R) (mu : I → R → ℝ)
    (a b : R) (parameter : ℝ) (f g : R → ℝ) {p B : ℝ} (hB : 1 ≤ B)
    (hmu : ∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p)
    (hroot : ∀ {l : ℕ}, l ≤ s → ∀ (v : Fin l → R) (i : I),
      (∀ j, IsUnit (slopes i - v j)) →
      (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w,
        pivotRootFactor v (slopes i) (mu i) z w) ≤ B ^ ((2 ^ (n + 1)) ^ l))
    (hterminal : ∀ {l : ℕ}, l ≤ s → ∀ (v : Fin l → R),
      PivotCompatible v (∅ : Finset I) slopes a b →
      |pivotStageCount (q := 2 ^ (n + 1)) v (∅ : Finset I) slopes mu a b parameter f g| ≤
        B ^ (2 * (2 ^ (n + 1)) ^ l))
    {l : ℕ} (v : Fin l → R) (S : Finset I) (hsize : l + S.card ≤ s)
    (hcompatible : PivotCompatible v S slopes a b) :
    |pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g| ≤
      pivotIterationBound (2 ^ (n + 1)) S.card ((2 ^ (n + 1)) ^ l) p B := by
  have hq : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  induction S using Finset.induction_on generalizing l with
  | empty =>
      simpa only [Finset.card_empty, pivotIterationBound_zero] using
        hterminal (by simpa only [Finset.card_empty, add_zero] using hsize) v hcompatible
  | @insert i S hi ih =>
      have hmem : i ∈ insert i S := Finset.mem_insert_self i S
      have hc := hcompatible.cons_erase hmem
      rw [Finset.erase_insert hi] at hc
      have hs : (l + 1) + S.card ≤ s := by
        rw [Finset.card_insert_of_notMem hi] at hsize
        omega
      have hn := ih (Fin.cons (slopes i) v) hs hc
      have hrep : (2 ^ (n + 1)) ^ (l + 1) = 2 ^ (n + 1) * (2 ^ (n + 1)) ^ l := by
        rw [pow_succ, Nat.mul_comm]
      rw [hrep] at hn
      have hr := pivotStageCount_step n v (insert i S) slopes mu a b parameter f g hmem (hmu i)
      rw [Finset.erase_insert hi] at hr
      have hd := hroot (show l ≤ s by omega) v i
        (fun j => (hcompatible.2.2.2 j).2.2 i hmem)
      have hd0 : 0 ≤ (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w,
          pivotRootFactor v (slopes i) (mu i) z w) :=
        Finset.expect_nonneg (fun z _ => Finset.expect_nonneg
          (fun w _ => pivotRootFactor_nonneg v (slopes i) (mu i) (fun x => (hmu i x).1) z w))
      have hcoef := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd (2 ^ (n + 1) - 1))
        (Real.exp_nonneg (((2 ^ (n + 1)) ^ l : ℕ) * p))
      have hcoef0 : 0 ≤ (𝔼 z : Fin l → Fin (2 ^ (n + 1)) → R, 𝔼 w,
          pivotRootFactor v (slopes i) (mu i) z w) ^ (2 ^ (n + 1) - 1) *
          Real.exp (((2 ^ (n + 1)) ^ l : ℕ) * p) :=
        mul_nonneg (pow_nonneg hd0 _) (Real.exp_nonneg _)
      have hpower := hr.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hcoef0).trans
        (mul_le_mul hcoef hn (abs_nonneg _)
          (mul_nonneg (pow_nonneg (pow_nonneg hB0 _) _) (Real.exp_nonneg _))))
      have hfinal := hpower.trans
        (pivotIterationBound_step hq S.card ((2 ^ (n + 1)) ^ l) p hB)
      rw [Finset.card_insert_of_notMem hi]
      exact le_of_pow_le_pow_left₀ (by omega)
        (pivotIterationBound_nonneg _ _ _ _ hB0) hfinal

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.DyadicCountingParameters ====
namespace OAI

section

namespace Erdos3

open Filter Topology

theorem exists_counting_kernel_parameters (s : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧
      ∀ p : ℝ, 2 ≤ p → ∃ n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ) ≤ C0 * p ∧
        ∀ r : ℕ, r ≤ s →
          pivotIterationBound (2 ^ (n + 1)) r 1 p (1 + delta) < 1 + tau := by
  have hcontinuous : ContinuousAt
      (fun x : ℝ => Real.exp ((s : ℝ) * x) * (1 + x) ^ (s + 2)) 0 := by fun_prop
  have htend : Tendsto (fun x : ℝ => Real.exp ((s : ℝ) * x) * (1 + x) ^ (s + 2))
      (𝓝 0) (𝓝 1) := by simpa using hcontinuous.tendsto
  have heventually : ∀ᶠ x : ℝ in 𝓝 0,
      Real.exp ((s : ℝ) * x) * (1 + x) ^ (s + 2) < 1 + tau :=
    htend.eventually_lt_const (by linarith)
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff_ball.mp heventually
  let delta := min a 1 / 2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdelta1 : delta < 1 := by
    dsimp [delta]
    have h := min_le_right a (1 : ℝ)
    linarith
  have hdeltaa : delta < a := by
    dsimp [delta]
    have h := min_le_left a (1 : ℝ)
    linarith
  have hsmall : Real.exp ((s : ℝ) * delta) * (1 + delta) ^ (s + 2) < 1 + tau :=
    hball delta (by simpa [Real.dist_eq, abs_of_pos hdelta] using hdeltaa)
  refine ⟨delta, hdelta, 2 / delta, ?_, ?_⟩
  · apply (le_div_iff₀ hdelta).2
    linarith
  · intro p hp
    have hp0 : 0 < p := by linarith
    have hnear : 1 ≤ p / delta := by
      apply (le_div_iff₀ hdelta).2
      linarith
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hnear (show (1 : ℝ) < 2 by norm_num)
    have hq0 : 0 < ((2 ^ (n + 1) : ℕ) : ℝ) := by positivity
    have hqcap : ((2 ^ (n + 1) : ℕ) : ℝ) ≤ (2 / delta) * p := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      calc
        (2 : ℝ) ^ n * 2 ≤ (p / delta) * 2 := mul_le_mul_of_nonneg_right hlo (by norm_num)
        _ = _ := by ring
    have hpq : p / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ delta := by
      apply (div_le_iff₀ hq0).2
      have hhi' : p / delta < ((2 ^ (n + 1) : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hhi
      have h := (div_lt_iff₀ hdelta).mp hhi'
      nlinarith
    refine ⟨n, hqcap, ?_⟩
    intro r hrs
    have hexp : (r : ℝ) * p / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ s * delta := by
      rw [mul_div_assoc]
      exact mul_le_mul (by exact_mod_cast hrs) hpq (le_of_lt (div_pos hp0 hq0))
        (Nat.cast_nonneg s)
    have hpow : (1 + delta) ^ (r + 2) ≤ (1 + delta) ^ (s + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    unfold pivotIterationBound
    simp only [Nat.cast_one, mul_one]
    exact (mul_le_mul (Real.exp_le_exp.mpr hexp) hpow
      (pow_nonneg (by linarith) _) (Real.exp_nonneg _)).trans_lt hsmall

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.MaskedCenteredCounting ====
namespace OAI

universe u

section

namespace Erdos3

open scoped BigOperators

def maskedNormalized {X : Type*} (mu phi : X → ℝ) (x : X) : ℝ :=
  1 + phi x * (mu x - 1)

theorem maskedNormalized_bounds {X : Type*} (mu phi : X → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hmu : ∀ x, 0 ≤ mu x ∧ mu x ≤ B) (hphi : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1) (x : X) :
    0 ≤ maskedNormalized mu phi x ∧ maskedNormalized mu phi x ≤ B := by
  have h1 := mul_nonneg (hphi x).1 (hmu x).1
  have h2 := mul_nonneg (hphi x).1 (sub_nonneg.mpr (hmu x).2)
  have h3 := mul_nonneg (sub_nonneg.mpr (hphi x).2) (sub_nonneg.mpr hB)
  dsimp [maskedNormalized]
  constructor <;> nlinarith [(hphi x).2]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem consecutive_slopes_unit {N k : ℕ}
    (hunit : ∀ m : ℕ, 1 ≤ m → m < k → IsUnit (m : ZMod N))
    (i j : Fin k) (hij : i ≠ j) : IsUnit ((i.val : ZMod N) - (j.val : ZMod N)) := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hij' with hlt | hgt
  · have h := (hunit (j.val - i.val) (by omega) (by omega)).neg
    simpa only [Nat.cast_sub (Nat.le_of_lt hlt), neg_sub] using h
  · simpa only [Nat.cast_sub (Nat.le_of_lt hgt)] using
      hunit (i.val - j.val) (by omega) (by omega)

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.ConfigurationCharacters ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def twoSlopeAddHom {R : Type*} [CommRing R] (a b : R) : (R × R) →+ (R × R) where
  toFun z := (z.1 + a * z.2, z.1 + b * z.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem exists_two_slope_characters {R : Type*} [CommRing R]
    (a b : R) (hab : IsUnit (b - a)) (Psi : AddChar (R × R) ℂ) :
    ∃ chi rho : AddChar R ℂ, ∀ x d, Psi (x, d) = chi (x + a * d) * rho (x + b * d) := by
  let e : (R × R) ≃+ (R × R) := AddEquiv.ofBijective (twoSlopeAddHom a b)
    (twoSlopeMap_bijective a b hab)
  let L : R →+ (R × R) := { toFun := fun x => (x, 0), map_zero' := rfl, map_add' := by intros; simp }
  let M : R →+ (R × R) := { toFun := fun y => (0, y), map_zero' := rfl, map_add' := by intros; simp }
  refine ⟨Psi.compAddMonoidHom (e.symm.toAddMonoidHom.comp L),
    Psi.compAddMonoidHom (e.symm.toAddMonoidHom.comp M), ?_⟩
  intro x d
  change Psi (x, d) = Psi (e.symm (x + a * d, 0)) * Psi (e.symm (0, x + b * d))
  have hpair : (x + a * d, 0) + (0, x + b * d) = e (x, d) := by
    change (x + a * d, 0) + (0, x + b * d) = (x + a * d, x + b * d)
    simp
  rw [← AddChar.map_add_eq_mul, ← map_add, hpair, e.symm_apply_apply]

theorem exists_single_slope_characters {R : Type*} [CommRing R]
    (a : R) (Psi : AddChar (R × R) ℂ) :
    ∃ chi rho : AddChar R ℂ, ∀ u d, Psi (u - a * d, d) = chi u * rho d := by
  let L : R →+ (R × R) := { toFun := fun u => (u, 0), map_zero' := rfl, map_add' := by intros; simp }
  let M : R →+ (R × R) := {
    toFun := fun d => (-a * d, d)
    map_zero' := by simp
    map_add' := by intro x y; ext <;> simp [mul_add] }
  refine ⟨Psi.compAddMonoidHom L, Psi.compAddMonoidHom M, ?_⟩
  intro u d
  change Psi (u - a * d, d) = Psi (u, 0) * Psi (-a * d, d)
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ext <;> simp [sub_eq_add_neg]

theorem complex_expect_pivot_change {R : Type*} [Ring R] [Fintype R]
    (a : R) (F : R → R → ℂ) :
    (𝔼 x, 𝔼 d, F x d) = 𝔼 u, 𝔼 d, F (u - a * d) d := by
  rw [Finset.expect_comm, Finset.expect_comm (Finset.univ : Finset R) (Finset.univ : Finset R)
    (fun u d => F (u - a * d) d)]
  apply Finset.expect_congr rfl
  intro d _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (-(a * d)))
  intro u
  change F (u - a * d) d = F (u + -(a * d)) d
  rw [sub_eq_add_neg]

theorem exists_single_slope_character_bound {R : Type*} [CommRing R] [Fintype R]
    (a : R) (Psi : AddChar (R × R) ℂ) (f : R → ℂ) :
    ∃ chi : AddChar R ℂ,
      ‖𝔼 x, 𝔼 d, Psi (x, d) * f (x + a * d)‖ ≤ ‖𝔼 u, chi u * f u‖ := by
  obtain ⟨chi, rho, hfactor⟩ := exists_single_slope_characters a Psi
  refine ⟨chi, ?_⟩
  rw [complex_expect_pivot_change a]
  simp only [sub_add_cancel, hfactor]
  have he : (𝔼 u, 𝔼 d, chi u * rho d * f u) =
      (𝔼 u, chi u * f u) * (𝔼 d, rho d) := by
    have hpoint (u d : R) : chi u * rho d * f u = (chi u * f u) * rho d := by ring
    simp only [hpoint, ← Finset.mul_expect, ← Finset.expect_mul]
  rw [he, norm_mul]
  have hrho : ‖𝔼 d, rho d‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    simp only [AddChar.norm_apply, Fintype.expect_const]
    exact le_rfl
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hrho (norm_nonneg _)

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Estimates.WeightedCenteredExpansion ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem weighted_product_count_of_centered {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (F : I → X → ℂ) (W : X → ℂ) {error : ℝ} (herror : 0 ≤ error)
    (hcentered : ∀ U ⊆ S, U.Nonempty →
      ‖𝔼 x, W x * (∏ i ∈ U, (F i x - 1))‖ ≤ error) :
    ‖(𝔼 x, W x * (∏ i ∈ S, F i x)) - (𝔼 x, W x)‖ ≤ (2 : ℝ) ^ S.card * error := by
  have hp (x : X) : (∏ i ∈ S, F i x) =
      ∑ U ∈ S.powerset, ∏ i ∈ U, (F i x - 1) := by
    simpa only [sub_add_cancel] using (Finset.prod_add_one (f := fun i => F i x - 1) S)
  have he : (𝔼 x, W x * (∏ i ∈ S, F i x)) - (𝔼 x, W x) =
      ∑ U ∈ S.powerset.erase ∅, 𝔼 x, W x * (∏ i ∈ U, (F i x - 1)) := by
    simp only [hp, Finset.mul_sum, Finset.expect_sum_comm]
    rw [← Finset.sum_erase_add _ _ (show ∅ ∈ S.powerset by simp)]
    simp
  rw [he]
  calc
    _ ≤ ∑ U ∈ S.powerset.erase ∅, ‖𝔼 x, W x * (∏ i ∈ U, (F i x - 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _U ∈ S.powerset.erase ∅, error := by
      apply Finset.sum_le_sum
      intro U hU
      exact hcentered U (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU))
        (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU))
    _ = ((S.powerset.erase ∅).card : ℝ) * error := by simp
    _ ≤ (S.powerset.card : ℝ) * error := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.erase_subset ∅ S.powerset)) herror
    _ = _ := by simp

theorem norm_expect_finite_weighted_sum_le {J X : Type*} [Fintype J] [Fintype X]
    (c : J → ℂ) (H : J → X → ℂ) (f : X → ℂ) {error : ℝ}
    (h : ∀ j, ‖𝔼 x, H j x * f x‖ ≤ error) :
    ‖𝔼 x, (∑ j, c j * H j x) * f x‖ ≤ (∑ j, ‖c j‖) * error := by
  have he : (𝔼 x, (∑ j, c j * H j x) * f x) = ∑ j, c j * (𝔼 x, H j x * f x) := by
    simp only [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect]
  rw [he]
  calc
    _ ≤ ∑ j, ‖c j * (𝔼 x, H j x * f x)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * error := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Fourier.FourierWeightedCounting ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def configurationFourierWeight {R J : Type*} [AddMonoid R] [Fintype J]
    (c : J → ℂ) (Psi : J → AddChar (R × R) ℂ) (z : R × R) : ℂ :=
  ∑ j, c j * Psi j z

end Erdos3

end

end OAI

-- ==== OAI.Combinatorics.Progressions.Lattices.AbsoluteCRTWindow ====
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem distinct_prime_moduli_coprime {J : Type*} (N : J → ℕ)
    (hprime : ∀ j, (N j).Prime) (hinj : Function.Injective N) :
    Pairwise (fun i j => Nat.Coprime (N i) (N j)) := by
  intro i j hij
  exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun h => hij (hinj h))

end Erdos3

end

end OAI


namespace OAI

section

namespace Erdos3

open scoped BigOperators

def GridOK (s N : ℕ) [NeZero N] (D Cp : ℝ) (f : ZMod N → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ s + 1 → ∀ a : Fin j → ℕ, (∀ i, 1 ≤ a i ∧ (a i : ℝ) ≤ Cp) →
    ∀ choice : PositiveGridVertex a → Option Unit,
      positiveGridMean a (fun b x => (choice b).elim 1 (fun _ => f x)) ≤ D ^ positiveGridVolume a

def MaskOK (s N : ℕ) [NeZero N] (D Cp eta : ℝ) (mu : ZMod N → ℝ) : Prop :=
  ∀ (chi : AddChar (ZMod N) ℂ) (t : Bool × Bool),
    |(𝔼 x, maskedNormalized mu (fun y => complexPositiveMask t (chi y)) x) - 1| ≤ eta ∧
    GridOK s N D Cp (maskedNormalized mu (fun y => complexPositiveMask t (chi y)))

theorem pivot_grid_bounds_of_grid (s : ℕ) {delta C0 : ℝ} (hC0 : 1 ≤ C0)
    {N l q : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p) (hl : l ≤ s) (hq : 1 ≤ q)
    (hqcap : (q : ℝ) ≤ C0 * p)
    (v : Fin l → ZMod N) (slope : ZMod N) (hunit : ∀ j, IsUnit (slope - v j))
    (f : ZMod N → ℝ) (hgrid : GridOK s N (1 + delta) (C0 * p) f) :
      (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 w, pivotRootFactor v slope f z w) ≤
        (1 + delta) ^ (q ^ l) ∧
      ∀ choice : (Fin l → Fin q) → Bool,
        (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u, 𝔼 w, ∏ beta : Fin l → Fin q,
          if choice beta then
            f (u + ∑ j, (slope - v j) * z j (beta j)) *
            f (w + ∑ j, (slope - v j) * z j (beta j)) else 1) ≤
          (1 + delta) ^ (2 * q ^ l) := by
  have hrootcap : (2 : ℝ) ≤ C0 * p := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC0) (show 0 ≤ p by linarith)]
  have hshape (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
      ∀ i : Fin (l + 1), 1 ≤ (Fin.cons r (fun _ : Fin l => q) : Fin (l + 1) → ℕ) i ∧
        (((Fin.cons r (fun _ : Fin l => q) : Fin (l + 1) → ℕ) i : ℕ) : ℝ) ≤ C0 * p := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact ⟨hr, (show (r : ℝ) ≤ 2 by exact_mod_cast hr2).trans hrootcap⟩
    · exact ⟨hq, hqcap⟩
  have hbound (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2)
      (ch : PositiveGridVertex (Fin.cons r (fun _ : Fin l => q)) → Option Unit) :
      positiveGridMean (Fin.cons r (fun _ : Fin l => q))
        (fun beta x => (ch beta).elim 1 (fun _ => f x)) ≤ (1 + delta) ^ (r * q ^ l) := by
    have h := hgrid (l + 1) (show 1 ≤ l + 1 by omega)
      (show l + 1 ≤ s + 1 by omega) (Fin.cons r (fun _ : Fin l => q)) (hshape r hr hr2) ch
    simpa only [rootGrid_volume] using h
  constructor
  · rw [pivotRootFactor_mean_grid v slope hunit]
    simpa only [Option.elim_some, one_mul] using hbound 1 (by omega) (by omega) (fun _ => some ())
  · intro choice
    rw [pivot_boolean_product_mean_grid v slope hunit f choice]
    let ch : PositiveGridVertex (Fin.cons 2 (fun _ : Fin l => q)) → Option Unit :=
      fun beta => if choice (fun j => beta j.succ) then some () else none
    have h := hbound 2 (by omega) (by omega) ch
    have heq : (fun beta x => (ch beta).elim 1 (fun _ => f x)) =
        (fun (beta : PositiveGridVertex (Fin.cons 2 (fun _ : Fin l => q))) x =>
          if choice (fun j => beta j.succ) then f x else 1) := by
      funext beta x
      dsimp only [ch]
      split_ifs <;> rfl
    rw [heq] at h
    exact h

theorem pivot_stage_bound_of_grid (s : ℕ) {delta C0 : ℝ} (hdelta : 0 < delta) (hC0 : 1 ≤ C0)
    {N : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p)
    (n : ℕ) (hqcap : ((2 ^ (n + 1) : ℕ) : ℝ) ≤ C0 * p)
    {I : Type} [DecidableEq I] (slopes : I → ZMod N) (mu : I → ZMod N → ℝ)
    (a b : ZMod N) (parameter : ℝ) (f g : ZMod N → ℝ)
    (hparameter : 0 ≤ parameter) (hparameter1 : parameter ≤ 1)
    (hmu : ∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p)
    (hcompare : ∀ i, GridOK s N (1 + delta) (C0 * p) (mu i))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) (hfcompare : GridOK s N (1 + delta) (C0 * p) f)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) (hgcompare : GridOK s N (1 + delta) (C0 * p) g)
    {l : ℕ} (v : Fin l → ZMod N) (S : Finset I) (hsize : l + S.card ≤ s)
    (hcompatible : PivotCompatible v S slopes a b) :
        |pivotStageCount (q := 2 ^ (n + 1)) v S slopes mu a b parameter f g| ≤
          pivotIterationBound (2 ^ (n + 1)) S.card ((2 ^ (n + 1)) ^ l) p (1 + delta) := by
  have hq : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
  have hB0 : 0 ≤ 1 + delta := by linarith
  apply pivotStageCount_iterate s n slopes mu a b parameter f g (by linarith) hmu
    (hroot := ?_) (hterminal := ?_) v S hsize hcompatible
  · intro k hk u i hunit
    exact (pivot_grid_bounds_of_grid s hC0 hp hk hq hqcap u (slopes i) hunit (mu i)
      (hcompare i)).1
  · intro k hk u hc
    apply pivotStageCount_terminal_le u slopes mu a b hc.1 hparameter hparameter1
      (pow_nonneg hB0 _) f g
    · exact (pivot_grid_bounds_of_grid s hC0 hp hk hq hqcap u a
        (fun j => (hc.2.2.2 j).1) f hfcompare).2
    · exact (pivot_grid_bounds_of_grid s hC0 hp hk hq hqcap u b
        (fun j => (hc.2.2.2 j).2.1) g hgcompare).2

theorem exists_progression_kernel_bound_of_grid (s : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (mu : I → ZMod N → ℝ)
        (a b : ZMod N) (parameter : ℝ) (f g : ZMod N → ℝ),
      0 ≤ parameter → parameter ≤ 1 →
      (∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) →
      (∀ i, GridOK s N (1 + delta) (C0 * p) (mu i)) →
      (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) → GridOK s N (1 + delta) (C0 * p) f →
      (∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) → GridOK s N (1 + delta) (C0 * p) g →
      ∀ S : Finset I, S.card ≤ s → IsUnit (b - a) →
        (∀ i ∈ S, IsUnit (a - slopes i) ∧ IsUnit (b - slopes i)) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (slopes i - slopes j)) →
        |𝔼 x, 𝔼 d, (∏ i ∈ S, mu i (x + slopes i * d)) *
          countingKernel parameter (f (x + a * d)) (g (x + b * d))| < 1 + tau := by
  obtain ⟨delta, hdelta, C0, hC0, hparameters⟩ := exists_counting_kernel_parameters s htau
  refine ⟨delta, hdelta, C0, hC0, ?_⟩
  intro N _ p hp I _ slopes mu a b parameter f g
    hparameter hparameter1 hmu hcompare hf hfcompare hg hgcompare S hS hab hends hpairs
  obtain ⟨n, hqcap, hsmall⟩ := hparameters p hp
  let v : Fin 0 → ZMod N := Fin.elim0
  have hc := pivotCompatible_zero v S slopes a b hab hends hpairs
  have h := pivot_stage_bound_of_grid s hdelta hC0 hp n hqcap slopes mu a b parameter f g
    hparameter hparameter1 hmu hcompare hf hfcompare hg hgcompare v S
    (by simpa only [zero_add] using hS) hc
  rw [pivotStageCount_zero] at h
  simpa only [pow_zero] using h.trans_lt (hsmall S.card hS)

theorem exists_positive_progression_counting_of_grid (s : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (mu : I → ZMod N → ℝ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      (∀ i x, 0 ≤ mu i x ∧ mu i x ≤ Real.exp p) →
      (∀ i, |(𝔼 x, mu i x) - 1| ≤ eta) →
      (∀ i, GridOK s N (1 + delta) (C0 * p) (mu i)) →
      ∀ T : Finset I, T.card ≤ s + 2 →
        |(𝔼 x, 𝔼 d, ∏ i ∈ T, mu i (x + slopes i * d)) - 1| ≤ tau := by
  let delta := tau / (18 : ℝ) ^ (s + 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨d1, hd1, C0, hC0, hkernel⟩ := exists_progression_kernel_bound_of_grid s
    (show 0 < delta / 16 by positivity)
  refine ⟨d1, hd1, C0, hC0, delta, hdelta, ?_⟩
  intro N _ p hp I _ slopes mu hsep hmu hmean hcompare T hT
  let F : I → (ZMod N × ZMod N) → ℝ := fun i z => mu i (z.1 + slopes i * z.2)
  have hmeanF (i : I) : |(𝔼 z, F i z) - 1| ≤ delta := by
    dsimp only [F]
    rw [expect_prod_split, expect_single_slope]
    exact hmean i
  have hkernelF (S : Finset I) (hS : S.card ≤ s) (i j : I)
      (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (b : ℝ) (hb : b = 1 ∨ b = 1 / 4) :
      countingKernelAverage b (fun z => ∏ k ∈ S, F k z) (F i) (F j) ≤ 1 + delta / 16 := by
    have hb0 : 0 ≤ b := by rcases hb with rfl | rfl <;> norm_num
    have hb1 : b ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
    have h := hkernel hp slopes mu (slopes i) (slopes j) b (mu i) (mu j)
      hb0 hb1 hmu hcompare (hmu i) (hcompare i) (hmu j) (hcompare j) S hS
      (hsep j i (Ne.symm hij))
      (fun k hk => ⟨hsep i k (by rintro rfl; exact hi hk),
        hsep j k (by rintro rfl; exact hj hk)⟩)
      (fun k _ l _ hkl => hsep k l hkl)
    unfold countingKernelAverage
    rw [expect_prod_split]
    exact (le_abs_self _).trans (le_of_lt h)
  have h := finite_products_near_one_of_kernel_bound s hdelta F hmeanF hkernelF T hT
  dsimp only [F] at h
  rw [expect_prod_split] at h
  apply h.trans
  calc
    (18 : ℝ) ^ T.card * delta ≤ (18 : ℝ) ^ (s + 2) * delta :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hT) (le_of_lt hdelta)
    _ = tau := by dsimp [delta]; field_simp

theorem exists_masked_centered_counting_of_grid (s : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N) (phi : I → ZMod N → ℝ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      (∀ i x, 0 ≤ phi i x ∧ phi i x ≤ 1) →
      (∀ i, |(𝔼 x, maskedNormalized mu (phi i) x) - 1| ≤ eta) →
      (∀ i, GridOK s N (1 + delta) (C0 * p) (maskedNormalized mu (phi i))) →
      ∀ T : Finset I, T.Nonempty → T.card ≤ s + 2 →
        |𝔼 x, 𝔼 d, ∏ i ∈ T, phi i (x + slopes i * d) * (mu (x + slopes i * d) - 1)| ≤
          epsilon := by
  let tau := epsilon / (2 : ℝ) ^ (s + 2)
  have htau : 0 < tau := by dsimp [tau]; positivity
  obtain ⟨delta, hdelta, C0, hC0, eta, heta, hcount⟩ :=
    exists_positive_progression_counting_of_grid s htau
  refine ⟨delta, hdelta, C0, hC0, eta, heta, ?_⟩
  intro N _ p hp mu hmu I _ slopes phi hsep hphi hmean hgrid T hT hcard
  let F : I → (ZMod N × ZMod N) → ℝ :=
    fun i z => maskedNormalized mu (phi i) (z.1 + slopes i * z.2)
  have hsub (U : Finset I) (hU : U ⊆ T) : |(𝔼 z, ∏ i ∈ U, F i z) - 1| ≤ tau := by
    dsimp only [F]
    rw [expect_prod_split]
    exact hcount hp slopes (fun i => maskedNormalized mu (phi i)) hsep
      (fun i x => maskedNormalized_bounds mu (phi i) (Real.one_le_exp (by linarith))
        hmu (hphi i) x) hmean hgrid U ((Finset.card_le_card hU).trans hcard)
  have h := centered_product_mean_abs_le T hT F hsub
  have heq (i : I) (z : ZMod N × ZMod N) :
      F i z - 1 = phi i (z.1 + slopes i * z.2) * (mu (z.1 + slopes i * z.2) - 1) := by
    dsimp [F, maskedNormalized]
    ring
  simp only [heq] at h
  rw [expect_prod_split] at h
  apply h.trans
  calc
    (2 : ℝ) ^ T.card * tau ≤ (2 : ℝ) ^ (s + 2) * tau :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) htau.le
    _ = epsilon := by dsimp [tau]; field_simp

theorem exists_character_centered_counting_of_grid (s : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) →
      MaskOK s N (1 + delta) (C0 * p) eta mu →
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I ≤ s + 2 →
      ∀ (slopes : I → ZMod N) (chi : I → AddChar (ZMod N) ℂ),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      ‖𝔼 x, 𝔼 d, ∏ i, chi i (x + slopes i * d) * ((mu (x + slopes i * d) - 1 : ℝ) : ℂ)‖ ≤
        epsilon := by
  let delta := epsilon / (4 : ℝ) ^ (s + 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨d1, hd1, C0, hC0, eta, heta, hcount⟩ :=
    exists_masked_centered_counting_of_grid s hdelta
  refine ⟨d1, hd1, C0, hC0, eta, heta, ?_⟩
  intro N _ p hp mu hmu hmask I _ _ _ hI slopes chi hsep
  let A : I → (Bool × Bool) → (ZMod N × ZMod N) → ℂ := fun i t z =>
    (complexPositiveMask t (chi i (z.1 + slopes i * z.2)) : ℂ) *
      ((mu (z.1 + slopes i * z.2) - 1 : ℝ) : ℂ)
  have hA (choice : I → Bool × Bool) : ‖𝔼 z, ∏ i, A i (choice i) z‖ ≤ delta := by
    let phi : I → ZMod N → ℝ := fun i x => complexPositiveMask (choice i) (chi i x)
    have hphi (i : I) (x : ZMod N) : 0 ≤ phi i x ∧ phi i x ≤ 1 :=
      complexPositiveMask_bounds (choice i) (AddChar.norm_apply (chi i) x).le
    have h := hcount hp mu hmu slopes phi hsep hphi
      (fun i => (hmask (chi i) (choice i)).1) (fun i => (hmask (chi i) (choice i)).2)
      Finset.univ Finset.univ_nonempty (by simpa using hI)
    have he : (𝔼 z, ∏ i, A i (choice i) z) =
        (((𝔼 x, 𝔼 d, ∏ i, phi i (x + slopes i * d) * (mu (x + slopes i * d) - 1)) : ℝ) : ℂ) := by
      simp only [A, ← Complex.ofReal_mul, ← Complex.ofReal_prod]
      rw [expect_prod_split]
      simp only [phi, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [he]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have h := norm_expect_product_sum_le (fun _ : I => complexMaskCoefficient) A
    (fun _ t => complexMaskCoefficient_norm t) hA
  have he (i : I) (z : ZMod N × ZMod N) :
      (∑ t, complexMaskCoefficient t * A i t z) =
        chi i (z.1 + slopes i * z.2) * ((mu (z.1 + slopes i * z.2) - 1 : ℝ) : ℂ) := by
    dsimp only [A]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    exact (complexPositiveMask_expansion _).symm
  simp only [he, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [expect_prod_split] at h
  apply h.trans
  calc
    ((2 : ℝ) * 2) ^ Fintype.card I * delta ≤ (4 : ℝ) ^ (s + 2) * delta := by
      norm_num only [show (2 : ℝ) * 2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) hdelta.le
    _ = epsilon := by dsimp [delta]; field_simp

theorem exists_configuration_centered_counting_of_grid (s : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) →
      MaskOK s N (1 + delta) (C0 * p) eta mu →
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I ≤ s + 2 →
      ∀ (slopes : I → ZMod N), (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      ∀ Psi : AddChar (ZMod N × ZMod N) ℂ,
      ‖𝔼 x, 𝔼 d, Psi (x, d) * (∏ i, ((mu (x + slopes i * d) - 1 : ℝ) : ℂ))‖ ≤ epsilon := by
  classical
  obtain ⟨delta, hdelta, C0, hC0, eta, heta, hcount⟩ :=
    exists_character_centered_counting_of_grid s hepsilon
  refine ⟨delta, hdelta, C0, hC0, eta, heta, ?_⟩
  intro N _ p hp mu hmu hmask I _ _ _ hI slopes hsep Psi
  by_cases hsmall : Fintype.card I ≤ 1
  · let : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hsmall
    let i : I := Classical.arbitrary I
    obtain ⟨chi, hchi⟩ := exists_single_slope_character_bound (slopes i) Psi
      (fun u => ((mu u - 1 : ℝ) : ℂ))
    have hsingle := hcount hp mu hmu hmask (I := Unit)
      (by simp) (fun _ => (0 : ZMod N)) (fun _ => chi)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    have hsingle' : ‖𝔼 u, chi u * ((mu u - 1 : ℝ) : ℂ)‖ ≤ epsilon := by
      simpa using hsingle
    have hprod (x d : ZMod N) :
        (∏ j : I, ((mu (x + slopes j * d) - 1 : ℝ) : ℂ)) =
          ((mu (x + slopes i * d) - 1 : ℝ) : ℂ) := Fintype.prod_subsingleton _ i
    simp only [hprod]
    exact hchi.trans hsingle'
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset I).card by simpa using (show 1 < Fintype.card I by omega))
  obtain ⟨chi, rho, hfactor⟩ := exists_two_slope_characters (slopes i) (slopes j)
    (hsep j i (Ne.symm hij)) Psi
  let theta : I → AddChar (ZMod N) ℂ := fun k => if k = i then chi else if k = j then rho else 0
  have htheta (x d : ZMod N) :
      (∏ k : I, theta k (x + slopes k * d)) = Psi (x, d) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => theta k (x + slopes k * d)) (Finset.mem_univ i)]
    have hi : theta i (x + slopes i * d) = chi (x + slopes i * d) := by simp [theta]
    have hj : (∏ k ∈ (Finset.univ : Finset I).erase i, theta k (x + slopes k * d)) =
        rho (x + slopes j * d) := by
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      · simp [theta, Ne.symm hij]
      · intro k hk hkj
        simp [theta, Finset.ne_of_mem_erase hk, hkj]
    rw [hi, hj, ← hfactor]
  have h := hcount hp mu hmu hmask hI slopes theta hsep
  simpa only [Finset.prod_mul_distrib, htheta] using h

theorem exists_fourier_weighted_counting_of_grid (s : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ {N : ℕ} [NeZero N] {p : ℝ}, 2 ≤ p →
      ∀ mu : ZMod N → ℝ, (∀ x, 0 ≤ mu x ∧ mu x ≤ Real.exp p) →
      MaskOK s N (1 + delta) (C0 * p) eta mu →
      ∀ {I : Type} [DecidableEq I] (slopes : I → ZMod N),
      (∀ i j, i ≠ j → IsUnit (slopes i - slopes j)) →
      ∀ S : Finset I, S.card ≤ s + 2 →
      ∀ {J : Type} [Fintype J] (c : J → ℂ) (Psi : J → AddChar (ZMod N × ZMod N) ℂ),
        ‖(𝔼 x, 𝔼 d, configurationFourierWeight c Psi (x, d) *
            (∏ i ∈ S, (mu (x + slopes i * d) : ℂ))) -
          (𝔼 x, 𝔼 d, configurationFourierWeight c Psi (x, d))‖ ≤ (∑ j, ‖c j‖) * epsilon := by
  let delta := epsilon / (2 : ℝ) ^ (s + 2)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨d1, hd1, C0, hC0, eta, heta, hcount⟩ :=
    exists_configuration_centered_counting_of_grid s hdelta
  refine ⟨d1, hd1, C0, hC0, eta, heta, ?_⟩
  intro N _ p hp mu hmu hmask I _ slopes hsep S hS J _ c Psi
  let F : I → (ZMod N × ZMod N) → ℂ := fun i z => (mu (z.1 + slopes i * z.2) : ℂ)
  let W := configurationFourierWeight c Psi
  let L : ℝ := ∑ j, ‖c j‖
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hcenter (U : Finset I) (hUS : U ⊆ S) (hU : U.Nonempty) :
      ‖𝔼 z, W z * (∏ i ∈ U, (F i z - 1))‖ ≤ L * delta := by
    let : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
    apply norm_expect_finite_weighted_sum_le c (fun j z => Psi j z) (fun z => ∏ i ∈ U, (F i z - 1))
    intro j
    have hcard : Fintype.card U ≤ s + 2 := by
      simpa only [Fintype.card_coe] using (Finset.card_le_card hUS).trans hS
    have h := hcount hp mu hmu hmask (I := U) hcard
      (fun i => slopes i.val)
      (fun i k hik => hsep i.val k.val (fun h => hik (Subtype.ext h))) (Psi j)
    have hprod (x d : ZMod N) :
        (∏ i : U, ((mu (x + slopes i.val * d) - 1 : ℝ) : ℂ)) =
          ∏ i ∈ U, ((mu (x + slopes i * d) - 1 : ℝ) : ℂ) :=
      Finset.prod_coe_sort (s := U) (f := fun i : I => ((mu (x + slopes i * d) - 1 : ℝ) : ℂ))
    simp only [hprod] at h
    rw [expect_prod_split]
    simpa only [F, Complex.ofReal_sub, Complex.ofReal_one] using h
  have h := weighted_product_count_of_centered S F W (mul_nonneg hL hdelta.le) hcenter
  have hbound : (2 : ℝ) ^ S.card * (L * delta) ≤ L * epsilon := by
    calc
      _ = L * ((2 : ℝ) ^ S.card * delta) := by ring
      _ ≤ L * ((2 : ℝ) ^ (s + 2) * delta) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) hdelta.le) hL
      _ = L * epsilon := by congr 1; dsimp [delta]; field_simp
  simpa only [expect_prod_split, F, W, L] using h.trans hbound

theorem exists_crt_counting_contradiction_of_grid {J : Type} [Fintype J] [Nonempty J]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ eta : ℝ, 0 < eta ∧
    ∀ (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) {p : ℝ},
      2 ≤ p → (∀ j, 64 * k ≤ N j) →
      (∀ m : ℕ, 1 ≤ m → m < k → IsUnit (m : ZMod (∏ j, N j))) →
      ∀ f : ((j : J) → ZMod (N j)) → ℝ,
      (∀ u, 0 ≤ f u ∧ f u ≤ Real.exp p) →
      IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
      ¬ MaskOK (k - 2) (∏ j, N j) (1 + delta) (C0 * p) eta
        (fun x => f (ZMod.prodEquivPi N hN x)) := by
  classical
  let beta : ℝ := min 1 (1 / (2 * (128 * (k : ℝ)) ^ (Fintype.card J * 2)))
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbeta : 0 < beta := lt_min (by norm_num) (by positivity)
  have hbeta1 : beta ≤ 1 := min_le_left _ _
  let eta := beta / 8
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨F, inst, frequency, c, happ⟩ := exists_crtProgressionWeight_fourier (J := J) k heta
  let _ := inst
  let L : ℝ := ∑ a, ‖c a‖
  have hL : 0 ≤ L := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  let epsilon := beta / (8 * (L + 1))
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hL1 : L + 1 ≠ 0 := by linarith
  have heq : (L + 1) * epsilon = beta / 8 := by dsimp [epsilon]; field_simp [hL1]
  have hepsilon1 : epsilon ≤ 1 := by nlinarith [mul_nonneg hL hepsilon.le]
  have hsmall : L * epsilon + eta * ((2 : ℝ) + 1) < beta := by dsimp [eta]; nlinarith
  obtain ⟨d1, hd1, C0, hC0, eta1, heta1, hcount⟩ :=
    exists_fourier_weighted_counting_of_grid (k - 2) hepsilon
  refine ⟨d1, hd1, C0, hC0, eta1, heta1, ?_⟩
  intro N _ _ hN p hp hsize hunit f hf hfree hcompare
  let mu : ZMod (∏ j, N j) → ℝ := fun x => f (ZMod.prodEquivPi N hN x)
  let slopes : Fin k → ZMod (∏ j, N j) := fun i => i.val
  have hsep (i j : Fin k) (hij : i ≠ j) : IsUnit (slopes i - slopes j) :=
    consecutive_slopes_unit hunit i j hij
  have hcard : (Finset.univ : Finset (Fin k)).card ≤ k - 2 + 2 := by simp; omega
  let G : (ZMod (∏ j, N j) × ZMod (∏ j, N j)) → ℝ :=
    fun z => ∏ i : Fin k, mu (z.1 + slopes i * z.2)
  have hG0 (z) : 0 ≤ G z := Finset.prod_nonneg (fun i _ => (hf _).1)
  have hconst := hcount hp mu (fun x => hf _) hcompare
    slopes hsep Finset.univ hcard (fun _ : Unit => (1 : ℂ)) (fun _ => 1)
  have hGclose : ‖(𝔼 z, (G z : ℂ)) - 1‖ ≤ epsilon := by
    simpa [configurationFourierWeight, expect_prod_split, G, Complex.ofReal_prod] using hconst
  have hGmean : (𝔼 z, G z) ≤ 2 :=
    (real_mean_le_of_complex_mean_close G hGclose).trans (by linarith)
  let Psi : F → AddChar (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ℂ :=
    fun a => crtConfigurationCharacter N hN (frequency a)
  let H := configurationFourierWeight c Psi
  have hH : ‖(𝔼 z, H z * (G z : ℂ)) - (𝔼 z, H z)‖ ≤ L * epsilon := by
    have h := hcount hp mu (fun x => hf _) hcompare
      slopes hsep Finset.univ hcard c Psi
    simpa only [expect_prod_split, G, Complex.ofReal_prod, H, L] using h
  apply positive_weight_counting_contradiction (crtProgressionWeight N hN k) G H hbeta
    ((min_le_right _ _).trans (crtProgressionWeight_mean N hN (by omega) hsize))
    hG0 hGmean _ heta.le (happ N hN) hH hsmall
  intro z
  exact crtProgressionWeight_mul_prod_eq_zero N hN (by omega) f hfree z.1 z.2

end Erdos3

end

end OAI

namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem crt_val_bridge {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (x : ZMod (∏ j, N j)) (i : Fin n) :
    ((ZMod.prodEquivPi N hN x) i).val = x.val % N i := by
  rw [ZMod.prodEquivPi_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.val_natCast]

theorem pow_add_le_bridge (y t : ℝ) (hy : 1 ≤ y) (ht : 0 ≤ t) (V : ℕ) (hV : 1 ≤ V) :
    y ^ V + t ≤ (y + t) ^ V := by
  induction V, hV using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : (1 : ℝ) ≤ y ^ m := one_le_pow₀ hy
    have h2 : (y ^ m + t) * (y + t) ≤ (y + t) ^ m * (y + t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ, pow_succ]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h1), mul_nonneg ht ht, mul_nonneg ht (sub_nonneg.mpr hy)]

theorem box_mean_bridge {n : ℕ} (N : Fin n → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (f : (Fin n → ℤ) → ℝ) :
    (𝔼 x : ZMod (∏ j, N j), f (fun i => ((x.val % N i : ℕ) : ℤ))) =
      𝔼 x ∈ Fintype.piFinset (fun i => Finset.Ico (0 : ℤ) (N i)), f x := by
  refine Finset.expect_nbij' (fun x i => ((x.val % N i : ℕ) : ℤ))
    (fun z => (ZMod.prodEquivPi N hN).symm (fun i => (z i : ZMod (N i)))) ?_ ?_ ?_ ?_ ?_
  · intro x _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne (N i)))⟩
  · intro z _
    exact Finset.mem_univ _
  · intro x _
    apply (ZMod.prodEquivPi N hN).injective
    rw [RingEquiv.apply_symm_apply]
    funext i
    rw [ZMod.prodEquivPi_apply]
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, Int.cast_natCast, ZMod.natCast_mod]
  · intro z hz
    rw [Fintype.mem_piFinset] at hz
    funext i
    have hzi := Finset.mem_Ico.mp (hz i)
    have h := crt_val_bridge N hN ((ZMod.prodEquivPi N hN).symm (fun i => (z i : ZMod (N i)))) i
    rw [RingEquiv.apply_symm_apply] at h
    show ((((ZMod.prodEquivPi N hN).symm (fun i => (z i : ZMod (N i)))).val % N i : ℕ) : ℤ) = z i
    rw [← h, ZMod.val_intCast]
    exact Int.emod_eq_of_lt hzi.1 hzi.2
  · intro x _
    rfl

theorem gridMean_one_bridge {Q : ℕ} [NeZero Q] (g : ZMod Q → ℝ) :
    positiveGridMean (fun _ : Fin 1 => 1) (fun _ x => (some ()).elim 1 (fun _ => g x)) =
      𝔼 x, g x := by
  unfold positiveGridMean positiveGridProduct
  refine Fintype.expect_equiv ((Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _)) _ _ ?_
  intro t
  simp

theorem complexPositiveMask_compl_bridge (t : Bool × Bool) (z : ℂ) :
    complexPositiveMask (t.1, !t.2) z = 1 - complexPositiveMask t z := by
  obtain ⟨a, b⟩ := t
  cases b <;> simp [complexPositiveMask, complexMaskSign] <;> ring

theorem maskOK_of_grid_bridge {s Q : ℕ} [NeZero Q] {D' D Cp eta : ℝ} (mu : ZMod Q → ℝ)
    (hmean : (𝔼 x, mu x) = 1) (hD0 : 0 ≤ D') (hDD : D' ≤ D) (hD : D' ≤ 1 + eta) (hCp : 1 ≤ Cp)
    (h : ∀ (chi : AddChar (ZMod Q) ℂ) (t : Bool × Bool),
      GridOK s Q D' Cp (maskedNormalized mu (fun y => complexPositiveMask t (chi y)))) :
    MaskOK s Q D Cp eta mu := by
  have hle (chi : AddChar (ZMod Q) ℂ) (t : Bool × Bool) :
      (𝔼 x, maskedNormalized mu (fun y => complexPositiveMask t (chi y)) x) ≤ D' := by
    have h1 := h chi t 1 le_rfl (by omega) (fun _ => 1)
      (fun _ => ⟨le_rfl, by simpa using hCp⟩) (fun _ => some ())
    rw [gridMean_one_bridge] at h1
    simpa [positiveGridVolume] using h1
  intro chi t
  refine ⟨?_, ?_⟩
  · have hsum : (𝔼 x, maskedNormalized mu (fun y => complexPositiveMask t (chi y)) x) +
        (𝔼 x, maskedNormalized mu (fun y => complexPositiveMask (t.1, !t.2) (chi y)) x) = 2 := by
      rw [← Finset.expect_add_distrib]
      have he : ∀ x : ZMod Q, maskedNormalized mu (fun y => complexPositiveMask t (chi y)) x +
          maskedNormalized mu (fun y => complexPositiveMask (t.1, !t.2) (chi y)) x = 1 + mu x := by
        intro x
        simp only [maskedNormalized, complexPositiveMask_compl_bridge]
        ring
      simp only [he, Finset.expect_add_distrib, Fintype.expect_const, hmean]
      norm_num
    have h1 := hle chi t
    have h2 := hle chi (t.1, !t.2)
    rw [abs_le]
    constructor <;> linarith
  · intro j hj1 hj2 a ha choice
    exact (h chi t j hj1 hj2 a ha choice).trans (pow_le_pow_left₀ hD0 hDD _)

end Erdos3

end

end OAI

open OAI OAI.Erdos3
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R2_H1_R1.H1 := by
  intro k n hk hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨δ, hδ, C0, hC0, η, hη, H⟩ :=
    exists_crt_counting_contradiction_of_grid (J := Fin n) k (by omega)
  let δ' : ℝ := min δ η
  have hδ' : 0 < δ' := lt_min hδ hη
  let ε0 : ℝ := (1 + δ' / 2) ^ ((k : ℝ)⁻¹) - 1
  have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hε0 : 0 < ε0 := by
    have := Real.one_lt_rpow (show (1 : ℝ) < 1 + δ' / 2 by linarith) hkpos
    dsimp only [ε0]
    linarith
  have hε0k : (1 + ε0) ^ k = 1 + δ' / 2 := by
    have := Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 1 + δ' / 2 by linarith) (show k ≠ 0 by omega)
    dsimp only [ε0]
    rw [add_sub_cancel]
    exact this
  let L : ℕ := max 2 ⌈2 / δ'⌉₊
  have hL : Real.exp (-(L : ℝ)) ≤ δ' / 2 := by
    have h1 : 2 / δ' ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h2 : 2 / δ' ≤ Real.exp (L : ℝ) := by
      have := Real.add_one_le_exp (L : ℝ)
      linarith
    rw [Real.exp_neg]
    calc (Real.exp (L : ℝ))⁻¹ ≤ (2 / δ')⁻¹ := inv_anti₀ (by positivity) h2
      _ = δ' / 2 := inv_div _ _
  refine ⟨min ε0 (1 / 2), C0, L, 64 * k, ⟨lt_min hε0 (by norm_num), ?_⟩, hC0, le_max_left _ _, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  intro p hp N hprime hinj _ hlarge _ f hf hfree a ha hall
  have ha_def : a = 𝔼 x ∈ Fintype.piFinset (fun i => Finset.Ico (0 : ℤ) (N i)), f x := rfl
  have : ∀ j, NeZero (N j) := fun j => ⟨(hprime j).ne_zero⟩
  have hN := distinct_prime_moduli_coprime N hprime hinj
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  have hsize : ∀ j, 64 * k ≤ N j := by
    intro j
    have h1 : ((64 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (64 * k) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 64 * k)).le
    have h2 : (2 : ℝ) ^ (64 * k) ≤ (p + 2) ^ (64 * k) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 := Real.add_one_le_exp ((p + 2) ^ (64 * k))
    have h4 := hlarge j
    have : ((64 * k : ℕ) : ℝ) ≤ (N j : ℝ) := by linarith
    exact_mod_cast this
  have hunit : ∀ m : ℕ, 1 ≤ m → m < k → IsUnit (m : ZMod (∏ j, N j)) := by
    intro m hm1 hmk
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.prod_right
    intro i _
    apply Nat.Coprime.symm
    rw [(hprime i).coprime_iff_not_dvd]
    apply Nat.not_dvd_of_pos_of_lt (by omega)
    have := hsize i
    omega
  let f' : ((j : Fin n) → ZMod (N j)) → ℝ := fun u => f (fun i => (((u i).val : ℕ) : ℤ)) / a
  have hbox (u : (j : Fin n) → ZMod (N j)) :
      (fun i => (((u i).val : ℕ) : ℤ)) ∈ Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (N i) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (u i)⟩
  have hf' : ∀ u, 0 ≤ f' u ∧ f' u ≤ Real.exp p := by
    intro u
    have h := hf _ (hbox u)
    refine ⟨div_nonneg h.1 ha0.le, ?_⟩
    rw [div_le_iff₀ ha0]
    have h1 : Real.exp p * Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left ha (Real.exp_pos p).le
    linarith [h.2]
  have hfree' : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f') k := by
    intro a0 d hd
    obtain ⟨j, hj, h⟩ := hfree a0 d hd
    refine ⟨⟨j, hj⟩, ?_⟩
    rintro ⟨u, hu, hEq⟩
    rcases h with ⟨i, hi⟩ | h0
    · apply hi
      have h1 := congrFun hEq i
      simp only [residueBoxIntegerPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (u i)⟩
    · apply hu
      show f (residueBoxIntegerPoint N u) / a = 0
      rw [hEq]
      show f (a0 + (j : ℤ) • d) / a = 0
      rw [h0, zero_div]
  apply H N hN hp hsize hunit f' hf' hfree'
  have hmu (x : ZMod (∏ j, N j)) :
      f' (ZMod.prodEquivPi N hN x) = f (fun i => ((x.val % N i : ℕ) : ℤ)) / a := by
    show f (fun i => (((ZMod.prodEquivPi N hN x i).val : ℕ) : ℤ)) / a = _
    simp only [crt_val_bridge]
  have hmean : (𝔼 x, f' (ZMod.prodEquivPi N hN x)) = 1 := by
    simp only [hmu]
    rw [← Finset.expect_div, box_mean_bridge N hN f, ← ha_def]
    exact div_self ha0.ne'
  have hp0 : (0 : ℝ) ≤ p := by linarith
  apply maskOK_of_grid_bridge (D' := 1 + δ') _ hmean (by linarith)
    (by linarith [min_le_left δ η]) (by linarith [min_le_right δ η])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hC0) hp0])
  intro chi t j hj1 hj2 d hd choice
  have h := hall chi t
  dsimp only at h
  have h1 := h j hj1 (by omega) d hd (fun b => (choice b).isSome)
  have hV : 1 ≤ ∏ i, d i := Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => (hd i).1))
  have hpow : (1 + min ε0 (1 / 2)) ^ k ≤ 1 + δ' / 2 := by
    rw [← hε0k]
    exact pow_le_pow_left₀ (by positivity) (by linarith [min_le_left ε0 (1 / 2)]) _
  have hbound : ((1 + min ε0 (1 / 2)) ^ k) ^ (∏ i, d i) + Real.exp (-(L : ℝ)) ≤
      (1 + δ') ^ (∏ i, d i) := by
    have h2 : ((1 + min ε0 (1 / 2)) ^ k) ^ (∏ i, d i) ≤ (1 + δ' / 2) ^ (∏ i, d i) :=
      pow_le_pow_left₀ (by positivity) hpow _
    have h3 := pow_add_le_bridge (1 + δ' / 2) (δ' / 2) (by linarith) (by linarith) _ hV
    have h4 : (1 + δ' / 2 + δ' / 2) = 1 + δ' := by ring
    rw [h4] at h3
    linarith
  refine le_trans (le_of_eq ?_) (h1.trans hbound)
  unfold positiveGridMean positiveGridProduct
  refine Finset.expect_congr rfl ?_
  intro z _
  apply Finset.prod_congr rfl
  intro b _
  dsimp only
  cases hc : choice b with
  | none => simp
  | some v =>
    simp only [Option.elim_some, Option.isSome_some, if_true, maskedNormalized,
      complexPositiveMask, complexMaskSign, complexMaskComponent, hmu]
