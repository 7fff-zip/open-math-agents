import OMAStatements.S_wpc_restriction_conjecture

-- Reduction wpc-restriction-conjecture.R1 of Stein's Fourier restriction conjecture
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Both hypotheses are stated in the angular-frequency normalisation of openai/math
-- (theorem spherical_restriction, case a = top, lean/ComparatorChallenges/LocalSmoothing.lean,
-- Apache-2.0): the extension operator of a bounded function g on the ambient space, integrated
-- against the pushforward of the sphere measure, with kernel exp(i <x, w>) (no 2 pi factor).
-- H1 is the planar case n = 2 (Fefferman-Zygmund, p > 4); H2 is the open case n >= 3.
-- main does the normalisation bridge (zero extension off the sphere, change of variables on the
-- sphere subtype, the 2 pi dilation in L^p, and the passage from a pointwise bound to L^infinity).

open MeasureTheory
open scoped ENNReal

namespace OMA.R_wpc_restriction_conjecture_R1

/-- Planar restriction (n = 2, p > 4), angular-frequency normalisation, ambient bounded input. -/
def H1 : Prop :=
  ∀ p : ℝ, 4 < p → ∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → ℂ,
    MemLp g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val) →
    eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val))
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C *
      eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val)

/-- Restriction in dimensions n >= 3 (p > 2n/(n-1)), same normalisation. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → ∃ C : ℝ, 0 < C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
    MemLp g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C *
      eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_restriction_conjecture.main := by
  intro h1 h2
  -- generic bridge: an angular-frequency bound in dimension n gives the target in dimension n
  have key : ∀ n : ℕ, ∀ p : ℝ, (∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) (M : NNReal), Measurable f →
        (∀ ω, ‖f ω‖ ≤ M) →
          eLpNorm (OMA.S_wpc_restriction_conjecture.extension n f) (ENNReal.ofReal p) volume
            ≤ C * M := by
    intro n p ⟨C, _hC, hcore⟩
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun f M hf hM => ?_⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Measure (EuclideanSpace ℝ (Fin n)),
        σ = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val := ⟨_, rfl⟩
    rw [← hσ] at hcore
    obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin n) → ℂ,
        g = Function.extend Subtype.val f (fun _ => 0) := ⟨_, rfl⟩
    have hemb : MeasurableEmbedding
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :=
      MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
    have hgmeas : Measurable g := hg ▸ hemb.measurable_extend hf measurable_const
    have hext_le : ∀ y, ‖g y‖ ≤ M := by
      intro y
      by_cases h : ∃ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (a : EuclideanSpace ℝ (Fin n)) = y
      · obtain ⟨a, rfl⟩ := h
        rw [hg, Subtype.val_injective.extend_apply]
        exact hM a
      · rw [hg, Function.extend_apply' _ _ _ h]
        simp
    have hgnorm : eLpNorm g ⊤ σ ≤ M := by
      rw [eLpNorm_exponent_top]
      refine (eLpNormEssSup_le_of_ae_bound (C := (M : ℝ))
        (Filter.Eventually.of_forall fun y => hext_le y)).trans ?_
      exact le_of_eq ENNReal.ofReal_coe_nnreal
    have hgmem : MemLp g ⊤ σ :=
      ⟨hgmeas.aestronglyMeasurable, lt_of_le_of_lt hgnorm ENNReal.coe_lt_top⟩
    obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ (Fin n) → ℂ, E = fun x =>
      ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ := ⟨_, rfl⟩
    have hfun : OMA.S_wpc_restriction_conjecture.extension n f =
        fun x => E ((2 * Real.pi) • x) := by
      funext x
      unfold OMA.S_wpc_restriction_conjecture.extension
      rw [hE, hσ]
      simp only []
      rw [hemb.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hg, Subtype.val_injective.extend_apply, real_inner_smul_left]
      push_cast
      ring_nf
    have hdil : eLpNorm (fun x => E ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume ≤
        eLpNorm E (ENNReal.ofReal p) volume := by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by
        have := Real.pi_gt_three
        linarith
      have hne : (2 * Real.pi) ≠ 0 := by positivity
      have hemb2 : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) => (2 * Real.pi) • x) :=
        measurableEmbedding_const_smul₀ hne
      have h1 : eLpNorm (fun x => E ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume =
          eLpNorm E (ENNReal.ofReal p)
            (Measure.map (fun x : EuclideanSpace ℝ (Fin n) => (2 * Real.pi) • x) volume) :=
        (hemb2.eLpNorm_map_measure).symm
      rw [h1, Measure.map_addHaar_smul _ hne]
      refine eLpNorm_mono_measure E ?_
      refine Measure.le_iff.2 fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      refine mul_le_of_le_one_left' ?_
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_one.le
      rw [abs_inv, abs_pow]
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      rw [abs_of_pos (by positivity)]
      exact h2pi
    rw [hfun]
    calc eLpNorm (fun x => E ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume
        ≤ eLpNorm E (ENNReal.ofReal p) volume := hdil
      _ ≤ ENNReal.ofReal C * eLpNorm g ⊤ σ := hE ▸ hcore g hgmem
      _ ≤ ENNReal.ofReal C * M := by gcongr
  intro n hn p hp
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · obtain rfl : n = 2 := by omega
    have hp4 : 4 < p := by norm_num at hp; linarith
    exact key 2 p (h1 p hp4)
  · exact key n p (h2 n hge p hp)

end OMA.R_wpc_restriction_conjecture_R1
