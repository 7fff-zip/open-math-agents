import OMAStatements.S_mo_267220
import Mathlib

/-! Disproof: the example of the question. On the torus with T (x, y) = (x + y, y), the measure
mu = (mu_1 + mu_2)/2 (Lebesgue measures on the circles y = y_1, y = y_2, here y_1 = sqrt 2 / 2 and
y_2 = sqrt 2 / 4) is invariant, but the continuous functional nu to the variance of phi (y) under nu
vanishes on ergodic measures (phi (y) is T-invariant, hence a.e. constant) and not at mu. -/
namespace OMA.P_mo_267220

open MeasureTheory

/-- The torus. -/
abbrev Tor : Type := UnitAddCircle × UnitAddCircle

/-- The map `(x, y) ↦ (x + y, y)` of the question, a homeomorphism of the torus. -/
noncomputable def T : Tor ≃ₜ Tor where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The embedding of the circle `y = c`. -/
def emb (c : UnitAddCircle) : UnitAddCircle → Tor := fun x => (x, c)

lemma emb_meas (c : UnitAddCircle) : Measurable (emb c) := by
  unfold emb; fun_prop

/-- Lebesgue measure on the circle `y = c`. -/
noncomputable def leb (c : UnitAddCircle) : Measure Tor := (volume : Measure UnitAddCircle).map (emb c)

lemma map_T_leb (c : UnitAddCircle) : (leb c).map T = leb c := by
  unfold leb
  rw [Measure.map_map T.continuous.measurable (emb_meas c)]
  have : (T ∘ emb c) = emb c ∘ (· + c) := by
    funext x; simp [T, emb]
  rw [this, ← Measure.map_map (emb_meas c) (measurable_add_const c),
    map_add_right_eq_self]

/-- The measure `μ = (μ₁ + μ₂)/2` of the question. -/
noncomputable def mu (c d : UnitAddCircle) : Measure Tor := (2⁻¹ : ENNReal) • (leb c + leb d)

instance (c : UnitAddCircle) : IsProbabilityMeasure (leb c) := by
  unfold leb; exact Measure.isProbabilityMeasure_map (emb_meas c).aemeasurable

lemma mu_univ (c d : UnitAddCircle) : mu c d Set.univ = 1 := by
  simp [mu]
  exact ENNReal.inv_two_add_inv_two

instance (c d : UnitAddCircle) : IsProbabilityMeasure (mu c d) := ⟨mu_univ c d⟩

lemma mu_inv (c d : UnitAddCircle) : MeasurePreserving T (mu c d) (mu c d) := by
  refine ⟨T.continuous.measurable, ?_⟩
  unfold mu
  rw [Measure.map_smul, Measure.map_add _ _ T.continuous.measurable, map_T_leb, map_T_leb]

/-- The test function `p ↦ φ (p.2)`. -/
noncomputable def G (φ : C(UnitAddCircle, ℝ)) : C(Tor, ℝ) := φ.comp ⟨Prod.snd, continuous_snd⟩

/-- The variance functional. -/
noncomputable def V (φ : C(UnitAddCircle, ℝ)) (ν : ProbabilityMeasure Tor) : ℝ :=
  (∫ p, (G φ * G φ) p ∂(ν : Measure Tor)) - (∫ p, G φ p ∂(ν : Measure Tor)) ^ 2

lemma V_cont (φ : C(UnitAddCircle, ℝ)) : Continuous (V φ) := by
  unfold V
  exact (ProbabilityMeasure.continuous_integral_continuousMap _).sub
    ((ProbabilityMeasure.continuous_integral_continuousMap _).pow 2)

lemma V_ergodic (φ : C(UnitAddCircle, ℝ)) (ν : ProbabilityMeasure Tor)
    (h : Ergodic T (ν : Measure Tor)) : V φ ν = 0 := by
  have hinv : (G φ) ∘ T = G φ := by
    funext p; simp [G, T]
  obtain ⟨c, hc⟩ := h.ae_eq_const_of_ae_eq_comp_ae (G φ).continuous.aestronglyMeasurable
    (by rw [hinv])
  have h1 : ∫ p, G φ p ∂(ν : Measure Tor) = c := by
    rw [integral_congr_ae hc]; simp
  have h2 : ∫ p, (G φ * G φ) p ∂(ν : Measure Tor) = c * c := by
    have : (fun p => (G φ * G φ) p) =ᵐ[(ν : Measure Tor)] fun _ => c * c := by
      filter_upwards [hc] with p hp
      simp only [ContinuousMap.mul_apply]; rw [hp]; rfl
    rw [integral_congr_ae this]; simp
  unfold V; rw [h1, h2]; ring

lemma int_leb (f : C(Tor, ℝ)) (c : UnitAddCircle) :
    ∫ p, f p ∂(leb c) = ∫ x, f (x, c) ∂(volume : Measure UnitAddCircle) := by
  unfold leb
  rw [integral_map (emb_meas c).aemeasurable f.continuous.aestronglyMeasurable]
  rfl

lemma int_mu (f : C(Tor, ℝ)) (c d : UnitAddCircle) :
    ∫ p, f p ∂(mu c d) = 2⁻¹ * ((∫ x, f (x, c)) + ∫ x, f (x, d)) := by
  have hi : ∀ m : Measure Tor, IsFiniteMeasure m → Integrable f m := fun m _ =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  unfold mu
  rw [integral_smul_measure, integral_add_measure (hi _ inferInstance) (hi _ inferInstance),
    int_leb, int_leb]
  simp

end OMA.P_mo_267220

namespace OMA.P_mo_267220
open MeasureTheory

lemma V_mu (φ : C(UnitAddCircle, ℝ)) (c d : UnitAddCircle) :
    V φ ⟨mu c d, inferInstance⟩ = (φ c - φ d) ^ 2 / 4 := by
  unfold V
  show (∫ p, (G φ * G φ) p ∂(mu c d)) - (∫ p, G φ p ∂(mu c d)) ^ 2 = _
  rw [int_mu, int_mu]
  simp [G]
  ring

lemma not_mem (c d : UnitAddCircle) (hcd : c ≠ d) :
    (⟨mu c d, inferInstance⟩ : ProbabilityMeasure Tor) ∉
      closure {ν : ProbabilityMeasure Tor | Ergodic T (ν : Measure Tor)} := by
  let φ : C(UnitAddCircle, ℝ) := ⟨fun y => ‖y - c‖, by fun_prop⟩
  intro hmem
  have hsub : closure {ν : ProbabilityMeasure Tor | Ergodic T (ν : Measure Tor)} ⊆ V φ ⁻¹' {0} :=
    closure_minimal (fun ν hν => V_ergodic φ ν hν) (isClosed_singleton.preimage (V_cont φ))
  have h0 := hsub hmem
  have h0' : V φ ⟨mu c d, inferInstance⟩ = 0 := h0
  rw [V_mu] at h0'
  have hφ : φ c - φ d ≠ 0 := by
    show ‖c - c‖ - ‖d - c‖ ≠ 0
    rw [sub_self, norm_zero, zero_sub, neg_ne_zero, norm_ne_zero_iff]
    exact sub_ne_zero.mpr (Ne.symm hcd)
  have : (φ c - φ d) ^ 2 / 4 ≠ 0 := by positivity
  exact this h0'

end OMA.P_mo_267220

namespace OMA.P_mo_267220

lemma heights_ne : ((Real.sqrt 2 / 2 : ℝ) : UnitAddCircle) ≠ ((Real.sqrt 2 / 4 : ℝ) : UnitAddCircle) := by
  intro h
  have h' : ((Real.sqrt 2 / 2 - Real.sqrt 2 / 4 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [zsmul_eq_mul, mul_one] at hn
  have a : (0 : ℝ) < n := by linarith
  have b : (n : ℝ) < 1 := by linarith
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < (1 : ℤ) := by exact_mod_cast b
  omega

end OMA.P_mo_267220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267220.main) := by
  intro h
  exact OMA.P_mo_267220.not_mem _ _ OMA.P_mo_267220.heights_ne
    (h OMA.P_mo_267220.Tor OMA.P_mo_267220.T (OMA.P_mo_267220.mu_inv _ _))
