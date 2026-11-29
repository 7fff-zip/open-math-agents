import OMAStatements.S_mo_491296
import Mathlib

/-!
Let `Φu, Φv : (ℕ →₀ ℂ) → ℂ^K` send `c` to `∑ c_k u_k` and `∑ c_k v_k`. Equal Gram matrices give
`⟪Φu c, Φu d⟫ = ⟪Φv c, Φv d⟫`, hence `‖Φv c‖ = ‖Φu c‖` and `ker Φu ≤ ker Φv`. So
`Φu c ↦ Φv c` is a well-defined linear isometry from the span of the `u_k` into `ℂ^K`; Mathlib's
`LinearIsometry.extend` extends it to a linear isometry of `ℂ^K`, which is onto (finite dimension).
-/

open OMA.S_mo_491296

theorem OMA.solution : type_of% @OMA.S_mo_491296.main := by
  intro K u v huv
  let Φu : (ℕ →₀ ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin K) := Finsupp.linearCombination ℂ u
  let Φv : (ℕ →₀ ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin K) := Finsupp.linearCombination ℂ v
  have hinner : ∀ c d : ℕ →₀ ℂ, inner ℂ (Φu c) (Φu d) = inner ℂ (Φv c) (Φv d) := by
    intro c d
    simp only [Φu, Φv, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, huv]
  have hnorm : ∀ c, ‖Φv c‖ = ‖Φu c‖ := by
    intro c
    have h := hinner c c
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖Φv c‖ ^ 2 = ‖Φu c‖ ^ 2 := by exact_mod_cast h.symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
  have hker : LinearMap.ker Φu ≤ LinearMap.ker Φv := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, norm_zero] at this
    exact norm_eq_zero.mp this
  let T : LinearMap.range Φu →ₗ[ℂ] EuclideanSpace ℂ (Fin K) :=
    ((LinearMap.ker Φu).liftQ Φv hker).comp Φu.quotKerEquivRange.symm.toLinearMap
  have hT : ∀ c, T ⟨Φu c, LinearMap.mem_range_self Φu c⟩ = Φv c := by
    intro c
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := by
    rintro ⟨_, c, rfl⟩
    calc ‖T ⟨Φu c, _⟩‖ = ‖Φv c‖ := by rw [hT c]
      _ = ‖Φu c‖ := hnorm c
      _ = _ := rfl
  let L : LinearMap.range Φu →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K) := ⟨T, hTn⟩
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun k => ?_⟩
  rw [LinearIsometry.toLinearIsometryEquiv_apply]
  have hk : Φu (Finsupp.single k 1) = u k := by simp [Φu]
  have e1 := LinearIsometry.extend_apply L ⟨Φu (Finsupp.single k 1), LinearMap.mem_range_self Φu _⟩
  simp only at e1
  rw [← hk, e1]
  show T ⟨Φu (Finsupp.single k 1), LinearMap.mem_range_self Φu _⟩ = v k
  rw [hT]
  simp [Φv]
