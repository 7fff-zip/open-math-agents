import OMAStatements.S_mo_488180
import Mathlib

-- Problem mo-488180: operators A_n with an approximate eigenvector x (|A_n x - z x| -> 0) and
-- rank-one maps P_n commuting with A_n, with |P_n| <= K and |P_n x| >= delta > 0.  Then A_n has
-- eigenvalues eta_n with |eta_n - z| <= (K / delta) |A_n x - z x|, so eta_n -> z.
-- Upstream: https://mathoverflow.net/questions/488180
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.  The range of P_n is spanned by one vector u != 0.  Since A_n commutes with P_n it
-- maps the range into itself, so A_n u = c u: c is an eigenvalue.  P_n x is a multiple of u, hence
-- A_n (P_n x) = c P_n x and P_n (A_n x - z x) = (c - z) P_n x.  Taking norms,
-- |c - z| delta <= |c - z| |P_n x| <= |P_n| |A_n x - z x| <= K |A_n x - z x|.
-- (Compactness and uniform boundedness of the A_n are not needed.)

namespace OMA.Proof488180

theorem step {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A P : X →L[𝕜] X) (x : X) (z : 𝕜) (K δ : ℝ) (hδ : 0 < δ)
    (hrank : Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = 1)
    (hcomm : ∀ y, A (P y) = P (A y)) (hK : ‖P‖ ≤ K) (hx : δ ≤ ‖P x‖) :
    ∃ c : 𝕜, Module.End.HasEigenvalue A.toLinearMap c ∧
      ‖c - z‖ ≤ (K / δ) * ‖A x - z • x‖ := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hrank
  have hu0 : (v : X) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨y0, hy0⟩ := LinearMap.mem_range.mp v.2
  have hy0' : P y0 = (v : X) := hy0
  have hAu : A (v : X) ∈ LinearMap.range P.toLinearMap := by
    refine LinearMap.mem_range.mpr ⟨A y0, ?_⟩
    show P (A y0) = A (v : X)
    rw [← hcomm, hy0']
  obtain ⟨c, hc⟩ := hv ⟨A (v : X), hAu⟩
  have hc' : c • (v : X) = A (v : X) := congrArg Subtype.val hc
  refine ⟨c, ?_, ?_⟩
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := (v : X))
    exact ⟨Module.End.mem_eigenspace_iff.mpr hc'.symm, hu0⟩
  · obtain ⟨c', hc1⟩ := hv ⟨P x, LinearMap.mem_range_self P.toLinearMap x⟩
    have hc1' : c' • (v : X) = P x := congrArg Subtype.val hc1
    have hAPx : A (P x) = c • P x := by
      rw [← hc1', map_smul, ← hc', smul_comm]
    have hkey : P (A x - z • x) = (c - z) • P x := by
      rw [map_sub, map_smul, ← hcomm, hAPx, sub_smul]
    have h1 : ‖c - z‖ * ‖P x‖ ≤ K * ‖A x - z • x‖ := by
      calc ‖c - z‖ * ‖P x‖ = ‖P (A x - z • x)‖ := by rw [hkey, norm_smul]
        _ ≤ ‖P‖ * ‖A x - z • x‖ := P.le_opNorm _
        _ ≤ K * ‖A x - z • x‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    have h2 : ‖c - z‖ * δ ≤ ‖c - z‖ * ‖P x‖ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith

end OMA.Proof488180

theorem OMA.solution : type_of% @OMA.S_mo_488180.main := by
  intro 𝕜 X _ _ _ _ A x z _ _ hE P K δ hδ hrank hcomm hK
  have hstep : ∀ n, ∃ c : 𝕜, Module.End.HasEigenvalue (A n).toLinearMap c ∧
      ‖c - z‖ ≤ (K / δ) * ‖A n x - z • x‖ :=
    fun n => OMA.Proof488180.step (A n) (P n) x z K δ hδ (hrank n) (hcomm n) (hK n).1 (hK n).2
  choose η hη using hstep
  refine ⟨η, fun n => (hη n).1, fun n => (hη n).2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hη n).2) ?_
  have h := hE.const_mul (K / δ)
  simpa using h
