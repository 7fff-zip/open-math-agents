import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1
import Mathlib

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H1.R1.H3`:
Hecke Mellin transform agreement `ModularForm.L two_pos f s = E.LSeries s` on `3 / 2 < s.re`
via `CuspForm.hasSum_L` on `2 < s.re` and analytic continuation on the convex half-plane.
Credit: @7fff-zip.
-/

namespace HeckeMellinContinuationB

open Complex Filter Set
open scoped Topology

private theorem hecke_eq_dirichlet_of_two_lt {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℕ → ℂ) (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  rw [← he] at h
  exact h.tsum_eq.symm

theorem main_hecke :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1.H3 := by
  intro E _ N _ f hc hsum s hs
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hLa : AnalyticOnNhd ℂ (LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ))) {z : ℂ | 3 / 2 < z.re} :=
    (LSeries_analyticOnNhd _).mono fun z hz ↦ lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz)
  have hev : ModularForm.L (two_pos : (0 : ℤ) < 2) f =ᶠ[𝓝 (3 : ℂ)]
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
    exact hecke_eq_dirichlet_of_two_lt f _ hc hz
  have hMa : AnalyticOnNhd ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) {z : ℂ | 3 / 2 < z.re} :=
    fun z _ ↦ hdiff.analyticAt z
  exact hMa.eqOn_of_preconnected_of_eventuallyEq hLa (convex_halfSpace_re_gt _).isPreconnected
    (show (3 / 2 : ℝ) < (3 : ℂ).re by norm_num) hev hs

end HeckeMellinContinuationB

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H1_R1.H3 :=
  HeckeMellinContinuationB.main_hecke
