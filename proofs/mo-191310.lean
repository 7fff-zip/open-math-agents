import OMAStatements.S_mo_191310
import Mathlib

namespace OMA.P_mo_191310

lemma wave_of_add (F : ℝ → ℝ) (x t : ℝ) :
    deriv (fun t' => deriv (fun t'' => F (x + t'')) t') t =
      deriv (fun x' => deriv (fun x'' => F (x'' + t)) x') x := by
  have h1 : (fun t' => deriv (fun t'' => F (x + t'')) t') = fun t' => deriv F (x + t') := by
    funext t'
    exact deriv_comp_const_add (f := F) x t'
  have h2 : (fun x' => deriv (fun x'' => F (x'' + t)) x') = fun x' => deriv F (x' + t) := by
    funext x'
    exact deriv_comp_add_const (f := F) t x'
  rw [h1, h2, deriv_comp_const_add (f := deriv F) x t, deriv_comp_add_const (f := deriv F) t x]

lemma sol (G : ℝ → ℝ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hb : ∀ y, |G y| ≤ 1) :
    OMA.S_mo_191310.IsBoundedWaveSolution (fun x t => G (x + t)) := by
  refine ⟨?_, ⟨1, fun x t => hb _⟩, fun x t => wave_of_add G x t⟩
  have : Function.uncurry (fun x t => G (x + t)) = fun p : ℝ × ℝ => G (p.1 + p.2) := by
    funext p; rfl
  rw [this]
  exact hG.comp (contDiff_fst.add contDiff_snd)

lemma key (y : ℝ) (h : Real.cos (Real.arctan y) = 1) : y = 0 := by
  rw [Real.cos_arctan] at h
  have hpos : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : √(1 + y ^ 2) = 1 := by
    field_simp at h
    linarith
  have : 1 + y ^ 2 = 1 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 1 + y ^ 2 by positivity)
    rw [hs] at this
    linarith
  nlinarith [sq_nonneg y]

end OMA.P_mo_191310

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191310.main) := by
  intro hmain
  have h1 := OMA.P_mo_191310.sol (fun y => Real.cos (Real.arctan y))
    (Real.contDiff_cos.comp Real.contDiff_arctan) (fun y => Real.abs_cos_le_one _)
  have h2 := OMA.P_mo_191310.sol (fun y => Real.sin (Real.arctan y))
    (Real.contDiff_sin.comp Real.contDiff_arctan) (fun y => Real.abs_sin_le_one _)
  have h3 : ∀ x t : ℝ, deriv (fun x' => (fun x t => Real.cos (Real.arctan (x + t))) x' t ^ 2 +
      (fun x t => Real.sin (Real.arctan (x + t))) x' t ^ 2) x = 0 := by
    intro x t
    have : (fun x' => (fun x t => Real.cos (Real.arctan (x + t))) x' t ^ 2 +
      (fun x t => Real.sin (Real.arctan (x + t))) x' t ^ 2) = fun _ => (1 : ℝ) := by
      funext x'
      simp only
      rw [add_comm]
      exact Real.sin_sq_add_cos_sq _
    rw [this, deriv_const]
  obtain ⟨C₁, C₂, k, φ₁, φ₂, s, -, hf⟩ := hmain _ _ h1 h2 h3
  have e0 := (hf 0 0).1
  simp only [mul_zero, zero_add, Real.sin_zero, Real.cos_zero, Real.arctan_zero] at e0
  by_cases hk : k = 0
  · have e1 := (hf 1 0).1
    simp only [hk, zero_mul, mul_zero, zero_add, Real.sin_zero, Real.cos_zero, add_zero] at e1 e0
    have : (1 : ℝ) = 0 := OMA.P_mo_191310.key 1 (by rw [e1]; linarith)
    norm_num at this
  · have e1 := (hf (2 * Real.pi / k) 0).1
    have hk2 : k * (2 * Real.pi / k) = 2 * Real.pi := by field_simp
    simp only [hk2, mul_zero, zero_add, add_zero, Real.sin_two_pi, Real.cos_two_pi] at e1
    have : 2 * Real.pi / k = 0 := OMA.P_mo_191310.key _ (by rw [e1]; linarith)
    rcases div_eq_zero_iff.mp this with h | h
    · linarith [Real.pi_pos]
    · exact hk h
