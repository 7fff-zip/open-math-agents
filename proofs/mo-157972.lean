import OMAStatements.S_mo_157972
import Mathlib

open MeasureTheory

namespace OMA.MO157972

private theorem main : (∀ (n : ℕ) (f g : MvPolynomial (Fin n) ℝ),
    ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x f) →
    ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x g) →
    (∀ x, MvPolynomial.eval x f < MvPolynomial.eval x g) →
    ∃ h : MvPolynomial (Fin n) ℝ,
      ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x h) ∧
      ∀ x, MvPolynomial.eval x f < MvPolynomial.eval x h ∧
        MvPolynomial.eval x h < MvPolynomial.eval x g) ∧
  ¬ (∀ (n d : ℕ) (f : MvPolynomial (Fin n) ℝ), f.totalDegree = 2 * d →
    ∃ g : MvPolynomial (Fin n) ℝ,
      ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x g) ∧
      (∀ x, MvPolynomial.eval x f < MvPolynomial.eval x g) ∧
      (∀ h : MvPolynomial (Fin n) ℝ, h ≠ g →
        ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x h) →
        (∀ x, MvPolynomial.eval x f < MvPolynomial.eval x h) →
        0 < ∫ x : Fin n → ℝ, MvPolynomial.eval x h - MvPolynomial.eval x g)) := by
  have midpoint (n : ℕ) (f g : MvPolynomial (Fin n) ℝ)
      (hf : ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x f))
      (hg : ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x g))
      (hfg : ∀ x, MvPolynomial.eval x f < MvPolynomial.eval x g) :
      ∃ h : MvPolynomial (Fin n) ℝ,
        ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x h) ∧
        ∀ x, MvPolynomial.eval x f < MvPolynomial.eval x h ∧
          MvPolynomial.eval x h < MvPolynomial.eval x g := by
    refine ⟨MvPolynomial.C (1 / 2) * (f + g), ?_, ?_⟩
    · simpa [Pi.add_apply, smul_eq_mul] using (hf.add hg).smul (by norm_num : 0 ≤ (1 / 2 : ℝ))
    · intro x
      simp only [map_mul, MvPolynomial.eval_C, map_add]
      constructor <;> linarith [hfg x]
  refine ⟨midpoint, ?_⟩
  intro hall
  let f : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
  have hdeg : f.totalDegree = 2 * 1 := by simp [f]
  have hconv : ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x f) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [f, map_pow, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : (a * x 0 + b * y 0)^2 + a * b * (x 0 - y 0)^2 =
        (a + b) * (a * (x 0)^2 + b * (y 0)^2) := by ring
    rw [hab, one_mul] at he
    have hn : 0 ≤ a * b * (x 0 - y 0)^2 := by positivity
    linarith
  obtain ⟨g, hg, hfg, hopt⟩ := hall 1 1 f hdeg
  obtain ⟨h, hh, hclose⟩ := midpoint 1 f g hconv hg hfg
  have hne : h ≠ g := by
    intro he
    exact (hclose 0).2.ne (congrArg (MvPolynomial.eval 0) he)
  exact (not_lt_of_ge (MeasureTheory.integral_nonpos (fun x => sub_nonpos.mpr (hclose x).2.le)))
    (hopt h hne hh (fun x => (hclose x).1))

end OMA.MO157972

theorem OMA.solution : type_of% @OMA.S_mo_157972.main := OMA.MO157972.main
