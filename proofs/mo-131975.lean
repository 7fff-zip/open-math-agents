import OMAStatements.S_mo_131975
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproof of mo-131975: vanishing divided differences on equally spaced grids

Without a smoothness or continuity hypothesis on `f`, the indicator function of
the single irrational point `Real.sqrt 2 / 2` vanishes on every rational grid
`i / m` for `m > 0`, so all of its divided differences of order `m` vanish.
However, it is not equal on `[0, 1]` to any polynomial of degree at most `0`,
since it takes the value `0` at `0` and `1` at `Real.sqrt 2 / 2`.
-/

namespace OMA.S_mo_131975

private lemma grid_ne_sqrt_two_div_two (m i : ℕ) :
    (i : ℝ) / (m : ℝ) ≠ Real.sqrt 2 / 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨2 * (i : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [mul_div_assoc, h]
  ring

private lemma dividedDifference_eq_zero {g : ℕ → ℝ} (hg : ∀ j, g j = 0)
    (nodes : ℕ → ℝ) : ∀ n i, dividedDifference g nodes n i = 0
  | 0, i => hg i
  | n + 1, i => by
    simp [dividedDifference, dividedDifference_eq_zero hg nodes n]

private lemma sqrt_two_div_two_mem_Icc : Real.sqrt 2 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem disproof :
    ¬ (∀ (N : ℕ) (f : ℝ → ℝ),
      (∀ m : ℕ, 0 < m →
        dividedDifference (fun i => f ((i : ℝ) / (N + m : ℕ)))
          (fun i => (i : ℝ) / (N + m : ℕ)) (N + m) 0 = 0) →
      ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x = f x) := by
  intro hmain
  let f : ℝ → ℝ := fun x => if x = Real.sqrt 2 / 2 then 1 else 0
  have hdd : ∀ m : ℕ, 0 < m →
      dividedDifference (fun i => f ((i : ℝ) / (0 + m : ℕ)))
        (fun i => (i : ℝ) / (0 + m : ℕ)) (0 + m) 0 = 0 := by
    intro m _
    refine dividedDifference_eq_zero (fun j => ?_) _ _ _
    simp [f, grid_ne_sqrt_two_div_two]
  obtain ⟨p, hpdeg, hpeval⟩ := hmain 0 f hdd
  have hpC : p = Polynomial.C (p.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hpdeg)
  have h0 : p.coeff 0 = 0 := by
    have hev := hpeval 0 ⟨le_refl 0, zero_le_one⟩
    rw [hpC, Polynomial.eval_C] at hev
    have hne : (0 : ℝ) ≠ Real.sqrt 2 / 2 := ne_of_lt (by positivity)
    simpa [f, hne] using hev
  have h1 : p.coeff 0 = 1 := by
    have hev := hpeval (Real.sqrt 2 / 2) sqrt_two_div_two_mem_Icc
    rw [hpC, Polynomial.eval_C] at hev
    simpa [f] using hev
  rw [h0] at h1
  exact zero_ne_one h1

end OMA.S_mo_131975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131975.main) :=
  OMA.S_mo_131975.disproof
