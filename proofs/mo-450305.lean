import OMAStatements.S_mo_450305
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

open Polynomial Set OMA.S_mo_450305

theorem OMA.solution : type_of% @OMA.S_mo_450305.main := by
  intro p q hpq
  let P := difference p q
  have hdegrees (n : ℕ) : (Chebyshev.T ℝ (n : ℤ)).natDegree = n := by
    simp [Chebyshev.natDegree_T]
  have hpositive : 0 < P.natDegree := by
    rcases lt_or_gt_of_ne hpq with hp | hq
    · have hlt : (Chebyshev.T ℝ (p : ℤ)).natDegree <
          (Chebyshev.T ℝ (q : ℤ)).natDegree := by simpa [hdegrees] using hp
      change 0 < (Chebyshev.T ℝ (p : ℤ) - Chebyshev.T ℝ (q : ℤ)).natDegree
      rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hdegrees]
      omega
    · have hlt : (Chebyshev.T ℝ (q : ℤ)).natDegree <
          (Chebyshev.T ℝ (p : ℤ)).natDegree := by simpa [hdegrees] using hq
      change 0 < (Chebyshev.T ℝ (p : ℤ) - Chebyshev.T ℝ (q : ℤ)).natDegree
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hdegrees]
      omega
  have hderiv : P.derivative ≠ 0 := fun h =>
    hpositive.ne' (derivative_eq_zero.mp h)
  constructor
  · exact ((finite_singleton (1 : ℝ)).insert (-1)).union
      ((finite_setOfPred_isRoot hderiv).subset fun _ h => h.2)
  let f : ℝ → ℝ := fun x => |Real.cos (2 * p * Real.pi * x) -
    Real.cos (2 * q * Real.pi * x)|
  let g : ℝ → ℝ := fun y => |P.eval y|
  have hchange (x : ℝ) : f x = g (Real.cos (2 * Real.pi * x)) := by
    have hangle (n : ℕ) : (n : ℝ) * (2 * Real.pi * x) = 2 * n * Real.pi * x := by
      ring
    simp [f, g, P, difference, Chebyshev.T_real_cos, hangle]
  have hrange : f '' Icc 0 1 = g '' Icc (-1) 1 := by
    ext v
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨_, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, (hchange x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      let x := Real.arccos y / (2 * Real.pi)
      have htwopi : 0 < 2 * Real.pi := by positivity
      have hx : x ∈ Icc (0 : ℝ) 1 := ⟨
        div_nonneg (Real.arccos_nonneg y) htwopi.le,
        (div_le_iff₀ htwopi).2 (by linarith [Real.arccos_le_pi y, Real.pi_pos])⟩
      refine ⟨x, hx, (hchange x).trans ?_⟩
      have hangle : 2 * Real.pi * x = Real.arccos y := by
        dsimp [x]
        field_simp [htwopi.ne']
      rw [hangle, Real.cos_arccos hy.1 hy.2]
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr h1) (f := g) P.continuous.abs.continuousOn
  have hnode : y ∈ candidates p q := by
    by_cases hyneg : y = -1
    · exact Or.inl (Or.inl hyneg)
    by_cases hypos : y = 1
    · exact Or.inl (Or.inr hypos)
    have hi : y ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hy.1 (fun h => hyneg h.symm), lt_of_le_of_ne hy.2 hypos⟩
    refine Or.inr ⟨hi, ?_⟩
    have hn : Icc (-1 : ℝ) 1 ∈ nhds y :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi) Ioo_subset_Icc_self
    by_cases hsign : 0 ≤ P.eval y
    · have hpmax : IsMaxOn (fun x => P.eval x) (Icc (-1) 1) y := by
        intro z hz
        have hh : |P.eval z| ≤ |P.eval y| := hmax hz
        exact (le_abs_self _).trans (by rwa [abs_of_nonneg hsign] at hh)
      exact (hpmax.isLocalMax hn).hasDerivAt_eq_zero (P.hasDerivAt y)
    · have hpmin : IsMinOn (fun x => P.eval x) (Icc (-1) 1) y := by
        intro z hz
        have hh : |P.eval z| ≤ |P.eval y| := hmax hz
        rw [abs_of_neg (lt_of_not_ge hsign)] at hh
        exact (show P.eval y ≤ -|P.eval z| by linarith only [hh]).trans (neg_abs_le _)
      exact (hpmin.isLocalMin hn).hasDerivAt_eq_zero (P.hasDerivAt y)
  have hsub : candidates p q ⊆ Icc (-1 : ℝ) 1 := by
    intro z hz
    rcases hz with (h | h) | h
    · rw [h]; exact ⟨le_rfl, h1⟩
    · rw [h]; exact ⟨h1, le_rfl⟩
    · exact Ioo_subset_Icc_self h.1
  have hgreat : IsGreatest (g '' Icc (-1) 1) (g y) :=
    ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  have hgreat' : IsGreatest (g '' candidates p q) (g y) :=
    ⟨⟨y, hnode, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax (hsub hz)⟩
  change sSup (f '' Icc 0 1) = sSup (g '' candidates p q)
  rw [hrange, hgreat.csSup_eq, hgreat'.csSup_eq]
