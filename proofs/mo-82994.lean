import OMAStatements.S_mo_82994

-- Problem: Approximating smooth functions with polynomials subject to constraints (MathOverflow 82994)
-- Counterexample from the comments and answers on MathOverflow: m = n = 1, F(x) = x, G(x) = x + 1,
-- h(y) = sin(2 pi y). A polynomial with P(x + 1) = P(x) is constant, so it cannot approximate h
-- on [0, 1] to within 1.

namespace OMA.P82994

open OMA.S_mo_82994
open scoped ContDiff

noncomputable def hC (y : Fin 1 → ℝ) : ℝ := Real.sin (2 * Real.pi * y 0)

theorem hC_smooth : ContDiff ℝ ∞ hC := by
  unfold hC; fun_prop

noncomputable def toU (P : MvPolynomial (Fin 1) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun _ => Polynomial.X) P

theorem toU_eval (P : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (toU P).eval t = MvPolynomial.eval (fun _ => t) P := by
  unfold toU
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem periodic_const (q : Polynomial ℝ) (hq : ∀ t, q.eval (t + 1) = q.eval t) :
    ∀ t, q.eval t = q.eval 0 := by
  have hnat : ∀ n : ℕ, q.eval (n : ℝ) = q.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hq, ih]
  have hz : q - Polynomial.C (q.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective
    intro n
    simp [Polynomial.IsRoot, hnat n]
  intro t
  have := congrArg (Polynomial.eval t) hz
  simpa [sub_eq_zero] using this

theorem hC_quarter : hC (fun _ => (1 / 4 : ℝ)) = 1 := by
  unfold hC
  have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]

theorem hC_three_quarter : hC (fun _ => (3 / 4 : ℝ)) = -1 := by
  unfold hC
  have : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
  rw [this, Real.sin_add_pi, Real.sin_pi_div_two]

end OMA.P82994

open OMA.P82994 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82994.main) := by
  intro H
  have hfun : ∀ x : Fin 1 → ℝ,
      hC (fun i => MvPolynomial.eval x ((fun _ => MvPolynomial.X 0 : Fin 1 → MvPolynomial (Fin 1) ℝ) i)) =
        hC (fun i => MvPolynomial.eval x
          ((fun _ => MvPolynomial.X 0 + 1 : Fin 1 → MvPolynomial (Fin 1) ℝ) i)) := by
    intro x
    simp only [MvPolynomial.eval_X, map_add, map_one]
    unfold hC
    rw [show 2 * Real.pi * (x 0 + 1) = 2 * Real.pi * x 0 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  obtain ⟨P, hP, happ⟩ := H 1 1 (fun _ => MvPolynomial.X 0) (fun _ => MvPolynomial.X 0 + 1) hC
    hC_smooth hfun (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)
    (isCompact_univ_pi fun _ => isCompact_Icc) 1 one_pos
  have hper : ∀ t, (toU P).eval (t + 1) = (toU P).eval t := by
    intro t
    have := hP (fun _ => t)
    simp only [MvPolynomial.eval_X, map_add, map_one] at this
    rw [toU_eval, toU_eval]
    exact this.symm
  have hc := periodic_const _ hper
  have e1 := happ (fun _ => 1 / 4) (Set.mem_univ_pi.2 fun _ => ⟨by norm_num, by norm_num⟩)
  have e2 := happ (fun _ => 3 / 4) (Set.mem_univ_pi.2 fun _ => ⟨by norm_num, by norm_num⟩)
  rw [hC_quarter, ← toU_eval, hc] at e1
  rw [hC_three_quarter, ← toU_eval, hc] at e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e1.2, e2.1, e2.2]
