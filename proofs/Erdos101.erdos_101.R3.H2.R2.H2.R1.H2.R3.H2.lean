import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3
import Mathlib

/-! A polynomial restricted to an affine line has at most its total degree many roots,
provided the restriction is nonzero. -/

-- Credit: @DPS0340

namespace Scratch101R1H2R2H2R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private noncomputable def restrictLine (p₀ v : ℝ²) : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X)

private lemma eval_restrictLine (p₀ v : ℝ²) (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (restrictLine p₀ v P).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) P := by
  let lhs : MvPolynomial (Fin 2) ℝ →+* ℝ := (Polynomial.evalRingHom t).comp (restrictLine p₀ v)
  let rhs : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval (fun i => p₀ i + t * v i)
  change lhs P = rhs P
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lhs, rhs, restrictLine]
    · intro i; simp [lhs, rhs, restrictLine]; ring
  exact congrArg (fun f => f P) heq

private lemma restrictLine_natDegree_le (p₀ v : ℝ²) (F : MvPolynomial (Fin 2) ℝ) :
    (restrictLine p₀ v F).natDegree ≤ F.totalDegree := by
  have linear (i : Fin 2) : (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply (Polynomial.natDegree_sum_le _ _).trans
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  simp only [Function.comp_apply, restrictLine, MvPolynomial.eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ m.support, ((Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ m i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ m.support, m i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Nat.mul_one] using Polynomial.natDegree_pow_le_of_le (m i) (linear i)
    _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hm

theorem h2_univariate_bezout :
    ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ),
        MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
        ∀ R : Finset ℝ,
          (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d := by
  intro d F hdeg p₀ v t₀ hne0 R
  set g : Polynomial ℝ := restrictLine p₀ v F
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hne0
    rw [← eval_restrictLine p₀ v F t₀]
    change g.eval t₀ = 0
    rw [hg0, Polynomial.eval_zero]
  have hg_deg : g.natDegree ≤ d := (restrictLine_natDegree_le p₀ v F).trans hdeg
  have hr : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      g.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
    change (restrictLine p₀ v F).eval t = 0
    rw [eval_restrictLine p₀ v F t]
    exact (Finset.mem_filter.mp ht).2
  exact (Finset.card_le_card hr).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hg_deg))

end Scratch101R1H2R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3.H2 := Scratch101R1H2R2H2R3.h2_univariate_bezout
