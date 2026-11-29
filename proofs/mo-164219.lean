import OMAStatements.S_mo_164219
import Mathlib

open OMA.S_mo_164219

open Polynomial IntermediateField
open scoped IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_164219.main := by
  intro K _
  constructor
  · intro h L _ _ hL
    letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
    have hall (x : L) : Module.finrank K K⟮x⟯ = 1 := by
      have hd := Module.finrank_dvd_finrank_right K K⟮x⟯ L
      rw [hL] at hd
      rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ hd with h₁ | h₃
      · exact h₁
      · have hi := Algebra.IsIntegral.isIntegral (R := K) x
        rw [IntermediateField.adjoin.finrank hi] at h₃
        obtain ⟨r, hr⟩ := h _ h₃
        have hone := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hi) hr
        have hdeg : (minpoly K x).natDegree = 1 := natDegree_eq_of_degree_eq_some hone
        omega
    have he := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp
      (IntermediateField.bot_eq_top_of_finrank_adjoin_eq_one hall)
    omega
  · intro h p hp
    by_contra! hn
    have irr := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (show p.natDegree ∈ Finset.Icc 1 3 by simp [hp]) hn
    letI : Fact (Irreducible p) := ⟨irr⟩
    exact h (AdjoinRoot p) ((AdjoinRoot.powerBasis irr.ne_zero).finrank.trans hp)
