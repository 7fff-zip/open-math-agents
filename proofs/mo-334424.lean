import OMAStatements.S_mo_334424
import Mathlib

open OMA.S_mo_334424

namespace Proof_mo_334424

theorem main : (∀ (d m X : ℕ) (Q R : Fin m → MvPolynomial (Fin d) ℤ),
    (2*X+1)^d ≤ (hits (rationalValue Q R) X).card) ∧
    ∀ d : ℕ, (∀ c : ℤ, exampleDen d ≠ MvPolynomial.C c) ∧
      (∀ x : Fin (d+1) → ℝ, 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x (exampleDen d)) ∧
      ∀ X : ℕ, (hits (rationalValue (fun _ : Fin 1 => exampleDen d)
        (fun _ : Fin 1 => exampleDen d)) X).card = (2*X+1)^(d+2) := by
  classical
  have ci (X : ℕ) : (interval X).card = 2*X+1 := by rw [interval,Int.card_Icc]; omega
  have cb (d X : ℕ) : (base d X).card = (2*X+1)^d := by
    rw [base,Fintype.card_piFinset_const,ci]
  constructor
  · intro d m X Q R
    have sub : base d X ×ˢ ({0} : Finset ℤ) ⊆ hits (rationalValue Q R) X := by
      rintro ⟨x,t⟩ hp
      obtain ⟨hx,ht⟩ := Finset.mem_product.mp hp
      obtain rfl := Finset.mem_singleton.mp ht
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hx,by simp [interval]⟩,0,by simp [rationalValue]⟩
    simpa [Finset.card_product,cb] using Finset.card_le_card sub
  · intro d
    refine ⟨?_,?_,?_⟩
    · intro c h
      have h0 := congrArg (MvPolynomial.eval (fun _ : Fin (d+1) => (0:ℤ))) h
      have h1 := congrArg (MvPolynomial.eval (fun _ : Fin (d+1) => (1:ℤ))) h
      simp [exampleDen] at h0 h1
      omega
    · intro x
      simp only [exampleDen, MvPolynomial.eval₂_add,MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X,MvPolynomial.eval₂_one]
      positivity
    · intro X
      have all : hits (rationalValue (fun _ : Fin 1 => exampleDen d) (fun _ : Fin 1 => exampleDen d)) X =
          base (d+1) X ×ˢ interval X := by
        apply Finset.filter_true_of_mem
        rintro ⟨x,t⟩ _
        refine ⟨t,?_⟩
        have hn : ((MvPolynomial.eval x (exampleDen d) : ℤ) : ℚ) ≠ 0 := by
          exact_mod_cast (show (MvPolynomial.eval x (exampleDen d) : ℤ) ≠ 0 by
            simp [exampleDen]; positivity)
        simp [rationalValue,Fin.sum_univ_one,hn]
      rw [all,Finset.card_product,cb,ci]
      ring

end Proof_mo_334424

theorem OMA.solution : type_of% @OMA.S_mo_334424.main := Proof_mo_334424.main
