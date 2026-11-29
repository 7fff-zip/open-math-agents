import OMAStatements.S_oeis_a267945
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a267945.main := by
  intro H k hk
  have hk0 : k ≠ 0 := hk.pos.ne'
  have hm : (X ^ k + C 2 : ℤ[X]).Monic := monic_X_pow_add_C 2 hk0
  have hE : (X ^ k + C 2 : ℤ[X]).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      omega
    · intro n hn
      rw [natDegree_X_pow_add_C] at hn
      rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, coeff_C,
        if_neg (by omega : n ≠ k)]
      split_ifs <;> omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_X_pow, coeff_C,
        if_neg (by omega : (0 : ℕ) ≠ k), if_pos rfl]
      norm_num
  have hirr : Irreducible (X ^ k + C 2 : ℤ[X]) :=
    hE.irreducible ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2 Int.prime_two)
      hm.isPrimitive (by rw [natDegree_X_pow_add_C]; exact hk.pos)
  have h := H 2 ![X, X ^ k + C 2] (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_
  · have hinj : Function.Injective (fun m : ℕ => m ^ k + 2) :=
      fun a b hab => Nat.pow_left_injective hk0 (Nat.add_right_cancel hab)
    refine Set.infinite_of_injOn_mapsTo hinj.injOn (fun m hmem => ?_) h
    have h0 : m.Prime := by
      have := (hmem 0).2
      simpa only [Matrix.cons_val_zero, eval_X, Int.natAbs_natCast] using this
    have h1 : (m ^ k + 2).Prime := by
      have := (hmem 1).2
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, eval_add,
        eval_pow, eval_X, eval_C] at this
      rw [show (m : ℤ) ^ k + 2 = ((m ^ k + 2 : ℕ) : ℤ) by simp, Int.natAbs_natCast] at this
      exact this
    exact ⟨h1, m, h0, rfl⟩
  · exact ⟨irreducible_X, by simp⟩
  · refine ⟨hirr, ?_⟩
    show 0 < (X ^ k + C 2 : ℤ[X]).leadingCoeff
    rw [hm.leadingCoeff]
    norm_num
  · intro p hp
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, eval_add, eval_pow, eval_X, eval_C]
    by_cases h3 : p = 3
    · subst h3
      refine ⟨-1, ?_⟩
      rw [hk.neg_one_pow]
      norm_num
    · refine ⟨1, fun hd => ?_⟩
      have h' : p ∣ 3 := by
        rw [one_pow, show (1 : ℤ) * (1 + 2) = ((3 : ℕ) : ℤ) by norm_num] at hd
        exact Int.natCast_dvd_natCast.1 hd
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h')
