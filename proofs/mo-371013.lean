import OMAStatements.S_mo_371013
import Mathlib

namespace OMA.P_mo_371013

open Polynomial OMA.S_mo_371013

private theorem finite_roots (tests : List (Polynomial R)) :
    {q : R | ∃ r ∈ tests, r ≠ 0 ∧ r.eval q = 0}.Finite := by
  induction tests with
  | nil => simp
  | cons r rs ih =>
    by_cases hr : r = 0
    · subst r
      simpa using ih
    · convert (finite_setOfPred_isRoot hr).union ih using 1
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_cons, IsRoot.def]
      aesop

private theorem main : ¬ ∀ (n : ℕ) (P : Polynomial (MvPolynomial (Fin n) (ZMod 2))),
    ∃ tests : List (MvPolynomial (Fin n) R),
      ∀ Q Q' : Fin n → R,
        (∀ r ∈ tests, MvPolynomial.eval Q r = 0 ↔ MvPolynomial.eval Q' r = 0) →
        ((∀ Y : R, P.eval₂ (MvPolynomial.aeval Q).toRingHom Y ≠ 0) ↔
          (∀ Y : R, P.eval₂ (MvPolynomial.aeval Q').toRingHom Y ≠ 0)) := by
  intro h
  let P : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) := X ^ 2 - C (MvPolynomial.X 0)
  obtain ⟨tests, htests⟩ := h 1 P
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  obtain ⟨q₀, hq₀⟩ :=
    Set.exists_upper_bound_image _ natDegree (finite_roots (tests.map e))
  let n := q₀.natDegree + 1
  have hlarge (q : R) (hq : q₀.natDegree < q.natDegree)
      (r : MvPolynomial (Fin 1) R) (hr : r ∈ tests) :
      MvPolynomial.eval (fun _ ↦ q) r = 0 ↔ (e r : Polynomial R) = 0 := by
    have heval : (e r : Polynomial R).eval q = MvPolynomial.eval (fun _ ↦ q) r :=
      MvPolynomial.eval₂_const_uniqueAlgEquiv
    rw [← heval]
    constructor
    · intro he
      by_contra hne
      exact (not_le_of_gt hq) (hq₀ q ⟨e r, List.mem_map_of_mem hr, hne, he⟩)
    · intro he
      simp [he]
  have heq := htests (fun _ ↦ X ^ (2 * n)) (fun _ ↦ X ^ (2 * n + 1)) (by
    intro r hr
    rw [hlarge _ _ r hr, hlarge _ _ r hr]
    all_goals rw [natDegree_X_pow]; dsimp [n]; omega)
  have hodd : ∀ Y : R,
      P.eval₂ (MvPolynomial.aeval (fun _ ↦ X ^ (2 * n + 1))).toRingHom Y ≠ 0 := by
    intro Y hy
    have he : Y ^ 2 = (X : R) ^ (2 * n + 1) := by
      simpa [P, eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] using hy
    have hd := congrArg natDegree he
    rw [natDegree_pow, natDegree_X_pow] at hd
    omega
  have heven := heq.mpr hodd (X ^ n)
  exact heven (by simp [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, pow_mul'])

end OMA.P_mo_371013

theorem OMA.solution : type_of% @OMA.S_mo_371013.main := OMA.P_mo_371013.main
