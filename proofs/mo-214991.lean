import OMAStatements.S_mo_214991
import Mathlib

namespace OMA.P214991

open MvPolynomial

lemma eval_fst {n : ℕ} (P : MvPolynomial (Fin (n + 1)) (ℤ × ℤ)) (v : Fin (n + 1) → ℤ × ℤ) :
    (eval v P).1 = eval₂ (RingHom.fst ℤ ℤ) (fun j => (v j).1) P := by
  have := eval₂_comp_left (RingHom.fst ℤ ℤ) (RingHom.id _) v P
  simpa [Function.comp_def] using this

lemma eval_snd {n : ℕ} (P : MvPolynomial (Fin (n + 1)) (ℤ × ℤ)) (v : Fin (n + 1) → ℤ × ℤ) :
    (eval v P).2 = eval₂ (RingHom.snd ℤ ℤ) (fun j => (v j).2) P := by
  have := eval₂_comp_left (RingHom.snd ℤ ℤ) (RingHom.id _) v P
  simpa [Function.comp_def] using this

end OMA.P214991

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214991.main) := by
  intro h
  obtain ⟨n, P, hP⟩ := h (ℤ × ℤ)
  obtain ⟨x, hx⟩ := (hP ((1 : ℤ), (0 : ℤ))).mp (by simp)
  obtain ⟨y, hy⟩ := (hP ((0 : ℤ), (1 : ℤ))).mp (by simp)
  let z : Fin n → ℤ × ℤ := fun j => ((y j).1, (x j).2)
  have e1 : (fun j => ((Fin.cons (0 : ℤ × ℤ) z : Fin (n + 1) → ℤ × ℤ) j).1) =
      fun j => ((Fin.cons (((0 : ℤ), (1 : ℤ)) : ℤ × ℤ) y : Fin (n + 1) → ℤ × ℤ) j).1 := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [z]
  have e2 : (fun j => ((Fin.cons (0 : ℤ × ℤ) z : Fin (n + 1) → ℤ × ℤ) j).2) =
      fun j => ((Fin.cons (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) x : Fin (n + 1) → ℤ × ℤ) j).2 := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [z]
  have h0 : MvPolynomial.eval (Fin.cons (0 : ℤ × ℤ) z) P = 0 := by
    ext
    · rw [OMA.P214991.eval_fst, e1, ← OMA.P214991.eval_fst, hy]
    · rw [OMA.P214991.eval_snd, e2, ← OMA.P214991.eval_snd, hx]
  have : (0 : ℤ × ℤ) ∈ {t : ℤ × ℤ | t ≠ 0} := (hP 0).mpr ⟨z, h0⟩
  exact this rfl
