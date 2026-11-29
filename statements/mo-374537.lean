import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.ZMod.Basic

/-!
# Appending Vandermonde rows to a systematic encoder

A code that recovers from arbitrary erasures requires every square submatrix
on k rows of the full encoder to be invertible. Invertibility of the appended
Vandermonde matrix alone does not ensure that property, as witnessed over F₂.

Source: https://mathoverflow.net/questions/374537
-/

namespace OMA.S_mo_374537

/-- Place an identity matrix above the Vandermonde matrix. -/
def encoder (k : ℕ) (x : Fin k → ZMod 2) : Matrix (Fin k ⊕ Fin k) (Fin k) (ZMod 2) :=
  fun i j => i.elim (fun a => (1 : Matrix (Fin k) (Fin k) (ZMod 2)) a j)
    (fun a => Matrix.vandermonde x a j)

theorem main : ¬ ∀ (k : ℕ) (x : Fin k → ZMod 2),
    (Matrix.vandermonde x).det ≠ 0 →
    ∀ rows : Fin k ↪ Fin k ⊕ Fin k,
      ((encoder k x).submatrix rows id).det ≠ 0 := by
  sorry

end OMA.S_mo_374537
