import Mathlib

/-!
# OEIS A352177: Counting optimal symmetric Toeplitz anti-Hadamard matrices

Source: https://oeis.org/A352177

The matrices are nonsingular zero-one matrices. The squared Frobenius
norm of the inverse equals the sum of the inverse squares of the
singular values. The count formula is the coefficient description of
the generating function conjectured in the source.
-/

namespace OMA.S_oeis_a352177

def Admissible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  M.det ≠ 0 ∧
    (∀ i j, M i j = 0 ∨ M i j = 1) ∧
    ∀ i j k l, Nat.dist i.val j.val = Nat.dist k.val l.val → M i j = M k l

noncomputable def score {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun j => ((M⁻¹) i j) ^ 2))

def IsOptimal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  Admissible M ∧ ∀ N : Matrix (Fin n) (Fin n) ℚ, Admissible N → score N ≤ score M

theorem main :
    ∀ n : ℕ, 0 < n →
      {M : Matrix (Fin n) (Fin n) ℚ | IsOptimal M}.ncard =
        1 + (if n = 2 ∨ n = 4 ∨ n = 9 then 1 else if n = 6 then 2 else 0) := by
  sorry

end OMA.S_oeis_a352177
