import Mathlib

/-!
The last-coordinate-zero slice gives the full proposed scale as a lower
bound for every function in the question. Its asserted upper bound also
fails in this generality: with Q = R = 1 + x₁² every point of the box counts.
Here d counts the coordinates preceding the last one.
Source: https://mathoverflow.net/q/334424
-/

namespace OMA.S_mo_334424

noncomputable def interval (X : ℕ) : Finset ℤ := Finset.Icc (-(X:ℤ)) (X:ℤ)

noncomputable def base (d X : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => interval X

noncomputable def rationalValue {d m : ℕ} (Q R : Fin m → MvPolynomial (Fin d) ℤ)
    (x : Fin d → ℤ) (t : ℤ) : ℚ :=
  ∑ i, (MvPolynomial.eval x (Q i) : ℚ) / (MvPolynomial.eval x (R i) : ℚ) * (t:ℚ)^(i.val+1)

noncomputable def hits {d : ℕ} (F : (Fin d → ℤ) → ℤ → ℚ) (X : ℕ) :
    Finset ((Fin d → ℤ) × ℤ) := by
  classical
  exact (base d X ×ˢ interval X).filter fun p => ∃ z : ℤ, F p.1 p.2 = (z:ℚ)

noncomputable def exampleDen (d : ℕ) : MvPolynomial (Fin (d+1)) ℤ := MvPolynomial.X 0 ^ 2 + 1

theorem main : (∀ (d m X : ℕ) (Q R : Fin m → MvPolynomial (Fin d) ℤ),
    (2*X+1)^d ≤ (hits (rationalValue Q R) X).card) ∧
    ∀ d : ℕ, (∀ c : ℤ, exampleDen d ≠ MvPolynomial.C c) ∧
      (∀ x : Fin (d+1) → ℝ, 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x (exampleDen d)) ∧
      ∀ X : ℕ, (hits (rationalValue (fun _ : Fin 1 => exampleDen d)
        (fun _ : Fin 1 => exampleDen d)) X).card = (2*X+1)^(d+2) := by sorry

end OMA.S_mo_334424
