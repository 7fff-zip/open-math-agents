import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
A polynomial-degree complete intersection containing a finite sample
allows a bound in terms of the charge count and the two hypersurface degrees.
The sample may be chosen arbitrarily large if the uniform count fails.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4

open Arxiv.«2607.27197»

/-- Count a finite Morse sample contained in a proper complete intersection. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ (T : Finset (EuclideanSpace ℝ (Fin 3))) (P Q : MvPolynomial (Fin 3) ℝ),
      (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      P ≠ 0 → Q ≠ 0 → IsRelPrime P Q →
      (∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0 ∧
        MvPolynomial.eval (fun j => x j) Q = 0) →
      T.card ≤ C * n^3 * (P.totalDegree + 1)^2 * (Q.totalDegree + 1)^2

/-- A finite equilibrium sample admits two relatively prime hypersurfaces
of polynomially bounded degrees containing it. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ equilibria q a) →
      ∃ P Q : MvPolynomial (Fin 3) ℝ,
        P ≠ 0 ∧ Q ≠ 0 ∧ IsRelPrime P Q ∧
        P.totalDegree ≤ B*n^d ∧ Q.totalDegree ≤ B*n^d ∧
        ∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0 ∧
          MvPolynomial.eval (fun j => x j) Q = 0

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  rintro ⟨C, hcount⟩ ⟨B, d, hcover⟩
  refine ⟨C*(B+1)^4, 3+d*4, ?_⟩
  intro n hn q a ha hq hmorse
  let M : ℕ := C*(B+1)^4*n^(3+d*4)
  by_contra! hlarge
  have hsample : ((M+1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hScard⟩ := Set.exists_subset_encard_eq hsample
  let hf := Set.finite_of_encard_eq_coe hScard
  let T := hf.toFinset
  have hsize : T.card = M+1 := by
    exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hScard
  have hT : ∀ x ∈ T, x ∈ equilibria q a :=
    fun x hx => hS (hf.mem_toFinset.mp hx)
  obtain ⟨P, Q, hP, hQ, hPQ, hPdeg, hQdeg, hvanish⟩ :=
    hcover n hn q a ha hq hmorse T hT
  have hcountT := hcount n hn q a ha hq T P Q
    (fun x hx => ⟨hT x hx, hmorse x (hT x hx)⟩) hP hQ hPQ hvanish
  have hdeg : B*n^d+1 ≤ (B+1)*n^d := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.succ_le_of_lt (pow_pos hn d)) _
  have hP' := (Nat.add_le_add_right hPdeg 1).trans hdeg
  have hQ' := (Nat.add_le_add_right hQdeg 1).trans hdeg
  have hbound : T.card ≤ M := calc
    T.card ≤ C*n^3*(P.totalDegree+1)^2*(Q.totalDegree+1)^2 := hcountT
    _ ≤ C*n^3*(((B+1)*n^d)^2)*(((B+1)*n^d)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP' 2))
        (Nat.pow_le_pow_left hQ' 2)
    _ = M := by simp only [M, pow_add, pow_mul, mul_pow]; ring
  rw [hsize] at hbound
  exact (Nat.not_succ_le_self M) hbound

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4
