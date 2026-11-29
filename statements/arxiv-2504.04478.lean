import Mathlib

/-!
# The v-numbers of powers of the edge ideal of a path

Source: https://arxiv.org/abs/2504.04478, Conjecture 1.
The paper's line graph `L_n` is the path on `n` vertices, with adjacent
indices joined by an edge. Its matching number is `n / 2`.
A prime equal to the colon by a homogeneous element is associated to the
quotient by the ideal, as required in the definition of the v-number.
-/

namespace OMA.S_arxiv_2504_04478

noncomputable def pathIdeal (K : Type*) [Field K] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ i j : Fin n, i.val + 1 = j.val ∧ f = MvPolynomial.X i * MvPolynomial.X j}

noncomputable def squarefreePart {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ a : Fin n →₀ ℕ,
    (∀ i, a i ≤ 1) ∧ f = MvPolynomial.monomial a 1 ∧ f ∈ I}

def witnessDegrees {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Set ℕ :=
  {d | 0 < d ∧ ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous d ∧
    ∃ P : Ideal (MvPolynomial (Fin n) K), P.IsPrime ∧ ∀ g, g ∈ P ↔ g * f ∈ I}

theorem main :
    ∀ (K : Type*) [Field K] (n k : ℕ), 1 ≤ k → k ≤ n / 2 →
      ∃ d, IsLeast (witnessDegrees (pathIdeal K n ^ k)) d ∧
        IsLeast (witnessDegrees (squarefreePart (pathIdeal K n ^ k))) d := by
  sorry

end OMA.S_arxiv_2504_04478
