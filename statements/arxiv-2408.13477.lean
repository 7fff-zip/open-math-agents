import Mathlib

open Filter NumberField
open scoped Topology

namespace OMA.S_arxiv_2408_13477

noncomputable def polynomialIterate {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ) : Polynomial R :=
  ((fun q : Polynomial R => q.comp f)^[n]) Polynomial.X

def HasWanderingCriticalPoint {K : Type*} [Field K] (f : Polynomial K) : Prop :=
  let F := AlgebraicClosure K
  ∃ x : F, f.derivative.eval₂ (algebraMap K F) x = 0 ∧
    ¬ (Set.range fun n : ℕ => ((f.eval₂ (algebraMap K F))^[n]) x).Finite

/-- Reduce the polynomial using an integral numerator and an invertible denominator. -/
def IsStableAt {K : Type*} [Field K] [NumberField K] (f : Polynomial K)
    (c : 𝓞 K) (g : Polynomial (𝓞 K)) (P : Ideal (𝓞 K)) : Prop :=
  ∃ hP : P.IsMaximal, P ≠ ⊥ ∧ c ∉ P ∧
    letI : P.IsMaximal := hP
    letI := Ideal.Quotient.field P
    let q := Polynomial.C ((Ideal.Quotient.mk P c)⁻¹) * g.map (Ideal.Quotient.mk P)
    q.natDegree = f.natDegree ∧ ∀ n : ℕ, Irreducible (polynomialIterate q (n + 1))

def primeIdealsBelow (K : Type*) [Field K] [NumberField K] (X : ℕ) :=
  {P : Ideal (𝓞 K) // P.IsMaximal ∧ P ≠ ⊥ ∧ Nat.card ((𝓞 K) ⧸ P) ≤ X}

/-- Conjecture 1.7, the stable primes of a postcritically infinite polynomial have density zero. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (f : Polynomial K),
      HasWanderingCriticalPoint f →
      ∃ (c : 𝓞 K) (g : Polynomial (𝓞 K)), c ≠ 0 ∧
        g.map (algebraMap (𝓞 K) K) = Polynomial.C (algebraMap (𝓞 K) K c) * f ∧
        Tendsto (fun X : ℕ =>
          (Nat.card {P : primeIdealsBelow K X // IsStableAt f c g P.val} : ℝ) /
          (Nat.card (primeIdealsBelow K X) : ℝ)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2408_13477
