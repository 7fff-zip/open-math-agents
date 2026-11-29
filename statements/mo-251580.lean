import Mathlib

/-!
# Cellular basis of two isomorphic group algebras

Source: https://mathoverflow.net/questions/251580
Credit: @xor2k

The question (MathOverflow 251580) reads:
  Let $W_1, W_2$ be two groups and $\varphi: W_1 \to W_2$ a group isomorphism. For a commutative
  Noetherian integral domain $R$, we have a $R$-linear isomorphism
  $\overline{\varphi}: R[W_1] \to R[W_2]$.
  Suppose that $R[W_1]$ is a cellular algebra with cell basis $\{c_1, \ldots, c_n\}$. Whether
  $\{\overline{\varphi}(c_1), \ldots, \overline{\varphi}(c_n)\}$ is a cell basis of $R[W_2]$?

What is stated: the answer YES, for every commutative Noetherian integral domain `R`, all groups
`W_1`, `W_2`, every group isomorphism `φ` and every cell basis `c_1, ..., c_n` of `R[W_1]`.

Conventions and reading choices:
* `R[W]` is `MonoidAlgebra R W`; `φ̄` is the `R`-linear extension of `φ`
  (`MonoidAlgebra.mapDomainLinearMap R R φ`, sending the basis element `g` to `φ g`).
* Cell basis, after Graham and Lehrer (Cellular algebras, Invent. Math. 123 (1996), Definition
  1.1): a family `c : Fin n → A` is a cell basis of the `R`-algebra `A` if there are a finite
  partially ordered set `Λ`, finite sets `M λ`, a bijection `C` from the pairs `(S, T)` in
  `M λ × M λ` (over all `λ`) to the indices `1, ..., n` (so `c (C (λ, S, T))` is the element
  written `C^λ_{S,T}`) and an `R`-linear map `star : A → A` such that
  (C1) `c` is an `R`-basis of `A` (linearly independent and spanning);
  (C2) `star` is an anti-involution (`star (x y) = star y * star x`, `star (star x) = x`) with
  `star (C^λ_{S,T}) = C^λ_{T,S}`;
  (C3) for all `a`, `λ`, `S` there are scalars `r (S')`, independent of `T`, with
  `a C^λ_{S,T} - Σ_{S'} r (S') C^λ_{S',T}` in the `R`-span of all `C^μ_{U,V}` with `μ < λ`.
* The conclusion asks only that the family `φ̄ (c_1), ..., φ̄ (c_n)` be a cell basis for some
  cell datum (the weakest reading of the question; the proof in fact keeps `Λ`, `M` and the
  labelling of the original datum).
* The hypotheses that `R` is Noetherian and a domain are kept as in the question, although they
  are not needed.
-/

namespace OMA.S_mo_251580

/-- The family `c : Fin n → A` is a cell basis of the `R`-algebra `A` in the sense of Graham and
Lehrer. -/
def IsCellBasis (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (c : Fin n → A) : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (_ : Fintype Λ) (M : Λ → Type) (_ : ∀ l, Fintype (M l))
    (C : (Σ l, M l × M l) ≃ Fin n) (star : A →ₗ[R] A),
    -- (C1) the family is an `R`-basis of `A`
    LinearIndependent R c ∧ Submodule.span R (Set.range c) = ⊤ ∧
    -- (C2) `star` is an anti-involution exchanging the two labels
    (∀ x y : A, star (x * y) = star y * star x) ∧ (∀ x : A, star (star x) = x) ∧
    (∀ (l : Λ) (S T : M l), star (c (C ⟨l, S, T⟩)) = c (C ⟨l, T, S⟩)) ∧
    -- (C3) the multiplication rule modulo the span of the cells below `l`
    ∀ (a : A) (l : Λ) (S : M l), ∃ r : M l → R, ∀ T : M l,
      a * c (C ⟨l, S, T⟩) - ∑ S', r S' • c (C ⟨l, S', T⟩) ∈
        Submodule.span R {x | ∃ (μ : Λ) (U V : M μ), μ < l ∧ x = c (C ⟨μ, U, V⟩)}

/-- The image under `φ̄` of a cell basis of `R[W_1]` is a cell basis of `R[W_2]`. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (W₁ W₂ : Type*) [Group W₁] [Group W₂] (φ : W₁ ≃* W₂) (n : ℕ)
    (c : Fin n → MonoidAlgebra R W₁),
    IsCellBasis R c → IsCellBasis R (fun i => MonoidAlgebra.mapDomainLinearMap R R φ (c i)) := by
  sorry

end OMA.S_mo_251580
