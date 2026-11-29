import Mathlib

/-!
# Is the preimage of a Hopf subalgebra a Hopf subalgebra?

Source: https://mathoverflow.net/questions/453436
Credit: @koolkao

## The problem (as the source states it)

Let $F$ and $G$ be Hopf algebras over a field $k$ (in the usual sense, i.e. Hopf algebras in the
category of vector spaces over $k$). Let $\varphi : F \to G$ be a morphism of Hopf algebras (i.e.
$\varphi$ preserves multiplication, comultiplication, unit, counit and antipode), and
$H \subseteq G$ a Hopf subalgebra in $G$ (i.e. $H$ is a Hopf algebra with respect to the
multiplication, comultiplication, unit, counit and antipode induced from $G$).

Question: Is it true that the preimage of $H$,
$$\varphi^{-1}(H) = \{x \in F : \varphi(x) \in H\}$$
is a Hopf subalgebra in $F$?

## Formalization notes

* The answer is no, so `main` states the negation of the claim for all fields `k`, all Hopf
  algebras `F`, `G` over `k`, all Hopf algebra maps and all Hopf subalgebras.
* Hopf algebras are Mathlib's `HopfAlgebra k F` on a ring `F`; no commutativity or finiteness is
  assumed, and the field `k` is arbitrary, as in the source. Types live in `Type`.
* A morphism of Hopf algebras is a bialgebra map `φ : F →ₐc[k] G` (preserving multiplication,
  unit, comultiplication and counit) which also commutes with the antipodes. (For bialgebra maps
  between Hopf algebras the last condition is automatic, but we state it as the source does.)
* Mathlib has no notion of Hopf subalgebra, so `IsHopfSubalgebra` is defined below with the
  standard definition: a subalgebra `S` (so closed under multiplication and containing the unit)
  with `Δ(S) ⊆ S ⊗ S` and `antipode(S) ⊆ S`. Here `S ⊗ S` means the image of `S ⊗[k] S` in
  `F ⊗[k] F` under the inclusion; over a field this map is injective, so this is exactly the
  condition that the induced comultiplication makes `S` a coalgebra. The counit restricts to `S`
  automatically, and the Hopf axioms then hold on `S` because they hold on `F`. Hence this is
  equivalent to the source definition (a subspace that is a Hopf algebra for the induced
  operations).
* The preimage `φ⁻¹(H)` is `Subalgebra.comap` of `H` along `φ` (as an algebra map).
-/

namespace OMA.S_mo_453436

open TensorProduct

/-- `S` is a Hopf subalgebra of the Hopf algebra `F`: a subalgebra with `Δ(S) ⊆ S ⊗ S` (the image
of `S ⊗ S` in `F ⊗ F`) and `antipode(S) ⊆ S`. -/
def IsHopfSubalgebra {k F : Type} [Field k] [Ring F] [HopfAlgebra k F] (S : Subalgebra k F) :
    Prop :=
  (∀ x ∈ S, Coalgebra.comul (R := k) x ∈
      LinearMap.range (TensorProduct.map S.val.toLinearMap S.val.toLinearMap)) ∧
  (∀ x ∈ S, HopfAlgebra.antipode k x ∈ S)

/-- The preimage of a Hopf subalgebra under a Hopf algebra map need not be a Hopf subalgebra. -/
theorem main : ¬ ∀ (k : Type) [Field k] (F G : Type) [Ring F] [Ring G]
    [HopfAlgebra k F] [HopfAlgebra k G] (φ : F →ₐc[k] G),
    (∀ x : F, φ (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (φ x)) →
    ∀ H : Subalgebra k G, IsHopfSubalgebra H →
      IsHopfSubalgebra (H.comap (φ : F →ₐ[k] G)) := by
  sorry

end OMA.S_mo_453436
