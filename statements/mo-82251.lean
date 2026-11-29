import Mathlib

/-!
# Does the nerve of a category have a right adjoint?

Source: https://mathoverflow.net/questions/82251
Credit: @xor2k

The question (MathOverflow 82251) asks:
  Taking the nerve of a groupoid gives a simplicial set. This is functorial
  $N:{\mathbf{Grpd}}\to {\mathbf{sSet}}$. [...] Does the nerve $N$ have a right adjoint?
  Even better, does $N:{\mathbf{Cat}}\to{\mathbf{sSet}}$ have a right adjoint?

What is stated: the answer NO to both questions, as one conjunction: neither the nerve functor
on groupoids nor the nerve functor on categories is a left adjoint. The last paragraph of the
post (asking instead for a right adjoint up to homotopy, internal to an (infinity,1)-topos) is
an open-ended request without a precise statement and is not stated.

Conventions:
* `Cat.{v, u}` is the category of small categories (objects in `Type u`, morphisms in `Type v`),
  `Grpd.{v, u}` the category of small groupoids, `SSet` simplicial sets (in the matching
  universe `max u v`). Both universes are arbitrary.
* The nerve on categories is Mathlib's `nerveFunctor`; the nerve on groupoids is the nerve of
  the underlying category, `Grpd.forgetToCat ⋙ nerveFunctor`.
* A functor has a right adjoint exactly when it is a left adjoint (`Functor.IsLeftAdjoint`).
-/

namespace OMA.S_mo_82251

open CategoryTheory

universe v u

theorem main :
    ¬ (Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u}).IsLeftAdjoint ∧
      ¬ (nerveFunctor.{v, u}).IsLeftAdjoint := by
  sorry

end OMA.S_mo_82251
