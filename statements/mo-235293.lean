import Mathlib

/-!
# Distance comparison in submanifold versus in the underlying manifold

Source: https://mathoverflow.net/questions/235293
Credit: @xor2k

Text source: no cached copy of the page was available; the question text below is taken from the
catalogue copy of the question, and the answers on the page were not available (not checked).

The question (MathOverflow 235293) reads:
  Let $(M,g)$ be the (underlying) manifold, $(S,g|)$ be a submanifold. Let $a,b,c \in S$. It's not
  in general true that $d_M(a,b)\leq d_M(a,c) \implies d_S(a,b)\leq d_S(a,c)$.
  QUESTION I:
  The above seems to be always locally true if $a,b,c$ are sufficiently close to each other, but
  not globally. Is it really?If it isn't, could you give a counterexample?

(Question II of the post, asking for sufficient conditions on S, is open-ended and not stated.)

What is stated: the positive claim of Question I as asked, in its weakest local form: for every
Riemannian manifold M, every embedded submanifold S of M with the induced metric, and every point
a of S, there is a neighbourhood U of a in S such that for all b, c in U,
d_M(a,b) <= d_M(a,c) implies d_S(a,b) <= d_S(a,c).

Reading choices:
* Riemannian manifold M: a smooth (C^infinity) manifold without boundary, Hausdorff and second
  countable, modelled on a finite dimensional real normed space, with a smooth Riemannian metric on
  its tangent bundle (Mathlib: RiemannianBundle and IsContMDiffRiemannianBundle). d_M is the
  Riemannian distance of M, Mathlib's riemannianEDist (infimum of lengths of C^1 paths).
* Submanifold S: a smooth manifold without boundary, Hausdorff and second countable, modelled on a
  finite dimensional real normed space, together with a smooth embedding f of S into M: f is
  smooth, a topological embedding, and an immersion (injective differential at every point).
* Induced metric g| and d_S: the length of a C^1 path in S for the pulled back metric f^*g is the
  M-length of its image under f, so d_S(a,b) is the infimum of the M-lengths (pathELength) of
  f composed with gamma, over paths gamma in S from a to b, C^1 on [0,1] (the same path class as
  riemannianEDist uses). This is the intrinsic distance of (S, g|).
* Locally: weakest form; a is the base point and only b, c are required to be close to a (the
  version with a, b, c all in a neighbourhood of a point p implies this one, taking a = p).
* The distances take values in [0, infinity] (extended nonnegative reals).

Disclosure: answers on the page were not available offline, so it is not known whether an answer
on the page settles the question.
-/

namespace OMA.S_mo_235293

open Manifold Bundle Set Filter Topology
open scoped ENNReal ContDiff

/-- The intrinsic distance of a submanifold given by an embedding f of S into M, for the induced
metric: infimum of the M-lengths of the images of C^1 paths in S from a to b. -/
noncomputable def subDist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type} [TopologicalSpace HS]
    (IS : ModelWithCorners ℝ ES HS) {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
    (f : S → M) (a b : S) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → S) (_ : γ 0 = a) (_ : γ 1 = b) (_ : ContMDiffOn 𝓘(ℝ, ℝ) IS 1 γ (Icc 0 1)),
    pathELength I (f ∘ γ) 0 1

/-- Question I: the distance comparison passes from M to the submanifold S locally. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace H M] [IsManifold I ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace I x)]
      [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
      (ES : Type) [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
      (HS : Type) [TopologicalSpace HS] (IS : ModelWithCorners ℝ ES HS) [IS.Boundaryless]
      (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [ChartedSpace HS S] [IsManifold IS ∞ S]
      (f : S → M), ContMDiff IS I ∞ f → Topology.IsEmbedding f →
        (∀ x : S, Function.Injective (mfderiv IS I f x)) →
        ∀ a : S, ∃ U ∈ 𝓝 a, ∀ b ∈ U, ∀ c ∈ U,
          riemannianEDist I (f a) (f b) ≤ riemannianEDist I (f a) (f c) →
            subDist I IS f a b ≤ subDist I IS f a c := by
  sorry

end OMA.S_mo_235293
