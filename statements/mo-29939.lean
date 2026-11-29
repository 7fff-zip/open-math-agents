import Mathlib

/-!
Source: https://mathoverflow.net/questions/29939

Let A → B be a homomorphism of commutative rings and let M be a B-module
that is flat over A. If q is a prime of B and p is its contraction to A,
then M localized at q is flat over A localized at p. The scalar action
is the restriction along the natural map A_p → B_q.
-/

namespace OMA.S_mo_29939

noncomputable abbrev localizedScalars {A B M : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    Module (Localization.AtPrime p) (LocalizedModule q.primeCompl M) :=
  letI := Localization.AtPrime.algebraOfLiesOver p q
  Module.compHom _ (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))

theorem main :
    ∀ (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
      [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
      (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p],
      Module.Flat A M →
        letI := localizedScalars (M := M) p q
        Module.Flat (Localization.AtPrime p) (LocalizedModule q.primeCompl M) := by sorry

end OMA.S_mo_29939
