import Mathlib

/-!
# Discriminant mod 8, degree two case
The question: if `f, g ∈ ℤ[X]` are monic of degree `n`, `f = g` in `𝔽₂[X]` and the
discriminant `Δ_f` is odd, is `Δ_f ≡ Δ_g (mod 8)`? This file formalizes the special
case `n = 2` (using Mathlib's `Polynomial.discr`): for monic integer quadratics
with the same reduction mod 2 and odd discriminant, the discriminants agree mod 8.
The general degree `n` case is not formalized.

Source: https://mathoverflow.net/questions/361251

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_361251

open Polynomial

theorem main : ∀ f g : ℤ[X], f.Monic → g.Monic → f.natDegree = 2 → g.natDegree = 2 →
    f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)) →
    Odd f.discr → f.discr ≡ g.discr [ZMOD 8] := by sorry

end OMA.S_mo_361251
