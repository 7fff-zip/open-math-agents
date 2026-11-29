import Mathlib

/-!
# Iriyeh-Shibata equipartition lemma for origin-symmetric convex bodies in R^3

Source: https://mathoverflow.net/questions/271972
Credit: @LordMike

Let $K$ be an origin-symmetric convex body in $\mathbb R^3$. There exist three planes through the origin splitting $K$ into $8$ parts of equal volume and such that each two of these planes split the cross-section of $K$ by the third one into $4$ parts of equal area.

Reading used here: the question asks for a simpler proof; the formalized claim is the lemma itself. Convex body = convex,
compact, nonempty interior. The three planes are `{x | inner (n i) x = 0}` with linearly independent normals (so they are
distinct and cut space into 8 open octant-type parts; planes have measure zero, so open parts lose nothing). Volume is
Lebesgue measure, area of a cross-section is `μH[2]` (Hausdorff measure) on the plane.
-/

namespace OMA.S_mo_271972

open MeasureTheory

/-- Open sign-sector: for `j ∈ I`, `inner (n j) x` is positive if `s j` and negative otherwise. -/
def sector (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool) (I : Finset (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j ∈ I, if s j then 0 < inner ℝ (n j) x else inner ℝ (n j) x < 0}

theorem main : ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) → ∃ n : Fin 3 → EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ n ∧
      (∀ s, volume (K ∩ sector n s Finset.univ) = volume K / 8) ∧
      ∀ i s, μH[2] (K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n s (Finset.univ.erase i)) =
        μH[2] (K ∩ {x | inner ℝ (n i) x = 0}) / 4 := by
  sorry

end OMA.S_mo_271972
