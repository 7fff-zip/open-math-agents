import Mathlib

/-!
# Whitehead conjecture

Source: https://en.wikipedia.org/wiki/Whitehead_conjecture
Credit: @LordMike

"every connected subcomplex of a two-dimensional aspherical CW complex is aspherical."

Reading used here: `C` is a CW complex in a Hausdorff space `X` with all cells of dimension at most 2
(`skeleton C 2 = C`), aspherical meaning all homotopy groups `π_ n` with `n ≥ 2` vanish at every
basepoint. Every connected subcomplex `E` of `C` is then aspherical in the same sense.
-/

namespace OMA.S_wp_whitehead_conjecture

open Topology RelCWComplex

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (skeleton C 2 : Set X) = C → (∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x)) →
    ∀ E : Subcomplex C, IsConnected (E : Set X) →
      ∀ n ≥ 2, ∀ x : (E : Set X), Subsingleton (π_ n (E : Set X) x) := by
  sorry

end OMA.S_wp_whitehead_conjecture
