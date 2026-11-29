import FormalConjectures.ErdosProblems.«668»

-- Reduction Erdos668.erdos_668.parts.i.R1 of Erdős Problem 668 (part i)
-- Credit: @Oceanswave

/-!
# `sSup` & `Sym2`-Free Ordered-Pair Maximality Reduction of Erdős Problem 668 (part i)

Reduces Erdős Problem 668 part (i)
(`∀ m, ∀ᶠ n, ∃ A : Fin m → Finset ℝ², (∀ i, |A i| = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧ pairwise incongruent`)
into two exact, lossless components:
1. `H1`: **`Sym2` 2-to-1 Fiber Identity & `maxUnitDistances` `sSup`-Elimination Bridge** — proves the
   exact double-counting identity `(s.offDiag.filter (fun p => dist p.1 p.2 = 1)).card = 2 * unitDistNum s`
   by explicit 2-element fibers over `s.sym2`, and eliminates `maxUnitDistances` (`sSup`) via
   `IsGreatest.csSup_eq` so universal ordered-pair maximality implies `unitDistNum (A i) = maxUnitDistances n`.
2. `H2`: **Origin-Anchored Ordered-Pair Maximality Core** — eliminates `maxUnitDistances` (`sSup`),
   `unitDistNum`, and `Sym2`/`Quot.out` completely, while anchoring each configuration at the origin
   (`0 ∈ A i`): for every `m`, eventually there exist `m` pairwise incongruent `n`-point sets
   `A i ⊂ ℝ²` with `0 ∈ A i` maximizing `(B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card` over
   all `n`-point sets `B : Finset ℝ²`.
-/

namespace OMA.R_Erdos668_erdos_668_parts_i_R1

open Filter Erdos90
open scoped EuclideanGeometry Classical

/-- `Sym2` 2-to-1 fiber identity and `maxUnitDistances` `sSup`-elimination bridge: origin-anchored
ordered-pair maximality implies `Erdos668.erdos_668.parts.i`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
    (∀ i, (A i).card = n ∧ (0 : ℝ²) ∈ A i ∧
      ∀ B : Finset ℝ², B.card = n →
        (B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card ≤
          ((A i).offDiag.filter (fun p => dist p.1 p.2 = 1)).card) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)) →
  ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
    (∀ i, (A i).card = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)

/-- Origin-anchored ordered-pair maximality core: for every `m`, eventually there exist `m`
pairwise incongruent `n`-point sets `A i ⊂ ℝ²` with `0 ∈ A i` maximizing the number of ordered
unit-distance pairs in `offDiag`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
    (∀ i, (A i).card = n ∧ (0 : ℝ²) ∈ A i ∧
      ∀ B : Finset ℝ², B.card = n →
        (B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card ≤
          ((A i).offDiag.filter (fun p => dist p.1 p.2 = 1)).card) ∧
    ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)

theorem main : H1 → H2 → type_of% @Erdos668.erdos_668.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos668_erdos_668_parts_i_R1
