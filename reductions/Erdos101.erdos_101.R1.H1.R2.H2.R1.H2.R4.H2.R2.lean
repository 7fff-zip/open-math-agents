import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R2
-- Credit: @Dolcruz

/-!
# Four-slot minimum-degree incidence core for separated 4-point line families

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2` by extracting a four-slot
minimum-degree core from the marked 4-point line family `D`:

1. `H1`: Maximizing the linear potential
   `Φ(D') = |D'| - (δ / 8) * |S| * ∑_{i : Fin 4} |D'.image (fun L => pt L i)|` over subsets
   `D' ⊆ D` yields `D' ⊆ D` with `|D'| ≥ (δ / 2) * |S|²` such that for every `L ∈ D'` and every
   slot `i : Fin 4`, at least `(δ / 8) * |S|` lines of `D'` share the marked point `pt L i` in
   slot `i`.
2. `H2`: The separated four-slot curve-capture problem equipped with the uniform linear
   minimum-degree lower bound `(δ / 4) * |S|` across all four slots (and `A` replaced by the
   active slot-0 support `A' = D'.image (fun L => pt L 0) ⊆ A`).

Because `D' ⊆ D` preserves all four-point line, incidence, and strict x-coordinate separation
hypotheses, and `A' ⊆ A` implies any algebraic curve capturing `c * |S|` points of `A'` captures
at least `c * |S|` points of `A`, `H2` is no stronger than the parent step.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Every dense marked 4-point line family `D` (`δ * |S|² ≤ |D|`, all marked points in `S`)
contains a subfamily `D' ⊆ D` of size at least `(δ / 2) * |S|²` in which every marked point in
every slot `i : Fin 4` has slot-`i` degree at least `(δ / 8) * |S|`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
      δ * (S.card : ℝ) ^ 2 ≤ D.card →
      (∀ L ∈ D, ∀ i : Fin 4, pt L i ∈ S) →
      ∃ D' ⊆ D, (δ / 2) * (S.card : ℝ) ^ 2 ≤ D'.card ∧
        ∀ L ∈ D', ∀ i : Fin 4,
          (δ / 8) * (S.card : ℝ) ≤ (D'.filter (fun M => pt M i = pt L i)).card

/-- Separated four-slot algebraic curve capture equipped with uniform linear minimum degree
`(δ / 4) * |S|` in every slot `i : Fin 4` and exact active slot-0 support `A`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S A : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²), N ≤ S.card → A ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → δ * (S.card : ℝ) ^ 2 ≤ D.card →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ D, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) → (∀ L ∈ D, pt L 0 ∈ A) →
      (∀ p ∈ A, (δ / 4) * (S.card : ℝ) ≤ (D.filter (fun M => pt M 0 = p)).card) →
      (∀ L ∈ D, ∀ i : Fin 4,
        (δ / 4) * (S.card : ℝ) ≤ (D.filter (fun M => pt M i = pt L i)).card) →
      (∀ i j, i ≠ j → (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
        (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (A.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2 := by
  intro hpeel hcore δ hδ
  obtain ⟨d, c, hc, N, hN⟩ := hcore (δ / 2) (by linarith)
  refine ⟨d, c, hc, N, ?_⟩
  intro S A D pt hSN hAS hnc hDcard hDlines hDpt hD0 hsep
  obtain ⟨D', hD'sub, hD'card, hD'deg⟩ :=
    hpeel δ hδ S D pt hDcard (fun L hL i => (hDpt L hL i).1)
  let A' : Finset ℝ² := D'.image (fun L => pt L 0)
  have hA'subA : A' ⊆ A := by
    intro p hp
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
    exact hD0 L (hD'sub hL)
  have hA'deg : ∀ p ∈ A', ((δ / 2) / 4) * (S.card : ℝ) ≤
      (D'.filter (fun M => pt M 0 = p)).card := by
    intro p hp
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
    have hdiv : (δ / 2) / 4 = δ / 8 := by ring
    rw [hdiv]
    exact hD'deg L hL 0
  have hD'deg' : ∀ L ∈ D', ∀ i : Fin 4,
      ((δ / 2) / 4) * (S.card : ℝ) ≤ (D'.filter (fun M => pt M i = pt L i)).card := by
    intro L hL i
    have hdiv : (δ / 2) / 4 = δ / 8 := by ring
    rw [hdiv]
    exact hD'deg L hL i
  have hsep' : ∀ i j, i ≠ j →
      (∀ L ∈ D', ∀ M ∈ D', pt L i 0 < pt M j 0) ∨
      (∀ L ∈ D', ∀ M ∈ D', pt L j 0 < pt M i 0) := by
    intro i j hij
    rcases hsep i j hij with hlt | hgt
    · exact Or.inl (fun L hL M hM => hlt L (hD'sub hL) M (hD'sub hM))
    · exact Or.inr (fun L hL M hM => hgt L (hD'sub hL) M (hD'sub hM))
  obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
    hN S A' D' pt hSN (hA'subA.trans hAS) hnc hD'card
      (fun L hL => hDlines L (hD'sub hL))
      (fun L hL i => hDpt L (hD'sub hL) i)
      (fun L hL => Finset.mem_image_of_mem _ hL)
      hA'deg hD'deg' hsep'
  refine ⟨F, hFne, hFdeg, hFcap.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA'subA)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R2
