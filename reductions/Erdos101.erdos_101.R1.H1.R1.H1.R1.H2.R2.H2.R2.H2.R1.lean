import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2

/-!
# Two fixed third vertices for the noncollinear Menelaus configurations

The parent permits the third vertices to depend on each base pair. Count incidences of
base pairs with ordered pairs of distinct third vertices. At least η³ n² / 16 base
pairs admit the same two third vertices once n ≥ 4 / η. The remaining geometric step
can therefore fix two pencils of lines globally while keeping a positive density
of base pairs and a linear-sized witness set on each base. The two marked vertices
satisfy both Menelaus nonvanishing conditions for every retained base pair.

The parent reduction is due to @tsik2011-dev (PR #56874).
Credit: @CodeWhale44. This reduction and the counting proof were developed with Codex.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- An ordered pair repeated across quadratically many dense rows. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
  ∀ (X Y : Type) [Fintype Y] (P : Finset X) (W : X → Finset Y) (n : ℕ),
    N ≤ n → Fintype.card Y ≤ n → η * (n : ℝ)^2 ≤ P.card →
    (∀ a ∈ P, (η / 2) * n ≤ (W a).card) →
    ∃ u v : Y, u ≠ v ∧ δ * (n : ℝ)^2 ≤ (P.filter (fun a => u ∈ W a ∧ v ∈ W a)).card

/-- Curve capture with two fixed, distinct third vertices in every retained row. -/
def H2 : Prop :=
  ∀ η κ : ℝ, 0 < η → 0 < κ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ c₁ c₂ : W3, c₁ ≠ c₂ →
      ∀ P : Finset (W1 × W2), κ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ P.card →
        (∀ ab ∈ P, ∃ z : W3, ∃ w : ℝ, w ≠ 0 ∧ w ≠ 1 ∧
          (z : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (ab.2 : ℝ²) w ∧
          ∃ S : Finset W3, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S.card ∧ c₁ ∈ S ∧ c₂ ∈ S ∧
            ∀ c ∈ S, (c : ℝ²) ∉ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] ∧
              ∃ x : W1, ∃ y : W2, ∃ u v : ℝ,
                u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧
                (x : ℝ²) = AffineMap.lineMap (ab.2 : ℝ²) (c : ℝ²) u ∧
                (y : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (c : ℝ²) v ∧
                w * u * (1 - v) + (1 - w) * (1 - u) * v ≠ 0) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H2 := by
  classical
  intro ext geom η hη
  obtain ⟨δ, hδ, N₁, pick⟩ := ext η hη
  obtain ⟨d, ρ, hρ, N₂, curve⟩ := geom η δ hη hδ
  refine ⟨d, ρ, hρ, max N₁ N₂, ?_⟩
  intro W1 W2 W3 h12 h13 h23 hN hnc P hP wit
  choose z w h0 h1 hz S hS hgood using wit
  let row (a : W1 × W2) := if ha : a ∈ P then S a ha else ∅
  have hc3 : Fintype.card W3 ≤ (W1 ∪ W2 ∪ W3).card := by
    rw [Fintype.card_coe]
    exact Finset.card_le_card Finset.subset_union_right
  obtain ⟨c₁, c₂, hne, hret⟩ := pick (W1 × W2) W3 P row _
    ((le_max_left _ _).trans hN) hc3 hP (by
      intro a ha
      simpa [row, ha] using hS a ha)
  apply curve W1 W2 W3 h12 h13 h23 ((le_max_right _ _).trans hN) hnc c₁ c₂ hne
    (P.filter fun a => c₁ ∈ row a ∧ c₂ ∈ row a) (by convert hret using 1 <;> congr 2 <;> ext a <;> simp)
  intro a ha
  obtain ⟨hap, hc₁, hc₂⟩ := Finset.mem_filter.mp ha
  exact ⟨z a hap, w a hap, h0 a hap, h1 a hap, hz a hap, S a hap, hS a hap,
    by simpa [row, hap] using hc₁, by simpa [row, hap] using hc₂, hgood a hap⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1
