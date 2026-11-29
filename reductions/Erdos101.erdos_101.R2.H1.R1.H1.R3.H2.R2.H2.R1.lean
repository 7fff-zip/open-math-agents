import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2

/-!
# Anchor-pencil counting removes the dense regime (`Erdos101.R2.H1.R1.H1.R3.H2.R2.H2.R1`)

The step asks, for every anchor constant `C` and every density `η > 0`, for a dense line-injective
family of collinear triples on the sixteen-anchor-disjoint four-point lines `A` of `W`, carrying a
reciprocal co-weight `u` with center-ratio constancy. We split by the size of `η` against `C`.

`H1` (anchor-pencil bound, a counting lemma about the hypotheses only): if `W` has no five
collinear points, `B ⊆ W`, and every line of `A` is a four-point line of `W` avoiding `B` whose four
points each lie on two distinct anchor lines with sixteen distinct anchors in `B`, then
`24 * |A| ≤ |B| ^ 2 * |W|`.
Sketch: each line `L` of `A` meets eight distinct anchor lines, two at each of its four points (two
of them cannot coincide: an anchor line through two points of `L` would be `L`, and `L` avoids `B`).
An anchor line `line[a, b]` with `a, b ∈ B` carries at most two points of `W \ B` (together with `a`
and `b`, three of them would give five collinear points of `W`). A point of `W` lies on at most
`(|W| - 1) / 3` lines of `A`, since the other three points of those lines are pairwise disjoint.
Hence `8 |A| ≤ (|B| (|B| - 1) / 2) * 2 (|W| - 1) / 3`.

`H2` (the core, in the regime `24 η ≤ C`): the step with the extra premise `24 * η ≤ C`, and with
`24 η |W| ≤ |B| ^ 2` as a further premise: a dense family forces a large anchor set, since
`24 η |W| ^ 2 ≤ 24 |A| ≤ |B| ^ 2 |W|`.

`main`: when `C < 24 η` the premises of the step cannot hold for any nonempty `W`, because
`24 η |W| ^ 2 ≤ 24 |A| ≤ |B| ^ 2 |W| ≤ C |W| ^ 2`. Otherwise `H1` gives `24 η |W| ≤ |B| ^ 2` and
`H2` applies.
-/

-- Credit: @usjpin

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Anchor-pencil bound: sixteen-anchor-disjoint four-point lines avoiding `B` number at most
`|B| ^ 2 * |W| / 24`. -/
def H1 : Prop :=
  ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (W : Set ℝ²) → B ⊆ W →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
        ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
        p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
        ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
          line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
          line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
          line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
          line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
    24 * A.card ≤ B.card ^ 2 * W.card

/-- The step in the regime `24 * η ≤ C`, the only regime in which its premises can hold. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → 24 * η ≤ (C : ℝ) → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
        24 * η * (W.card : ℝ) ≤ (B.card : ℝ)^2 →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
          ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
            ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
            p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
            ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
              line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
              line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
              line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
              line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
        ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
          ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
            (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
              (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
            (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
              t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
                t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 C η hη
  by_cases hC : 24 * η ≤ (C : ℝ)
  · obtain ⟨ρ, hρ, N, hN⟩ := h2 C η hη hC
    refine ⟨ρ, hρ, max N 1, ?_⟩
    intro W B hNW hW5 _ hB hBC A hA hL
    have hW1 : 1 ≤ W.card := le_trans (le_max_right N 1) hNW
    have hcount : 24 * A.card ≤ B.card ^ 2 * W.card := h1 W B A hW5 hB hL
    have hcountR : (24 : ℝ) * A.card ≤ (B.card : ℝ) ^ 2 * W.card := by exact_mod_cast hcount
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
    have h5 : 24 * (η * (W.card : ℝ) ^ 2) ≤ 24 * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have h6 : 24 * η * (W.card : ℝ) * W.card ≤ (B.card : ℝ) ^ 2 * W.card := by
      nlinarith [h5, hcountR]
    have hbig : 24 * η * (W.card : ℝ) ≤ (B.card : ℝ) ^ 2 := le_of_mul_le_mul_right h6 hWpos
    exact hN W B (le_trans (le_max_left N 1) hNW) hW5 hB hBC A hA hbig hL
  · refine ⟨1, one_pos, 1, ?_⟩
    intro W B hN hW5 _ hB hBC A hA hL
    exfalso
    have hcount : 24 * A.card ≤ B.card ^ 2 * W.card := h1 W B A hW5 hB hL
    have hcountR : (24 : ℝ) * A.card ≤ (B.card : ℝ) ^ 2 * W.card := by exact_mod_cast hcount
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
    have hW2pos : (0 : ℝ) < (W.card : ℝ) ^ 2 := by positivity
    have h3 : (B.card : ℝ) ^ 2 * W.card ≤ (C : ℝ) * W.card * W.card :=
      mul_le_mul_of_nonneg_right hBC hWpos.le
    have hlt : (C : ℝ) < 24 * η := lt_of_not_ge hC
    have h4 : (C : ℝ) * (W.card : ℝ) ^ 2 < 24 * η * (W.card : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hlt hW2pos
    have h5 : 24 * (η * (W.card : ℝ) ^ 2) ≤ 24 * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    nlinarith [h3, h4, h5, hcountR]

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1
