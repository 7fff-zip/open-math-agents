import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R4.H2.R3.H2.R2 of step Erdos101.erdos_101.R4.H2.R3.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/16 Density Closure and Iterative Minimum-Degree Peeling for Ordered 4-Partite Cores

Reduces `Erdos101.erdos_101.R4.H2.R3.H2` (sparsity of x-ordered, cross-ratio-`>1`, pairwise
two-coordinate-unique four-tuple systems `Q ⊆ W0 × W1 × W2 × W3` in `V ⊆ ℝ²`) by proving
unconditionally:

1. **All six pairwise part-product caps (`Q.card ≤ W_i.card * W_j.card`)**: by pairwise
   two-coordinate uniqueness of `Q`, each of the six coordinate projections `Q → W_i ×ˢ W_j`
   (`0 ≤ i < j ≤ 3`) is injective on `Q`.
2. **Sharp universal density closure (`16 * Q.card ≤ V.card ^ 2`)**: summing all six pairwise
   bounds together with `W0.card + W1.card + W2.card + W3.card ≤ V.card` and the variance identity
   `3 * (a0 + a1 + a2 + a3)^2 - 8 * ∑_{i < j} a_i a_j = ∑_{i < j} (a_i - a_j)^2 ≥ 0`
   unconditionally closes every density `1 / 16 < c` with `N = 1`.

This splits the remaining regime `0 < c ≤ 1 / 16` cleanly into:
- `H1`: Iterative 4-partite ordered-tuple minimum-degree peeling (`c ↦ c / 4`), extracting
  subsets `A_i ⊆ W_i` and `Q' ⊆ Q` with linear part sizes `(c / 4) * |V| ≤ |A_i|`, quadratic
  density `(c / 4) * |V|^2 ≤ |Q'|`, and linear minimum degree `(c / 4) * |V|` on every part;
- `H2`: Sparsity of strictly minimum-degree ordered 4-partite cross-ratio-`>1` four-point line
  cores for densities `0 < ρ ≤ 1 / 16`.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Iterative 4-partite ordered-tuple minimum-degree peeling: from pairwise disjoint subsets
`W0, W1, W2, W3 ⊆ V` and a two-coordinate-unique family `Q ⊆ W0 × W1 × W2 × W3` with
`c * |V|^2 ≤ |Q|` (`0 < c ≤ 1 / 16`), extract `A_i ⊆ W_i` and `Q' ⊆ Q` with
`(c / 4) * |V|^2 ≤ |Q'|`, `(c / 4) * |V| ≤ |A_i|`, and every vertex in `A_i` incident to at least
`(c / 4) * |V|` tuples of `Q'`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 / 16 →
    ∀ (V W0 W1 W2 W3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      W0 ⊆ V → W1 ⊆ V → W2 ⊆ V → W3 ⊆ V →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (∀ q ∈ Q, q.1 ∈ W0 ∧ q.2.1 ∈ W1 ∧ q.2.2.1 ∈ W2 ∧ q.2.2.2 ∈ W3) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
        q = r) →
      c * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ (A0 A1 A2 A3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        A0 ⊆ W0 ∧ A1 ⊆ W1 ∧ A2 ⊆ W2 ∧ A3 ⊆ W3 ∧ Q' ⊆ Q ∧
        (∀ q ∈ Q', q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3) ∧
        (c / 4) * (V.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (c / 4) * (V.card : ℝ) ≤ (A0.card : ℝ) ∧ (c / 4) * (V.card : ℝ) ≤ (A1.card : ℝ) ∧
        (c / 4) * (V.card : ℝ) ≤ (A2.card : ℝ) ∧ (c / 4) * (V.card : ℝ) ≤ (A3.card : ℝ) ∧
        (∀ p ∈ A0, (c / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.1 = p)).card : ℝ)) ∧
        (∀ p ∈ A1, (c / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ A2, (c / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ A3, (c / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.2 = p)).card : ℝ))

/-- Sparsity of strictly minimum-degree ordered 4-partite cross-ratio-`>1` four-point line cores
in `ℝ²` for densities `0 < ρ ≤ 1 / 16`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → ∃ N : ℕ,
    ∀ V A0 A1 A2 A3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      A0 ⊆ V → A1 ⊆ V → A2 ⊆ V → A3 ⊆ V →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      ρ * (V.card : ℝ) ≤ (A0.card : ℝ) → ρ * (V.card : ℝ) ≤ (A1.card : ℝ) →
      ρ * (V.card : ℝ) ≤ (A2.card : ℝ) → ρ * (V.card : ℝ) ≤ (A3.card : ℝ) →
      ∀ Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q', q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3 ∧
          q.1 0 < q.2.1 0 ∧ q.2.1 0 < q.2.2.1 0 ∧ q.2.2.1 0 < q.2.2.2 0 ∧
          1 < ((q.2.2.1 0 - q.1 0) * (q.2.2.2 0 - q.2.1 0)) /
            ((q.2.2.1 0 - q.2.1 0) * (q.2.2.2 0 - q.1 0)) ∧
          (∃ α : ℝ, 0 < α ∧ α < 1 ∧ q.2.1 = AffineMap.lineMap q.1 q.2.2.1 α) ∧
          (∃ β : ℝ, 0 < β ∧ β < 1 ∧ q.2.2.1 = AffineMap.lineMap q.2.1 q.2.2.2 β) ∧
          line[ℝ, q.1, q.2.2.2] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (∀ q ∈ Q', ∀ r ∈ Q',
          (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        (∀ p ∈ A0, ρ * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.1 = p)).card : ℝ)) →
        (∀ p ∈ A1, ρ * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.1 = p)).card : ℝ)) →
        (∀ p ∈ A2, ρ * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.1 = p)).card : ℝ)) →
        (∀ p ∈ A3, ρ * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.2 = p)).card : ℝ)) →
        (Q'.card : ℝ) < ρ * (V.card : ℝ) ^ 2

lemma card_le_mul_of_proj {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)} {X Y : Finset ℝ²}
    (proj : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ² × ℝ²)
    (hmem : ∀ q ∈ Q, (proj q).1 ∈ X ∧ (proj q).2 ∈ Y)
    (hinj : Set.InjOn proj (Q : Set (ℝ² × ℝ² × ℝ² × ℝ²))) :
    Q.card ≤ X.card * Y.card := by
  have hsub : Q.image proj ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr (hmem q hq)
  calc
    Q.card = (Q.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hsub
    _ = X.card * Y.card := Finset.card_product X Y

lemma card_tuples_sixteen_mul_le {V W0 W1 W2 W3 : Finset ℝ²}
    {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hW0 : W0 ⊆ V) (hW1 : W1 ⊆ V) (hW2 : W2 ⊆ V) (hW3 : W3 ⊆ V)
    (hd01 : Disjoint W0 W1) (hd02 : Disjoint W0 W2) (hd03 : Disjoint W0 W3)
    (hd12 : Disjoint W1 W2) (hd13 : Disjoint W1 W3) (hd23 : Disjoint W2 W3)
    (hQmem : ∀ q ∈ Q, q.1 ∈ W0 ∧ q.2.1 ∈ W1 ∧ q.2.2.1 ∈ W2 ∧ q.2.2.2 ∈ W3)
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r) :
    16 * Q.card ≤ V.card ^ 2 := by
  have h01 : Q.card ≤ W0.card * W1.card :=
    card_le_mul_of_proj (fun q => (q.1, q.2.1))
      (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.1⟩)
      (fun q hq r hr h => huniq q hq r hr (Or.inl (Prod.mk.inj h)))
  have h02 : Q.card ≤ W0.card * W2.card :=
    card_le_mul_of_proj (fun q => (q.1, q.2.2.1))
      (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.2.1⟩)
      (fun q hq r hr h => huniq q hq r hr (Or.inr (Or.inl (Prod.mk.inj h))))
  have h03 : Q.card ≤ W0.card * W3.card :=
    card_le_mul_of_proj (fun q => (q.1, q.2.2.2))
      (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.2.2⟩)
      (fun q hq r hr h => huniq q hq r hr (Or.inr (Or.inr (Or.inl (Prod.mk.inj h)))))
  have h12 : Q.card ≤ W1.card * W2.card :=
    card_le_mul_of_proj (fun q => (q.2.1, q.2.2.1))
      (fun q hq => ⟨(hQmem q hq).2.1, (hQmem q hq).2.2.1⟩)
      (fun q hq r hr h => huniq q hq r hr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj h))))))
  have h13 : Q.card ≤ W1.card * W3.card :=
    card_le_mul_of_proj (fun q => (q.2.1, q.2.2.2))
      (fun q hq => ⟨(hQmem q hq).2.1, (hQmem q hq).2.2.2⟩)
      (fun q hq r hr h => huniq q hq r hr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj h)))))))
  have h23 : Q.card ≤ W2.card * W3.card :=
    card_le_mul_of_proj (fun q => (q.2.2.1, q.2.2.2))
      (fun q hq => ⟨(hQmem q hq).2.2.1, (hQmem q hq).2.2.2⟩)
      (fun q hq r hr h => huniq q hq r hr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.mk.inj h)))))))
  have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hsum_le : W0.card + W1.card + W2.card + W3.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint h012,
      ← Finset.card_union_of_disjoint h0123]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3)
  zify at h01 h02 h03 h12 h13 h23 hsum_le ⊢
  nlinarith [sq_nonneg ((W0.card : ℤ) - (W1.card : ℤ)),
    sq_nonneg ((W0.card : ℤ) - (W2.card : ℤ)),
    sq_nonneg ((W0.card : ℤ) - (W3.card : ℤ)),
    sq_nonneg ((W1.card : ℤ) - (W2.card : ℤ)),
    sq_nonneg ((W1.card : ℤ) - (W3.card : ℤ)),
    sq_nonneg ((W2.card : ℤ) - (W3.card : ℤ))]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 / 16 < c
  · refine ⟨1, fun V W0 W1 W2 W3 hN _ hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 Q hQ huniq => ?_⟩
    have h16 := card_tuples_sixteen_mul_le hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23
      (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.1⟩) huniq
    have h16R : (16 : ℝ) * (Q.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16
    have hVpos : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hN
    have hV2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hle16 : c ≤ 1 / 16 := not_lt.mp hbig
    set ρ : ℝ := c / 4
    have hρpos : 0 < ρ := by positivity
    have hρle : ρ ≤ 1 / 16 := by dsimp only [ρ]; linarith
    obtain ⟨N2, hN2⟩ := h2 ρ hρpos hρle
    refine ⟨N2, fun V W0 W1 W2 W3 hN h5 hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 Q hQ huniq => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨A0, A1, A2, A3, Q', hA0, hA1, hA2, hA3, hQ'sub, hQ'mem, hQ'card,
        hA0c, hA1c, hA2c, hA3c, hdA0, hdA1, hdA2, hdA3⟩ :=
      h1 c hc hle16 V W0 W1 W2 W3 Q hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23
        (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.1⟩)
        huniq hge
    have hlt := hN2 V A0 A1 A2 A3 hN h5
      (hA0.trans hW0) (hA1.trans hW1) (hA2.trans hW2) (hA3.trans hW3)
      (Disjoint.mono hA0 hA1 hd01) (Disjoint.mono hA0 hA2 hd02) (Disjoint.mono hA0 hA3 hd03)
      (Disjoint.mono hA1 hA2 hd12) (Disjoint.mono hA1 hA3 hd13) (Disjoint.mono hA2 hA3 hd23)
      hA0c hA1c hA2c hA3c Q'
      (fun q hq => by
        obtain ⟨m0, m1, m2, m3⟩ := hQ'mem q hq
        obtain ⟨_, _, _, _, rest⟩ := hQ q (hQ'sub hq)
        exact ⟨m0, m1, m2, m3, rest⟩)
      (fun q hq r hr hu => huniq q (hQ'sub hq) r (hQ'sub hr) hu)
      hdA0 hdA1 hdA2 hdA3
    dsimp only [ρ] at hlt
    linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2
