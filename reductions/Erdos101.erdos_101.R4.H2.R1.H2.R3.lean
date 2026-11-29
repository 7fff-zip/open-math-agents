import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R4.H2.R1.H2.R3 of step Erdos101.erdos_101.R4.H2.R1.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/4 Density Closure and Iterative Minimum-Degree Peeling for Two-Focus Rainbow Quadruples

Reduces `Erdos101.erdos_101.R4.H2.R1.H2` (two-focus rainbow collinear quadruple sparsity with
linear-degree common `V2`-neighborhood `W2 ⊆ V2`) by proving unconditionally:

1. **All six pairwise part-product caps (`card_le_mul_of_proj`)** and **sharp universal `1 / 16`
   quadruple cap (`card_tuples_sixteen_mul_le`)**: by pairwise two-coordinate uniqueness of `Q`,
   `16 * Q.card ≤ V.card ^ 2`.
2. **Fiberwise degree-sum lower bound (`sum_deg_le_card`)**: because each `q ∈ Q` has a unique
   third coordinate `q.2.2.1`, the fibers `{q ∈ Q | q.2.2.1 = w}` for `w ∈ W2` are pairwise
   disjoint subsets of `Q`, giving `c ^ 2 * |V| ^ 2 ≤ |W2| * (c * |V|) ≤ |Q|`. Combined with
   `16 * |Q| ≤ |V| ^ 2`, this unconditionally closes every density `1 / 4 < c` with `N = 1`.

For `0 < c ≤ 1 / 4`, this splits the remaining regime into:
- `H1`: iterative 4-partite ordered-tuple minimum-degree peeling (`c ^ 2 ↦ c ^ 2 / 4`),
  extracting `Ai ⊆ Vi` and `Q' ⊆ Q` with `(c ^ 2 / 4) * |V| ^ 2 ≤ |Q'|`,
  `(c ^ 2 / 4) * |V| ≤ |Ai|`, and minimum degree `(c ^ 2 / 4) * |V|` on every part;
- `H2`: sparsity of strictly minimum-degree 4-partite collinear quadruple cores `(A0, A1, A2, A3; Q')`
  for densities `0 < c ≤ 1 / 4`.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Iterative 4-partite ordered-tuple minimum-degree peeling (`ρ ↦ ρ / 4` for `0 < ρ ≤ 1 / 16`). -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 16 →
    ∀ (V V0 V1 V2 V3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
        q = r) →
      ρ * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ (A0 A1 A2 A3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        A0 ⊆ V0 ∧ A1 ⊆ V1 ∧ A2 ⊆ V2 ∧ A3 ⊆ V3 ∧ Q' ⊆ Q ∧
        (∀ q ∈ Q', q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3) ∧
        (ρ / 4) * (V.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (ρ / 4) * (V.card : ℝ) ≤ (A0.card : ℝ) ∧ (ρ / 4) * (V.card : ℝ) ≤ (A1.card : ℝ) ∧
        (ρ / 4) * (V.card : ℝ) ≤ (A2.card : ℝ) ∧ (ρ / 4) * (V.card : ℝ) ≤ (A3.card : ℝ) ∧
        (∀ p ∈ A0, (ρ / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.1 = p)).card : ℝ)) ∧
        (∀ p ∈ A1, (ρ / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ A2, (ρ / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ A3, (ρ / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.2 = p)).card : ℝ))

/-- Sparsity of strictly minimum-degree 4-partite collinear quadruple cores `(A0, A1, A2, A3; Q')`
for densities `0 < c ≤ 1 / 4`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 / 4 → ∃ N : ℕ,
    ∀ (V A0 A1 A2 A3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      A0 ⊆ V → A1 ⊆ V → A2 ⊆ V → A3 ⊆ V →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      (c ^ 2 / 4) * (V.card : ℝ) ≤ (A0.card : ℝ) → (c ^ 2 / 4) * (V.card : ℝ) ≤ (A1.card : ℝ) →
      (c ^ 2 / 4) * (V.card : ℝ) ≤ (A2.card : ℝ) → (c ^ 2 / 4) * (V.card : ℝ) ≤ (A3.card : ℝ) →
      (∀ q ∈ Q', q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3 ∧
        line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
      (∀ q ∈ Q', ∀ r ∈ Q',
        (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
        q = r) →
      (∀ p ∈ A0, (c ^ 2 / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.1 = p)).card : ℝ)) →
      (∀ p ∈ A1, (c ^ 2 / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.1 = p)).card : ℝ)) →
      (∀ p ∈ A2, (c ^ 2 / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.1 = p)).card : ℝ)) →
      (∀ p ∈ A3, (c ^ 2 / 4) * (V.card : ℝ) ≤ ((Q'.filter (fun q => q.2.2.2 = p)).card : ℝ)) →
      (Q'.card : ℝ) < (c ^ 2 / 4) * (V.card : ℝ) ^ 2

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

theorem card_tuples_sixteen_mul_le {V V0 V1 V2 V3 : Finset ℝ²}
    {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hV0 : V0 ⊆ V) (hV1 : V1 ⊆ V) (hV2 : V2 ⊆ V) (hV3 : V3 ⊆ V)
    (hd01 : Disjoint V0 V1) (hd02 : Disjoint V0 V2) (hd03 : Disjoint V0 V3)
    (hd12 : Disjoint V1 V2) (hd13 : Disjoint V1 V3) (hd23 : Disjoint V2 V3)
    (hQmem : ∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3)
    (huniq : ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r) :
    16 * Q.card ≤ V.card ^ 2 := by
  have h01 := card_le_mul_of_proj (fun q => (q.1, q.2.1))
    (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.1⟩)
    (fun q hq r hr h => huniq q hq r hr (Or.inl (Prod.mk.inj h)))
  have h02 := card_le_mul_of_proj (fun q => (q.1, q.2.2.1))
    (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.2.1⟩)
    (fun q hq r hr h => huniq q hq r hr (Or.inr (Or.inl (Prod.mk.inj h))))
  have h03 := card_le_mul_of_proj (fun q => (q.1, q.2.2.2))
    (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.2.2⟩)
    (fun q hq r hr h => huniq q hq r hr (Or.inr (Or.inr (Or.inl (Prod.mk.inj h)))))
  have h12 := card_le_mul_of_proj (fun q => (q.2.1, q.2.2.1))
    (fun q hq => ⟨(hQmem q hq).2.1, (hQmem q hq).2.2.1⟩)
    (fun q hq r hr h => huniq q hq r hr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj h))))))
  have h13 := card_le_mul_of_proj (fun q => (q.2.1, q.2.2.2))
    (fun q hq => ⟨(hQmem q hq).2.1, (hQmem q hq).2.2.2⟩)
    (fun q hq r hr h => huniq q hq r hr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj h)))))))
  have h23 := card_le_mul_of_proj (fun q => (q.2.2.1, q.2.2.2))
    (fun q hq => ⟨(hQmem q hq).2.2.1, (hQmem q hq).2.2.2⟩)
    (fun q hq r hr h => huniq q hq r hr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.mk.inj h)))))))
  have h012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (V0 ∪ V1 ∪ V2) V3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hsum_le : V0.card + V1.card + V2.card + V3.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint h012,
      ← Finset.card_union_of_disjoint h0123]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hV0 hV1) hV2) hV3)
  zify at h01 h02 h03 h12 h13 h23 hsum_le ⊢
  nlinarith [sq_nonneg ((V0.card : ℤ) - (V1.card : ℤ)),
    sq_nonneg ((V0.card : ℤ) - (V2.card : ℤ)),
    sq_nonneg ((V0.card : ℤ) - (V3.card : ℤ)),
    sq_nonneg ((V1.card : ℤ) - (V2.card : ℤ)),
    sq_nonneg ((V1.card : ℤ) - (V3.card : ℤ)),
    sq_nonneg ((V2.card : ℤ) - (V3.card : ℤ))]

theorem sum_deg_le_card (W2 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) :
    ∑ w ∈ W2, (Q.filter (fun q => q.2.2.1 = w)).card ≤ Q.card := by
  have hdisj : (W2 : Set ℝ²).PairwiseDisjoint (fun w => Q.filter (fun q => q.2.2.1 = w)) := by
    intro w1 _ w2 _ hne
    refine Finset.disjoint_left.mpr fun q h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub : W2.biUnion (fun w => Q.filter (fun q => q.2.2.1 = w)) ⊆ Q := by
    intro q hq
    obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqf).1
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R1.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 / 4 < c
  · refine ⟨1, fun V V0 V1 V2 V3 hN _ hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
        Q hQ huniq _ _ _ _ _ W2 _ hW2 => ?_⟩
    by_contra hge
    push Not at hge
    have hsum_ge : (W2.card : ℝ) * (c * (V.card : ℝ)) ≤ (Q.card : ℝ) := by
      have h1' : (W2.card : ℝ) * (c * (V.card : ℝ)) ≤
          ∑ w ∈ W2, ((Q.filter (fun q => q.2.2.1 = w)).card : ℝ) := by
        calc
          (W2.card : ℝ) * (c * (V.card : ℝ)) = ∑ _w ∈ W2, (c * (V.card : ℝ)) := by simp
          _ ≤ ∑ w ∈ W2, ((Q.filter (fun q => q.2.2.1 = w)).card : ℝ) :=
            Finset.sum_le_sum fun w hw => (hW2 w hw).2.2
      have h2' : ∑ w ∈ W2, ((Q.filter (fun q => q.2.2.1 = w)).card : ℝ) ≤ (Q.card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast sum_deg_le_card W2 Q
      exact h1'.trans h2'
    have hQge : c ^ 2 * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      have hcv_nn : (0 : ℝ) ≤ c * (V.card : ℝ) := by positivity
      nlinarith
    have h16 := card_tuples_sixteen_mul_le hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
      (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.1⟩) huniq
    have h16R : (16 : ℝ) * (Q.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16
    have hVpos : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hN
    have hV2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by nlinarith
    have hc2 : (1 : ℝ) / 16 < c ^ 2 := by nlinarith
    nlinarith
  · have hle4 : c ≤ 1 / 4 := not_lt.mp hbig
    obtain ⟨N2, hN2⟩ := h2 c hc hle4
    refine ⟨N2, fun V V0 V1 V2 V3 hN h5 hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
        Q hQ huniq _ _ _ _ _ W2 _ hW2 => ?_⟩
    by_contra hge
    push Not at hge
    have hsum_ge : (W2.card : ℝ) * (c * (V.card : ℝ)) ≤ (Q.card : ℝ) := by
      have h1' : (W2.card : ℝ) * (c * (V.card : ℝ)) ≤
          ∑ w ∈ W2, ((Q.filter (fun q => q.2.2.1 = w)).card : ℝ) := by
        calc
          (W2.card : ℝ) * (c * (V.card : ℝ)) = ∑ _w ∈ W2, (c * (V.card : ℝ)) := by simp
          _ ≤ ∑ w ∈ W2, ((Q.filter (fun q => q.2.2.1 = w)).card : ℝ) :=
            Finset.sum_le_sum fun w hw => (hW2 w hw).2.2
      have h2' : ∑ w ∈ W2, ((Q.filter (fun q => q.2.2.1 = w)).card : ℝ) ≤ (Q.card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast sum_deg_le_card W2 Q
      exact h1'.trans h2'
    have hQge : c ^ 2 * (V.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      have hcv_nn : (0 : ℝ) ≤ c * (V.card : ℝ) := by positivity
      nlinarith
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
    have hc2_le : c ^ 2 ≤ 1 / 16 := by nlinarith
    obtain ⟨A0, A1, A2, A3, Q', hA0, hA1, hA2, hA3, hQ'sub, hQ'mem, hQ'card,
        hA0c, hA1c, hA2c, hA3c, hdA0, hdA1, hdA2, hdA3⟩ :=
      h1 (c ^ 2) hc2_pos hc2_le V V0 V1 V2 V3 Q hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
        (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.1⟩)
        huniq hQge
    have hlt := hN2 V A0 A1 A2 A3 Q' hN h5
      (hA0.trans hV0) (hA1.trans hV1) (hA2.trans hV2) (hA3.trans hV3)
      (Disjoint.mono hA0 hA1 hd01) (Disjoint.mono hA0 hA2 hd02) (Disjoint.mono hA0 hA3 hd03)
      (Disjoint.mono hA1 hA2 hd12) (Disjoint.mono hA1 hA3 hd13) (Disjoint.mono hA2 hA3 hd23)
      hA0c hA1c hA2c hA3c
      (fun q hq => by
        obtain ⟨m0, m1, m2, m3⟩ := hQ'mem q hq
        obtain ⟨_, _, _, _, rest⟩ := hQ q (hQ'sub hq)
        exact ⟨m0, m1, m2, m3, rest⟩)
      (fun q hq r hr hu => huniq q (hQ'sub hq) r (hQ'sub hr) hu)
      hdA0 hdA1 hdA2 hdA3
    linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R3
