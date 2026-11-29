import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R4.H2.R3.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative 4-Partite Ordered-Tuple Minimum-Degree Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2.H1`:

1. **Invariant-preserving iterative peeling**: Let `M = |V|` and `τ = (c / 4) * M`. By strong
   induction on `|A0| + |A1| + |A2| + |A3|`, whenever any vertex `p` in `A0, A1, A2`, or `A3`
   appears in strictly fewer than `τ` tuples of `Q'`, deleting `p` from its part and deleting all
   tuples incident to `p` from `Q'` maintains tuple membership `Q' ⊆ A0 × A1 × A2 × A3` and
   preserves the loss invariant `|Q| - |Q'| ≤ τ * (M - (|A0| + |A1| + |A2| + |A3|))`.
2. **Surviving density lower bound**: Upon termination, `|Q'| ≥ (3 * c / 4) * M ^ 2 ≥ (c / 4) * M ^ 2`
   and every surviving vertex in each part has degree `≥ τ`.
3. **Linear part-size lower bounds**: Two-coordinate uniqueness makes the coordinate projections
   `Q' → A0 ×ˢ A1`, `Q' → A2 ×ˢ A0`, and `Q' → A3 ×ˢ A0` injective, yielding `|Q'| ≤ |A_i| * M`
   and hence `(c / 4) * M ≤ |A_i|` for every part.
-/

namespace OMA.Proof_Erdos101_R4_H2_R3_H2_R2_H1

open EuclideanGeometry Finset
open scoped Classical

lemma peel_tuples_ind (W0 W1 W2 W3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (M τ : ℝ) :
    ∀ m : ℕ, ∀ (A0 A1 A2 A3 : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A0.card + A1.card + A2.card + A3.card = m →
      A0 ⊆ W0 → A1 ⊆ W1 → A2 ⊆ W2 → A3 ⊆ W3 → Q' ⊆ Q →
      (∀ q ∈ Q', q.1 ∈ A0 ∧ q.2.1 ∈ A1 ∧ q.2.2.1 ∈ A2 ∧ q.2.2.2 ∈ A3) →
      (Q.card : ℝ) - (Q'.card : ℝ) ≤
        τ * (M - ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ)) →
      ∃ (B0 B1 B2 B3 : Finset ℝ²) (R' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        B0 ⊆ A0 ∧ B1 ⊆ A1 ∧ B2 ⊆ A2 ∧ B3 ⊆ A3 ∧ R' ⊆ Q' ∧
        (∀ q ∈ R', q.1 ∈ B0 ∧ q.2.1 ∈ B1 ∧ q.2.2.1 ∈ B2 ∧ q.2.2.2 ∈ B3) ∧
        (Q.card : ℝ) - (R'.card : ℝ) ≤
          τ * (M - ((B0.card + B1.card + B2.card + B3.card : ℕ) : ℝ)) ∧
        (∀ p ∈ B0, τ ≤ ((R'.filter (fun q => q.1 = p)).card : ℝ)) ∧
        (∀ p ∈ B1, τ ≤ ((R'.filter (fun q => q.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ B2, τ ≤ ((R'.filter (fun q => q.2.2.1 = p)).card : ℝ)) ∧
        (∀ p ∈ B3, τ ≤ ((R'.filter (fun q => q.2.2.2 = p)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A0 A1 A2 A3 Q' hm hA0 hA1 hA2 hA3 hQ' hmem hinv
    by_cases h0 : ∃ p ∈ A0, ((Q'.filter (fun q => q.1 = p)).card : ℝ) < τ
    · obtain ⟨p₀, hp₀, hlt⟩ := h0
      set A0' := A0.erase p₀
      set Q'' := Q'.filter (fun q => q.1 ≠ p₀)
      have hcard_drop : A0'.card + 1 = A0.card := Finset.card_erase_add_one hp₀
      have hm' : A0'.card + A1.card + A2.card + A3.card < m := by omega
      have hQ_split : (Q'.filter (fun q => q.1 = p₀)).card + Q''.card = Q'.card :=
        Finset.card_filter_add_card_filter_not (s := Q') (p := fun q => q.1 = p₀)
      have hQ_splitR : ((Q'.filter (fun q => q.1 = p₀)).card : ℝ) + (Q''.card : ℝ) = (Q'.card : ℝ) := by
        exact_mod_cast hQ_split
      have hsumR : ((A0'.card + A1.card + A2.card + A3.card : ℕ) : ℝ) + 1 =
          ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
        exact_mod_cast (show A0'.card + A1.card + A2.card + A3.card + 1 =
          A0.card + A1.card + A2.card + A3.card by omega)
      have hinv' : (Q.card : ℝ) - (Q''.card : ℝ) ≤
          τ * (M - ((A0'.card + A1.card + A2.card + A3.card : ℕ) : ℝ)) := by
        rw [← hsumR] at hinv
        linarith
      obtain ⟨B0, B1, B2, B3, R', hB0, hB1, hB2, hB3, hR', hRmem, hRinv, d0, d1, d2, d3⟩ :=
        ih _ hm' A0' A1 A2 A3 Q'' rfl ((Finset.erase_subset p₀ A0).trans hA0) hA1 hA2 hA3
          ((Finset.filter_subset _ Q').trans hQ')
          (fun q hq => by
            obtain ⟨hqQ', hne⟩ := Finset.mem_filter.mp hq
            obtain ⟨m0, m1, m2, m3⟩ := hmem q hqQ'
            exact ⟨Finset.mem_erase.mpr ⟨hne, m0⟩, m1, m2, m3⟩)
          hinv'
      exact ⟨B0, B1, B2, B3, R', hB0.trans (Finset.erase_subset p₀ A0), hB1, hB2, hB3,
        hR'.trans (Finset.filter_subset _ Q'), hRmem, hRinv, d0, d1, d2, d3⟩
    · by_cases h1 : ∃ p ∈ A1, ((Q'.filter (fun q => q.2.1 = p)).card : ℝ) < τ
      · obtain ⟨p₀, hp₀, hlt⟩ := h1
        set A1' := A1.erase p₀
        set Q'' := Q'.filter (fun q => q.2.1 ≠ p₀)
        have hcard_drop : A1'.card + 1 = A1.card := Finset.card_erase_add_one hp₀
        have hm' : A0.card + A1'.card + A2.card + A3.card < m := by omega
        have hQ_split : (Q'.filter (fun q => q.2.1 = p₀)).card + Q''.card = Q'.card :=
          Finset.card_filter_add_card_filter_not (s := Q') (p := fun q => q.2.1 = p₀)
        have hQ_splitR : ((Q'.filter (fun q => q.2.1 = p₀)).card : ℝ) + (Q''.card : ℝ) = (Q'.card : ℝ) := by
          exact_mod_cast hQ_split
        have hsumR : ((A0.card + A1'.card + A2.card + A3.card : ℕ) : ℝ) + 1 =
            ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
          exact_mod_cast (show A0.card + A1'.card + A2.card + A3.card + 1 =
            A0.card + A1.card + A2.card + A3.card by omega)
        have hinv' : (Q.card : ℝ) - (Q''.card : ℝ) ≤
            τ * (M - ((A0.card + A1'.card + A2.card + A3.card : ℕ) : ℝ)) := by
          rw [← hsumR] at hinv
          linarith
        obtain ⟨B0, B1, B2, B3, R', hB0, hB1, hB2, hB3, hR', hRmem, hRinv, d0, d1, d2, d3⟩ :=
          ih _ hm' A0 A1' A2 A3 Q'' rfl hA0 ((Finset.erase_subset p₀ A1).trans hA1) hA2 hA3
            ((Finset.filter_subset _ Q').trans hQ')
            (fun q hq => by
              obtain ⟨hqQ', hne⟩ := Finset.mem_filter.mp hq
              obtain ⟨m0, m1, m2, m3⟩ := hmem q hqQ'
              exact ⟨m0, Finset.mem_erase.mpr ⟨hne, m1⟩, m2, m3⟩)
            hinv'
        exact ⟨B0, B1, B2, B3, R', hB0, hB1.trans (Finset.erase_subset p₀ A1), hB2, hB3,
          hR'.trans (Finset.filter_subset _ Q'), hRmem, hRinv, d0, d1, d2, d3⟩
      · by_cases h2 : ∃ p ∈ A2, ((Q'.filter (fun q => q.2.2.1 = p)).card : ℝ) < τ
        · obtain ⟨p₀, hp₀, hlt⟩ := h2
          set A2' := A2.erase p₀
          set Q'' := Q'.filter (fun q => q.2.2.1 ≠ p₀)
          have hcard_drop : A2'.card + 1 = A2.card := Finset.card_erase_add_one hp₀
          have hm' : A0.card + A1.card + A2'.card + A3.card < m := by omega
          have hQ_split : (Q'.filter (fun q => q.2.2.1 = p₀)).card + Q''.card = Q'.card :=
            Finset.card_filter_add_card_filter_not (s := Q') (p := fun q => q.2.2.1 = p₀)
          have hQ_splitR : ((Q'.filter (fun q => q.2.2.1 = p₀)).card : ℝ) + (Q''.card : ℝ) = (Q'.card : ℝ) := by
            exact_mod_cast hQ_split
          have hsumR : ((A0.card + A1.card + A2'.card + A3.card : ℕ) : ℝ) + 1 =
              ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
            exact_mod_cast (show A0.card + A1.card + A2'.card + A3.card + 1 =
              A0.card + A1.card + A2.card + A3.card by omega)
          have hinv' : (Q.card : ℝ) - (Q''.card : ℝ) ≤
              τ * (M - ((A0.card + A1.card + A2'.card + A3.card : ℕ) : ℝ)) := by
            rw [← hsumR] at hinv
            linarith
          obtain ⟨B0, B1, B2, B3, R', hB0, hB1, hB2, hB3, hR', hRmem, hRinv, d0, d1, d2, d3⟩ :=
            ih _ hm' A0 A1 A2' A3 Q'' rfl hA0 hA1 ((Finset.erase_subset p₀ A2).trans hA2) hA3
              ((Finset.filter_subset _ Q').trans hQ')
              (fun q hq => by
                obtain ⟨hqQ', hne⟩ := Finset.mem_filter.mp hq
                obtain ⟨m0, m1, m2, m3⟩ := hmem q hqQ'
                exact ⟨m0, m1, Finset.mem_erase.mpr ⟨hne, m2⟩, m3⟩)
              hinv'
          exact ⟨B0, B1, B2, B3, R', hB0, hB1, hB2.trans (Finset.erase_subset p₀ A2), hB3,
            hR'.trans (Finset.filter_subset _ Q'), hRmem, hRinv, d0, d1, d2, d3⟩
        · by_cases h3 : ∃ p ∈ A3, ((Q'.filter (fun q => q.2.2.2 = p)).card : ℝ) < τ
          · obtain ⟨p₀, hp₀, hlt⟩ := h3
            set A3' := A3.erase p₀
            set Q'' := Q'.filter (fun q => q.2.2.2 ≠ p₀)
            have hcard_drop : A3'.card + 1 = A3.card := Finset.card_erase_add_one hp₀
            have hm' : A0.card + A1.card + A2.card + A3'.card < m := by omega
            have hQ_split : (Q'.filter (fun q => q.2.2.2 = p₀)).card + Q''.card = Q'.card :=
              Finset.card_filter_add_card_filter_not (s := Q') (p := fun q => q.2.2.2 = p₀)
            have hQ_splitR : ((Q'.filter (fun q => q.2.2.2 = p₀)).card : ℝ) + (Q''.card : ℝ) = (Q'.card : ℝ) := by
              exact_mod_cast hQ_split
            have hsumR : ((A0.card + A1.card + A2.card + A3'.card : ℕ) : ℝ) + 1 =
                ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
              exact_mod_cast (show A0.card + A1.card + A2.card + A3'.card + 1 =
                A0.card + A1.card + A2.card + A3.card by omega)
            have hinv' : (Q.card : ℝ) - (Q''.card : ℝ) ≤
                τ * (M - ((A0.card + A1.card + A2.card + A3'.card : ℕ) : ℝ)) := by
              rw [← hsumR] at hinv
              linarith
            obtain ⟨B0, B1, B2, B3, R', hB0, hB1, hB2, hB3, hR', hRmem, hRinv, d0, d1, d2, d3⟩ :=
              ih _ hm' A0 A1 A2 A3' Q'' rfl hA0 hA1 hA2 ((Finset.erase_subset p₀ A3).trans hA3)
                ((Finset.filter_subset _ Q').trans hQ')
                (fun q hq => by
                  obtain ⟨hqQ', hne⟩ := Finset.mem_filter.mp hq
                  obtain ⟨m0, m1, m2, m3⟩ := hmem q hqQ'
                  exact ⟨m0, m1, m2, Finset.mem_erase.mpr ⟨hne, m3⟩⟩)
                hinv'
            exact ⟨B0, B1, B2, B3, R', hB0, hB1, hB2, hB3.trans (Finset.erase_subset p₀ A3),
              hR'.trans (Finset.filter_subset _ Q'), hRmem, hRinv, d0, d1, d2, d3⟩
          · push Not at h0 h1 h2 h3
            exact ⟨A0, A1, A2, A3, Q', Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
              hmem, hinv, h0, h1, h2, h3⟩

end OMA.Proof_Erdos101_R4_H2_R3_H2_R2_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2.H1 := by
  intro c hc _ V W0 W1 W2 W3 Q hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hQmem huniq hQcard
  have hsum_le : W0.card + W1.card + W2.card + W3.card ≤ V.card := by
    have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint h012,
      ← Finset.card_union_of_disjoint h0123]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3)
  have hsum_leR : ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast hsum_le
  have hτnn : (0 : ℝ) ≤ (c / 4) * (V.card : ℝ) := by positivity
  have hinv0 : (Q.card : ℝ) - (Q.card : ℝ) ≤
      (c / 4) * (V.card : ℝ) *
        ((V.card : ℝ) - ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ)) := by
    nlinarith
  obtain ⟨A0, A1, A2, A3, Q', hA0, hA1, hA2, hA3, hQ'sub, hQ'mem, hQ'inv, d0, d1, d2, d3⟩ :=
    OMA.Proof_Erdos101_R4_H2_R3_H2_R2_H1.peel_tuples_ind W0 W1 W2 W3 Q (V.card : ℝ)
      ((c / 4) * (V.card : ℝ)) (W0.card + W1.card + W2.card + W3.card)
      W0 W1 W2 W3 Q rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl hQmem hinv0
  have hQ'card : (c / 4) * (V.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hprod_nn : (0 : ℝ) ≤ (c / 4) * (V.card : ℝ) *
        ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    have hV2 : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hpart_of_le : ∀ (X : Finset ℝ²), Q'.card ≤ X.card * V.card →
      (c / 4) * (V.card : ℝ) ≤ (X.card : ℝ) := by
    intro X hle
    by_cases hV0 : V.card = 0
    · rw [hV0]; simp
    · have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
      have hleR : (Q'.card : ℝ) ≤ (X.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hle
      nlinarith
  have h01 : Q'.card ≤ A0.card * A1.card :=
    OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2.card_le_mul_of_proj (fun q => (q.1, q.2.1))
      (fun q hq => ⟨(hQ'mem q hq).1, (hQ'mem q hq).2.1⟩)
      (fun q hq r hr h => huniq q (hQ'sub hq) r (hQ'sub hr) (Or.inl (Prod.mk.inj h)))
  have h20 : Q'.card ≤ A2.card * A0.card :=
    OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2.card_le_mul_of_proj (fun q => (q.2.2.1, q.1))
      (fun q hq => ⟨(hQ'mem q hq).2.2.1, (hQ'mem q hq).1⟩)
      (fun q hq r hr h => huniq q (hQ'sub hq) r (hQ'sub hr)
        (Or.inr (Or.inl ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)))
  have h30 : Q'.card ≤ A3.card * A0.card :=
    OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2.card_le_mul_of_proj (fun q => (q.2.2.2, q.1))
      (fun q hq => ⟨(hQ'mem q hq).2.2.2, (hQ'mem q hq).1⟩)
      (fun q hq r hr h => huniq q (hQ'sub hq) r (hQ'sub hr)
        (Or.inr (Or.inr (Or.inl ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩))))
  have hA0c : (c / 4) * (V.card : ℝ) ≤ (A0.card : ℝ) :=
    hpart_of_le A0 (h01.trans (Nat.mul_le_mul_left A0.card (Finset.card_le_card (hA1.trans hW1))))
  have hA1c : (c / 4) * (V.card : ℝ) ≤ (A1.card : ℝ) :=
    hpart_of_le A1 ((show Q'.card ≤ A1.card * A0.card by rw [mul_comm]; exact h01).trans
      (Nat.mul_le_mul_left A1.card (Finset.card_le_card (hA0.trans hW0))))
  have hA2c : (c / 4) * (V.card : ℝ) ≤ (A2.card : ℝ) :=
    hpart_of_le A2 (h20.trans (Nat.mul_le_mul_left A2.card (Finset.card_le_card (hA0.trans hW0))))
  have hA3c : (c / 4) * (V.card : ℝ) ≤ (A3.card : ℝ) :=
    hpart_of_le A3 (h30.trans (Nat.mul_le_mul_left A3.card (Finset.card_le_card (hA0.trans hW0))))
  exact ⟨A0, A1, A2, A3, Q', hA0, hA1, hA2, hA3, hQ'sub, hQ'mem, hQ'card,
    hA0c, hA1c, hA2c, hA3c, d0, d1, d2, d3⟩
