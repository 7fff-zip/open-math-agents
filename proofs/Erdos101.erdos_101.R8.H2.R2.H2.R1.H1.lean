import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2_H2_R1
import Mathlib

-- Proof of Erdos101.erdos_101.R8.H2.R2.H2.R1.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative 4-Partite Minimum-Degree Origin-Circle Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1.H1`:

1. **Invariant-preserving iterative vertex peeling**: Let `M = |S0 ∪ S1 ∪ S2 ∪ S3|` and
   `τ = (δ / 4) * M`. By strong induction on `|A0| + |A1| + |A2| + |A3|`, whenever any vertex `q`
   in `A0, A1, A2`, or `A3` lies on strictly fewer than `τ` circles of `U'`, deleting `q` from its
   part and deleting all circles incident to `q` from `U'` preserves exact 4-partite 1-point
   intersection on every surviving circle and maintains the exact loss invariant
   `|U0| - |U'| ≤ τ * (M - (|A0| + |A1| + |A2| + |A3|))`.
2. **Surviving circle-density lower bound**: Upon termination, total circles lost is at most
   `τ * M = (δ / 4) * M ^ 2`, leaving `|U'| ≥ (3 * δ / 4) * M ^ 2 ≥ (δ / 4) * M ^ 2` with
   minimum degree `≥ τ` on every part.
3. **Linear part-size lower bounds**: Using `origin_circle_unique_of_pair`, for any two disjoint
   parts `X, Y ⊆ S` (`0 ∉ S`), the map sending `u ∈ U'` to its unique incident pair `(q_X, q_Y) ∈ X ×ˢ Y`
   is injective, giving `|U'| ≤ |X| * |Y| ≤ |X| * M`, hence `(δ / 4) * M ≤ |A_i|` for every `i`.
-/

namespace OMA.Proof_Erdos101_R8_H2_R2_H2_R1_H1

open EuclideanGeometry Finset
open scoped Classical

def inc (q u : ℝ²) : Prop := q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1

lemma filter_erase_eq_of_not_inc {A : Finset ℝ²} {q₀ u : ℝ²} (hnot : ¬ inc q₀ u) :
    (A.erase q₀).filter (fun q => inc q u) = A.filter (fun q => inc q u) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hq⟩, hi⟩; exact ⟨hq, hi⟩
  · rintro ⟨hq, hi⟩
    refine ⟨⟨?_, hq⟩, hi⟩
    rintro rfl
    exact hnot hi

lemma peel_step_ind (S0 S1 S2 S3 U0 : Finset ℝ²) (M τ : ℝ) :
    ∀ m : ℕ, ∀ (A0 A1 A2 A3 U' : Finset ℝ²),
      A0.card + A1.card + A2.card + A3.card = m →
      A0 ⊆ S0 → A1 ⊆ S1 → A2 ⊆ S2 → A3 ⊆ S3 → U' ⊆ U0 →
      (∀ u ∈ U',
        (A0.filter (fun q => inc q u)).card = 1 ∧
        (A1.filter (fun q => inc q u)).card = 1 ∧
        (A2.filter (fun q => inc q u)).card = 1 ∧
        (A3.filter (fun q => inc q u)).card = 1) →
      (U0.card : ℝ) - (U'.card : ℝ) ≤
        τ * (M - ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ)) →
      ∃ (B0 B1 B2 B3 V' : Finset ℝ²),
        B0 ⊆ A0 ∧ B1 ⊆ A1 ∧ B2 ⊆ A2 ∧ B3 ⊆ A3 ∧ V' ⊆ U' ∧
        (∀ u ∈ V',
          (B0.filter (fun q => inc q u)).card = 1 ∧
          (B1.filter (fun q => inc q u)).card = 1 ∧
          (B2.filter (fun q => inc q u)).card = 1 ∧
          (B3.filter (fun q => inc q u)).card = 1) ∧
        (U0.card : ℝ) - (V'.card : ℝ) ≤
          τ * (M - ((B0.card + B1.card + B2.card + B3.card : ℕ) : ℝ)) ∧
        (∀ q ∈ B0, τ ≤ ((V'.filter (fun u => inc q u)).card : ℝ)) ∧
        (∀ q ∈ B1, τ ≤ ((V'.filter (fun u => inc q u)).card : ℝ)) ∧
        (∀ q ∈ B2, τ ≤ ((V'.filter (fun u => inc q u)).card : ℝ)) ∧
        (∀ q ∈ B3, τ ≤ ((V'.filter (fun u => inc q u)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A0 A1 A2 A3 U' hm hA0 hA1 hA2 hA3 hU' hfib hinv
    by_cases h0 : ∃ q ∈ A0, ((U'.filter (fun u => inc q u)).card : ℝ) < τ
    · obtain ⟨q₀, hq₀, hlt⟩ := h0
      set A0' := A0.erase q₀
      set U'' := U'.filter (fun u => ¬ inc q₀ u)
      have hcard_drop : A0'.card + 1 = A0.card := Finset.card_erase_add_one hq₀
      have hm' : A0'.card + A1.card + A2.card + A3.card < m := by omega
      have hU_split : (U'.filter (fun u => inc q₀ u)).card + U''.card = U'.card :=
        Finset.card_filter_add_card_filter_not (s := U') (p := fun u => inc q₀ u)
      have hU_splitR : ((U'.filter (fun u => inc q₀ u)).card : ℝ) + (U''.card : ℝ) = (U'.card : ℝ) := by
        exact_mod_cast hU_split
      have hsumR : ((A0'.card + A1.card + A2.card + A3.card : ℕ) : ℝ) + 1 =
          ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
        exact_mod_cast (show A0'.card + A1.card + A2.card + A3.card + 1 =
          A0.card + A1.card + A2.card + A3.card by omega)
      have hinv' : (U0.card : ℝ) - (U''.card : ℝ) ≤
          τ * (M - ((A0'.card + A1.card + A2.card + A3.card : ℕ) : ℝ)) := by
        rw [← hsumR] at hinv
        linarith
      obtain ⟨B0, B1, B2, B3, V', hB0, hB1, hB2, hB3, hV', hVfib, hVinv, d0, d1, d2, d3⟩ :=
        ih _ hm' A0' A1 A2 A3 U'' rfl ((Finset.erase_subset q₀ A0).trans hA0) hA1 hA2 hA3
          ((Finset.filter_subset _ U').trans hU')
          (fun u hu => by
            obtain ⟨huU', hnot⟩ := Finset.mem_filter.mp hu
            obtain ⟨c0, c1, c2, c3⟩ := hfib u huU'
            rw [filter_erase_eq_of_not_inc hnot]
            exact ⟨c0, c1, c2, c3⟩)
          hinv'
      exact ⟨B0, B1, B2, B3, V', hB0.trans (Finset.erase_subset q₀ A0), hB1, hB2, hB3,
        hV'.trans (Finset.filter_subset _ U'), hVfib, hVinv, d0, d1, d2, d3⟩
    · by_cases h1 : ∃ q ∈ A1, ((U'.filter (fun u => inc q u)).card : ℝ) < τ
      · obtain ⟨q₀, hq₀, hlt⟩ := h1
        set A1' := A1.erase q₀
        set U'' := U'.filter (fun u => ¬ inc q₀ u)
        have hcard_drop : A1'.card + 1 = A1.card := Finset.card_erase_add_one hq₀
        have hm' : A0.card + A1'.card + A2.card + A3.card < m := by omega
        have hU_split : (U'.filter (fun u => inc q₀ u)).card + U''.card = U'.card :=
          Finset.card_filter_add_card_filter_not (s := U') (p := fun u => inc q₀ u)
        have hU_splitR : ((U'.filter (fun u => inc q₀ u)).card : ℝ) + (U''.card : ℝ) = (U'.card : ℝ) := by
          exact_mod_cast hU_split
        have hsumR : ((A0.card + A1'.card + A2.card + A3.card : ℕ) : ℝ) + 1 =
            ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
          exact_mod_cast (show A0.card + A1'.card + A2.card + A3.card + 1 =
            A0.card + A1.card + A2.card + A3.card by omega)
        have hinv' : (U0.card : ℝ) - (U''.card : ℝ) ≤
            τ * (M - ((A0.card + A1'.card + A2.card + A3.card : ℕ) : ℝ)) := by
          rw [← hsumR] at hinv
          linarith
        obtain ⟨B0, B1, B2, B3, V', hB0, hB1, hB2, hB3, hV', hVfib, hVinv, d0, d1, d2, d3⟩ :=
          ih _ hm' A0 A1' A2 A3 U'' rfl hA0 ((Finset.erase_subset q₀ A1).trans hA1) hA2 hA3
            ((Finset.filter_subset _ U').trans hU')
            (fun u hu => by
              obtain ⟨huU', hnot⟩ := Finset.mem_filter.mp hu
              obtain ⟨c0, c1, c2, c3⟩ := hfib u huU'
              rw [filter_erase_eq_of_not_inc hnot]
              exact ⟨c0, c1, c2, c3⟩)
            hinv'
        exact ⟨B0, B1, B2, B3, V', hB0, hB1.trans (Finset.erase_subset q₀ A1), hB2, hB3,
          hV'.trans (Finset.filter_subset _ U'), hVfib, hVinv, d0, d1, d2, d3⟩
      · by_cases h2 : ∃ q ∈ A2, ((U'.filter (fun u => inc q u)).card : ℝ) < τ
        · obtain ⟨q₀, hq₀, hlt⟩ := h2
          set A2' := A2.erase q₀
          set U'' := U'.filter (fun u => ¬ inc q₀ u)
          have hcard_drop : A2'.card + 1 = A2.card := Finset.card_erase_add_one hq₀
          have hm' : A0.card + A1.card + A2'.card + A3.card < m := by omega
          have hU_split : (U'.filter (fun u => inc q₀ u)).card + U''.card = U'.card :=
            Finset.card_filter_add_card_filter_not (s := U') (p := fun u => inc q₀ u)
          have hU_splitR : ((U'.filter (fun u => inc q₀ u)).card : ℝ) + (U''.card : ℝ) = (U'.card : ℝ) := by
            exact_mod_cast hU_split
          have hsumR : ((A0.card + A1.card + A2'.card + A3.card : ℕ) : ℝ) + 1 =
              ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
            exact_mod_cast (show A0.card + A1.card + A2'.card + A3.card + 1 =
              A0.card + A1.card + A2.card + A3.card by omega)
          have hinv' : (U0.card : ℝ) - (U''.card : ℝ) ≤
              τ * (M - ((A0.card + A1.card + A2'.card + A3.card : ℕ) : ℝ)) := by
            rw [← hsumR] at hinv
            linarith
          obtain ⟨B0, B1, B2, B3, V', hB0, hB1, hB2, hB3, hV', hVfib, hVinv, d0, d1, d2, d3⟩ :=
            ih _ hm' A0 A1 A2' A3 U'' rfl hA0 hA1 ((Finset.erase_subset q₀ A2).trans hA2) hA3
              ((Finset.filter_subset _ U').trans hU')
              (fun u hu => by
                obtain ⟨huU', hnot⟩ := Finset.mem_filter.mp hu
                obtain ⟨c0, c1, c2, c3⟩ := hfib u huU'
                rw [filter_erase_eq_of_not_inc hnot]
                exact ⟨c0, c1, c2, c3⟩)
              hinv'
          exact ⟨B0, B1, B2, B3, V', hB0, hB1, hB2.trans (Finset.erase_subset q₀ A2), hB3,
            hV'.trans (Finset.filter_subset _ U'), hVfib, hVinv, d0, d1, d2, d3⟩
        · by_cases h3 : ∃ q ∈ A3, ((U'.filter (fun u => inc q u)).card : ℝ) < τ
          · obtain ⟨q₀, hq₀, hlt⟩ := h3
            set A3' := A3.erase q₀
            set U'' := U'.filter (fun u => ¬ inc q₀ u)
            have hcard_drop : A3'.card + 1 = A3.card := Finset.card_erase_add_one hq₀
            have hm' : A0.card + A1.card + A2.card + A3'.card < m := by omega
            have hU_split : (U'.filter (fun u => inc q₀ u)).card + U''.card = U'.card :=
              Finset.card_filter_add_card_filter_not (s := U') (p := fun u => inc q₀ u)
            have hU_splitR : ((U'.filter (fun u => inc q₀ u)).card : ℝ) + (U''.card : ℝ) = (U'.card : ℝ) := by
              exact_mod_cast hU_split
            have hsumR : ((A0.card + A1.card + A2.card + A3'.card : ℕ) : ℝ) + 1 =
                ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := by
              exact_mod_cast (show A0.card + A1.card + A2.card + A3'.card + 1 =
                A0.card + A1.card + A2.card + A3.card by omega)
            have hinv' : (U0.card : ℝ) - (U''.card : ℝ) ≤
                τ * (M - ((A0.card + A1.card + A2.card + A3'.card : ℕ) : ℝ)) := by
              rw [← hsumR] at hinv
              linarith
            obtain ⟨B0, B1, B2, B3, V', hB0, hB1, hB2, hB3, hV', hVfib, hVinv, d0, d1, d2, d3⟩ :=
              ih _ hm' A0 A1 A2 A3' U'' rfl hA0 hA1 hA2 ((Finset.erase_subset q₀ A3).trans hA3)
                ((Finset.filter_subset _ U').trans hU')
                (fun u hu => by
                  obtain ⟨huU', hnot⟩ := Finset.mem_filter.mp hu
                  obtain ⟨c0, c1, c2, c3⟩ := hfib u huU'
                  rw [filter_erase_eq_of_not_inc hnot]
                  exact ⟨c0, c1, c2, c3⟩)
                hinv'
            exact ⟨B0, B1, B2, B3, V', hB0, hB1, hB2, hB3.trans (Finset.erase_subset q₀ A3),
              hV'.trans (Finset.filter_subset _ U'), hVfib, hVinv, d0, d1, d2, d3⟩
          · push Not at h0 h1 h2 h3
            exact ⟨A0, A1, A2, A3, U', Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
              hfib, hinv, h0, h1, h2, h3⟩

lemma card_circles_le_mul_parts {X Y U' : Finset ℝ²}
    (hX0 : (0 : ℝ²) ∉ X) (hY0 : (0 : ℝ²) ∉ Y) (hdisj : Disjoint X Y)
    (hX1 : ∀ u ∈ U', (X.filter (fun q => inc q u)).card = 1)
    (hY1 : ∀ u ∈ U', (Y.filter (fun q => inc q u)).card = 1) :
    U'.card ≤ X.card * Y.card := by
  have hexX : ∀ u ∈ U', ∃ q ∈ X, inc q u := fun u hu => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hX1 u hu]; decide)
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hexY : ∀ u ∈ U', ∃ q ∈ Y, inc q u := fun u hu => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hY1 u hu]; decide)
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let f : ℝ² → ℝ² × ℝ² := fun u =>
    if hu : u ∈ U' then (Classical.choose (hexX u hu), Classical.choose (hexY u hu)) else (0, 0)
  have hmem : U'.image f ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [f]
    rw [dif_pos hu]
    exact Finset.mem_product.mpr
      ⟨(Classical.choose_spec (hexX u hu)).1, (Classical.choose_spec (hexY u hu)).1⟩
  have hinj : Set.InjOn f (U' : Set ℝ²) := by
    intro u1 hu1 u2 hu2 heq
    have h1 : u1 ∈ U' := hu1
    have h2 : u2 ∈ U' := hu2
    dsimp only [f] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    rcases Prod.mk.inj heq with ⟨hx_eq, hy_eq⟩
    set q1 := Classical.choose (hexX u1 h1)
    set q2 := Classical.choose (hexY u1 h1)
    have hq1_1 := Classical.choose_spec (hexX u1 h1)
    have hq2_1 := Classical.choose_spec (hexY u1 h1)
    have hq1_2 := Classical.choose_spec (hexX u2 h2)
    have hq2_2 := Classical.choose_spec (hexY u2 h2)
    have hq1_mem : q1 ∈ X := hq1_1.1
    have hq2_mem : q2 ∈ Y := hq2_1.1
    have hq1ne0 : q1 ≠ 0 := fun h => hX0 (h ▸ hq1_mem)
    have hq2ne0 : q2 ≠ 0 := fun h => hY0 (h ▸ hq2_mem)
    have hq12 : q1 ≠ q2 := fun h => Finset.disjoint_left.mp hdisj hq1_mem (h ▸ hq2_mem)
    have hv1 : inc q1 u2 := by rw [hx_eq]; exact hq1_2.2
    have hv2 : inc q2 u2 := by rw [hy_eq]; exact hq2_2.2
    exact OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_unique_of_pair
      hq1ne0 hq2ne0 hq12 hq1_1.2 hq2_1.2 hv1 hv2
  calc
    U'.card = (U'.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hmem
    _ = X.card * Y.card := Finset.card_product X Y

end OMA.Proof_Erdos101_R8_H2_R2_H2_R1_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1.H1 := by
  intro δ hδ _ S0 S1 S2 S3 U0 S h0 hd01 hd02 hd03 hd12 hd13 hd23 hU0 hU0card
  have hScard_eq : S.card = S0.card + S1.card + S2.card + S3.card := by
    have h012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have h0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    dsimp only [S]
    rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
      Finset.card_union_of_disjoint hd01]
  have hinv0 : (U0.card : ℝ) - (U0.card : ℝ) ≤
      (δ / 4) * (S.card : ℝ) *
        ((S.card : ℝ) - ((S0.card + S1.card + S2.card + S3.card : ℕ) : ℝ)) := by
    rw [← hScard_eq]
    ring_nf
    exact le_rfl
  obtain ⟨A0, A1, A2, A3, U', hA0, hA1, hA2, hA3, hU'sub, hU'fib, hU'inv, d0, d1, d2, d3⟩ :=
    OMA.Proof_Erdos101_R8_H2_R2_H2_R1_H1.peel_step_ind S0 S1 S2 S3 U0 (S.card : ℝ)
      ((δ / 4) * (S.card : ℝ)) (S0.card + S1.card + S2.card + S3.card)
      S0 S1 S2 S3 U0 rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun u hu => (hU0 u hu).2) hinv0
  have hU'card : (δ / 4) * (S.card : ℝ) ^ 2 ≤ (U'.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((A0.card + A1.card + A2.card + A3.card : ℕ) : ℝ) := Nat.cast_nonneg _
    have hτnn : (0 : ℝ) ≤ (δ / 4) * (S.card : ℝ) := by positivity
    nlinarith
  have hS0sub : S0 ⊆ S := Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hS1sub : S1 ⊆ S := Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hS2sub : S2 ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hS3sub : S3 ⊆ S := Finset.subset_union_right
  have hA0sub : A0 ⊆ S := hA0.trans hS0sub
  have hA1sub : A1 ⊆ S := hA1.trans hS1sub
  have hA2sub : A2 ⊆ S := hA2.trans hS2sub
  have hA3sub : A3 ⊆ S := hA3.trans hS3sub
  have hpart_lb : ∀ (X Y : Finset ℝ²), X ⊆ S → Y ⊆ S → Disjoint X Y →
      (∀ u ∈ U', (X.filter (fun q => OMA.Proof_Erdos101_R8_H2_R2_H2_R1_H1.inc q u)).card = 1) →
      (∀ u ∈ U', (Y.filter (fun q => OMA.Proof_Erdos101_R8_H2_R2_H2_R1_H1.inc q u)).card = 1) →
      (δ / 4) * (S.card : ℝ) ≤ (X.card : ℝ) := by
    intro X Y hXS hYS hdXY hX1 hY1
    by_cases hS0 : S.card = 0
    · rw [hS0]; simp
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hle : U'.card ≤ X.card * Y.card :=
        OMA.Proof_Erdos101_R8_H2_R2_H2_R1_H1.card_circles_le_mul_parts
          (fun h => h0 (hXS h)) (fun h => h0 (hYS h)) hdXY hX1 hY1
      have hleS : U'.card ≤ X.card * S.card :=
        hle.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYS))
      have hleR : (U'.card : ℝ) ≤ (X.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hleS
      nlinarith
  have hA0c : (δ / 4) * (S.card : ℝ) ≤ (A0.card : ℝ) :=
    hpart_lb A0 A1 hA0sub hA1sub (Disjoint.mono hA0 hA1 hd01)
      (fun u hu => (hU'fib u hu).1) (fun u hu => (hU'fib u hu).2.1)
  have hA1c : (δ / 4) * (S.card : ℝ) ≤ (A1.card : ℝ) :=
    hpart_lb A1 A0 hA1sub hA0sub (Disjoint.mono hA1 hA0 hd01.symm)
      (fun u hu => (hU'fib u hu).2.1) (fun u hu => (hU'fib u hu).1)
  have hA2c : (δ / 4) * (S.card : ℝ) ≤ (A2.card : ℝ) :=
    hpart_lb A2 A0 hA2sub hA0sub (Disjoint.mono hA2 hA0 hd02.symm)
      (fun u hu => (hU'fib u hu).2.2.1) (fun u hu => (hU'fib u hu).1)
  have hA3c : (δ / 4) * (S.card : ℝ) ≤ (A3.card : ℝ) :=
    hpart_lb A3 A0 hA3sub hA0sub (Disjoint.mono hA3 hA0 hd03.symm)
      (fun u hu => (hU'fib u hu).2.2.2) (fun u hu => (hU'fib u hu).1)
  exact ⟨A0, A1, A2, A3, U', hA0, hA1, hA2, hA3, hU'sub, hU'fib, hU'card,
    hA0c, hA1c, hA2c, hA3c, d0, d1, d2, d3⟩
