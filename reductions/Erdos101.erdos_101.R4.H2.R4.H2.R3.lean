import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4

/-! Three noncollinear anchors give three distinguished pencils. Sending two anchors
to infinity and the third to the origin reduces the geometric obstruction to a
pinned-slope bound on points with distinct first coordinates, second coordinates,
and slopes from the origin. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Count triples of neighbors of a point in Y. Only quadratically many triples of
anchors in B are collinear, since the joining line of any two contains at most four points.
Averaging the remaining triples gives a common neighborhood of linear size. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
    ∀ (V B Y : Finset ℝ²) (R : ℝ² → ℝ² → Prop), N ≤ V.card →
      NonCollinearFor 5 (V : Set ℝ²) → B ⊆ V → Y ⊆ V →
      d * (V.card : ℝ) ≤ B.card →
      (∀ p ∈ B, d * (V.card : ℝ) ≤ (Y.filter (R p)).card) →
      ∃ u ∈ B, ∃ v ∈ B, ∃ r ∈ B, ¬ Collinear ℝ ({u, v, r} : Set ℝ²) ∧
        ∃ W ⊆ Y, b * (V.card : ℝ) ≤ W.card ∧
          ∀ w ∈ W, R u w ∧ R v w ∧ R r w

/-- Put the line through u and v at infinity and r at the origin. Deleting the
vanishing line costs at most four points and at most four lines of each surviving
pencil. Discard the finitely many exceptional radial lines through those deleted
points. Greedy thinning of the common neighbors makes all three projections injective. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ,
    ∀ (V W : Finset ℝ²) (u v r : ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) → W ⊆ V →
      u ∈ V → v ∈ V → r ∈ V → ¬ Collinear ℝ ({u, v, r} : Set ℝ²) →
      a * (V.card : ℝ) ≤ W.card → (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ w ∈ W, (∀ p ∈ ({u, v, r} : Finset ℝ²), ∃ L ∈ A, p ∈ L ∧ w ∈ L) ∧
        a * (V.card : ℝ) ≤ (A.filter (fun L => w ∈ L)).card) →
      ∃ T P : Finset ℝ², V.card ≤ T.card + 4 ∧ P ⊆ T ∧ (0 : ℝ²) ∈ T ∧
        NonCollinearFor 5 (T : Set ℝ²) ∧ k * (T.card : ℝ) ≤ P.card ∧
        Set.InjOn (fun w : ℝ² => w 0) P ∧ Set.InjOn (fun w : ℝ² => w 1) P ∧
        Set.InjOn (fun w : ℝ² => w 1 / w 0) P ∧
        (∀ w ∈ P, w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
          (T.filter (fun q => q 0 = w 0)).card = 3 ∧
          (T.filter (fun q => q 1 = w 1)).card = 3 ∧
          (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card = 4) ∧
        ∀ w ∈ P, ∃ M : Finset ℝ, k * (T.card : ℝ) ≤ M.card ∧
          ∀ m ∈ M, 4 ≤ (T.filter (fun q => q 1 - w 1 = m * (q 0 - w 0))).card

/-- A pinned-slope estimate restricted to a partial permutation. Each marked point
has two companions in its row and column, and three on its line through the origin.
Some marked point has few slopes attained by three other points. -/
def H3 : Prop :=
  ∀ k : ℝ, 0 < k → ∃ N : ℕ, ∀ T P : Finset ℝ², N ≤ T.card → P ⊆ T →
    (0 : ℝ²) ∈ T → NonCollinearFor 5 (T : Set ℝ²) → k * (T.card : ℝ) ≤ P.card →
    Set.InjOn (fun w : ℝ² => w 0) P → Set.InjOn (fun w : ℝ² => w 1) P →
    Set.InjOn (fun w : ℝ² => w 1 / w 0) P →
    (∀ w ∈ P, w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
      (T.filter (fun q => q 0 = w 0)).card = 3 ∧
      (T.filter (fun q => q 1 = w 1)).card = 3 ∧
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card = 4) →
    ∃ w ∈ P, ∀ M : Finset ℝ,
      (∀ m ∈ M, 4 ≤ (T.filter (fun q => q 1 - w 1 = m * (q 0 - w 0))).card) →
      (M.card : ℝ) < k * T.card

/-- Restrict the opposite part to the actual neighbors of p. The parent pencil
packing lemma then bounds its degree by the size of this neighborhood. -/
lemma degree_le_neighbors {V B Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hBY : Disjoint B Y) (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (Y.filter (fun q => q ∈ L)).card = 1) {p : ℝ²} (hp : p ∈ B) :
    (A.filter (fun L => p ∈ L)).card ≤
      (Y.filter (fun q => ∃ L ∈ A, p ∈ L ∧ q ∈ L)).card := by
  let U := Y.filter (fun q => ∃ L ∈ A, p ∈ L ∧ q ∈ L)
  let F := A.filter (fun L => p ∈ L)
  have hpack := OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_star_le_part
    (A := F) (V := V) (Vj := U) (hBY.mono_right (Finset.filter_subset ..))
  have hFU : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (U.filter (fun q => q ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    refine ⟨(hA L hLA).1, ?_⟩
    have he : U.filter (fun q => q ∈ L) = Y.filter (fun q => q ∈ L) := by
      ext q
      simp only [U, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, L, hLA, hpL, h.2⟩, h.2⟩⟩
    rw [he, (hA L hLA).2]
  simpa [F, Finset.filter_filter] using hpack hFU hp

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R4.H2 := by
  intro extract normalize pinned η c hη hc
  let d := min η c
  obtain ⟨b, hb, N₁, common⟩ := extract d (lt_min hη hc)
  let a := min b η
  obtain ⟨k, hk, N₂, chart⟩ := normalize a (lt_min hb hη)
  obtain ⟨N₃, sparse⟩ := pinned k hk
  refine ⟨max N₁ (max N₂ (N₃ + 4)), ?_⟩
  intro V V0 V1 V2 V3 B A D hN h5 h0 h1 _ _ hB h01 _ _ _ _ _ _ _ _ _ hA hdeg
    _ _ hsize hD _ _ _ _ hbucket
  have hn : 0 ≤ (V.card : ℝ) := by positivity
  let R := fun p q : ℝ² => ∃ L ∈ A, p ∈ L ∧ q ∈ L
  have hneighbors (p) (hp : p ∈ B) : d * (V.card : ℝ) ≤ (V1.filter (R p)).card := by
    have hpack := degree_le_neighbors h01 (fun L hL =>
      ⟨(hA L hL).1, (hA L hL).2.2.1⟩) (hB hp)
    exact (mul_le_mul_of_nonneg_right (min_le_left η c) hn).trans
      (hD.trans (by exact_mod_cast (hbucket p hp).1.trans hpack))
  obtain ⟨u, hu, v, hv, r, hr, htri, W, hWY, hWcard, hthree⟩ :=
    common V B V1 R (by omega) h5 (hB.trans h0) h1
      ((mul_le_mul_of_nonneg_right (min_le_right η c) hn).trans hsize) (by
        intro p hp
        rw [Finset.filter_congr_decidable V1 (R p) (fun q => Classical.propDecidable (R p q))]
        exact hneighbors p hp)
  have hpencils (w) (hw : w ∈ W) :
      (∀ p ∈ ({u, v, r} : Finset ℝ²), ∃ L ∈ A, p ∈ L ∧ w ∈ L) ∧
      a * (V.card : ℝ) ≤ (A.filter (fun L => w ∈ L)).card := by
    obtain ⟨huw, hvw, hrw⟩ := hthree w hw
    constructor
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · exact (mul_le_mul_of_nonneg_right (min_le_right b η) hn).trans
        (hdeg w (by simp [hWY hw]))
  obtain ⟨T, P, hTcard, hP, hz, hT5, hPcard, hx, hy, hs, hfibers, hslopes⟩ :=
    chart V W u v r A (by omega) h5 (hWY.trans h1) (h0 (hB hu)) (h0 (hB hv)) (h0 (hB hr))
      htri ((mul_le_mul_of_nonneg_right (min_le_left b η) hn).trans hWcard)
      (fun L hL => (hA L hL).1) hpencils
  obtain ⟨w, hw, hfew⟩ := sparse T P (by omega) hP hz hT5 hPcard hx hy hs hfibers
  obtain ⟨M, hmany, hM⟩ := hslopes w hw
  exact ((hfew M hM).not_ge hmany).elim

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3
