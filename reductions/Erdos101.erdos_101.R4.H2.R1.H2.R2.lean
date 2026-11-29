import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1

/-!
Project a quadruple to its second and fourth points and color the resulting
edge by its third point. Pair injectivity makes the color classes disjoint
matchings. An accidental triangle at a marker uses two endpoints matched
separately at that marker, with their connecting edge in another color.

Two markers sharing many such endpoint pairs give the four joining lines
and the crossbar counted in the geometric hypothesis. The crossbar misses
both markers because its four points include just one point of their part.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

/- In the tripartite graph on the markers and two copies of the endpoint set,
each matching edge, together with its marker, gives an edge-disjoint triangle.
Triangle removal gives a cubic number of triangles. Discard the at most
quadratically many original triangles to obtain the flags below. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α : Type) (V W : Finset α) (M : α → Finset (α × α)),
      N ≤ V.card → W ⊆ V → c * V.card ≤ W.card →
      (∀ w ∈ W, M w ⊆ V ×ˢ V ∧ c * V.card ≤ (M w).card) →
      (∀ w ∈ W, ∀ e ∈ M w, ∀ f ∈ M w, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      (∀ w ∈ W, ∀ z ∈ W, w ≠ z → Disjoint (M w) (M z)) →
      ∃ F : Finset (α × (α × α)), δ * (V.card : ℝ) ^ 3 ≤ F.card ∧
        ∀ p ∈ F, p.1 ∈ W ∧
          (∃ z ∈ W, z ≠ p.1 ∧ p.2 ∈ M z) ∧
          (∃ e ∈ M p.1, e.1 = p.2.1) ∧ (∃ f ∈ M p.1, f.2 = p.2.2)

/- Count pairs of distinct markers over each endpoint pair. The sum of
squared fiber sizes gives a quadratic common neighborhood for two markers. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (α β : Type) (n : ℕ) (W : Finset α) (P : Finset β) (F : Finset (α × β)),
      N ≤ n → W.card ≤ n → P.card ≤ n ^ 2 → F ⊆ W ×ˢ P →
      δ * (n : ℝ) ^ 3 ≤ F.card →
      ∃ s ∈ W, ∃ t ∈ W, s ≠ t ∧ ∃ E : Finset β,
        η * (n : ℝ) ^ 2 ≤ E.card ∧ ∀ e ∈ E, (s, e) ∈ F ∧ (t, e) ∈ F

/- Draw the four lines joining two markers s,t to two endpoints a,b.
Count the ordered endpoint pairs for which all four lines are four-point
lines and the crossbar ab is a fifth four-point line through another marker.
The markers themselves lie on four-point lines from both original foci. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (V W : Finset ℝ²),
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) → W ⊆ V →
    ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
    (∀ w ∈ W, line[ℝ, u, w] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, v, w] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∀ s ∈ W, ∀ t ∈ W, s ≠ t → ∀ E : Finset (ℝ² × ℝ²), E ⊆ V ×ˢ V →
    (∀ e ∈ E,
      line[ℝ, s, e.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, s, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, t, e.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, t, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      s ∉ line[ℝ, e.1, e.2] ∧ t ∉ line[ℝ, e.1, e.2] ∧
      ∃ z ∈ W, z ∈ line[ℝ, e.1, e.2]) →
    (E.card : ℝ) < η * (V.card : ℝ) ^ 2

lemma ne_of_parts {α : Type} {A B : Finset α} {a b : α}
    (hd : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
  rintro rfl
  exact Finset.disjoint_left.mp hd ha hb

lemma only_marker {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {x a z b w : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hx : x ∈ V) (ha : a ∈ V) (hz : z ∈ V) (hb : b ∈ V) (hw : w ∈ V)
    (lx : x ∈ L) (la : a ∈ L) (lz : z ∈ L) (lb : b ∈ L) (lw : w ∈ L)
    (hxa : x ≠ a) (hxz : x ≠ z) (hxb : x ≠ b)
    (haz : a ≠ z) (hab : a ≠ b) (hzb : z ≠ b)
    (hwx : w ≠ x) (hwa : w ≠ a) (hwb : w ≠ b) : w = z := by
  let S : Finset ℝ² := {x, a, z, b}
  have hs : S ⊆ V.filter (fun p => p ∈ L) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr (by constructor <;> assumption)
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [OMA.R_Erdos101_erdos_101_R4.four_points hL]
    simp [S, hxa, hxz, hxb, haz, hab, hzb])
  have hmem : w ∈ S := he.symm ▸ Finset.mem_filter.mpr ⟨hw, lw⟩
  simpa [S, hwx, hwa, hwb] using hmem

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R1.H2 := by
  intro htri hcommon hgeom c hc
  obtain ⟨δ, hδ, N₁, hflags⟩ := htri c hc
  obtain ⟨η, hη, N₂, hpair⟩ := hcommon δ hδ
  obtain ⟨N₃, hbound⟩ := hgeom η hη
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro V V0 V1 V2 V3 hN hnc i0 i1 i2 i3 d01 d02 d03 d12 d13 d23 Q hQ hinj
    u hu v hv huv W iW hW
  by_contra! hlarge
  let edge := fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.1, q.2.2.2)
  let M := fun w : ℝ² => (Q.filter (fun q => q.2.2.1 = w)).image edge
  have hrepr {w : ℝ²} {e : ℝ² × ℝ²} (he : e ∈ M w) :
      ∃ q ∈ Q, q.2.2.1 = w ∧ edge q = e := by
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp he
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, heq⟩
  have hedge {q r} (hq : q ∈ Q) (hr : r ∈ Q) (he : edge q = edge r) : q = r :=
    hinj q hq r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj he))))))
  have hsub (w : ℝ²) : M w ⊆ V ×ˢ V := by
    intro e he
    obtain ⟨q, hq, _, rfl⟩ := hrepr he
    exact Finset.mem_product.mpr ⟨i1 (hQ q hq).2.1, i3 (hQ q hq).2.2.2.1⟩
  have hsize (w : ℝ²) (hw : w ∈ W) : c * V.card ≤ (M w).card := by
    have heq : (M w).card = (Q.filter (fun q => q.2.2.1 = w)).card :=
      Finset.card_image_of_injOn (fun _ hq _ hr he =>
        hedge (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 he)
    rw [heq]
    exact (hW w hw).2.2
  have hmatch (w : ℝ²) (_ : w ∈ W) (e : ℝ² × ℝ²) (he : e ∈ M w)
      (f : ℝ² × ℝ²) (hf : f ∈ M w) (hs : e.1 = f.1 ∨ e.2 = f.2) : e = f := by
    obtain ⟨q, hq, hqw, rfl⟩ := hrepr he
    obtain ⟨r, hr, hrw, rfl⟩ := hrepr hf
    apply congrArg edge
    apply hinj q hq r hr
    rcases hs with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hqw.trans hrw.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqw.trans hrw.symm, h⟩))))
  have hdis (w : ℝ²) (_ : w ∈ W) (z : ℝ²) (_ : z ∈ W) (hne : w ≠ z) :
      Disjoint (M w) (M z) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨q, hq, hqw, hqe⟩ := hrepr he
    obtain ⟨r, hr, hrz, hre⟩ := hrepr hf
    obtain rfl := hedge hq hr (hqe.trans hre.symm)
    exact hne (hqw.symm.trans hrz)
  have iWV := iW.trans i2
  obtain ⟨F, hFsize, hF⟩ := hflags _ V W M ((le_max_left ..).trans hN) iWV hlarge
    (fun w hw => ⟨hsub w, hsize w hw⟩) hmatch hdis
  have hFsub : F ⊆ W ×ˢ (V ×ˢ V) := by
    intro p hp
    obtain ⟨hw, ⟨z, _, _, he⟩, _⟩ := hF p hp
    exact Finset.mem_product.mpr ⟨hw, hsub z he⟩
  have hN' := (le_max_right N₁ (max N₂ N₃)).trans hN
  obtain ⟨s, hs, t, ht, hst, E, hEsize, hE⟩ := hpair _ _ V.card W (V ×ˢ V) F
    ((le_max_left ..).trans hN') (Finset.card_le_card iWV) (by simp [pow_two]) hFsub hFsize
  have focal {x w : ℝ²} (hex : ∃ q ∈ Q, q.1 = x ∧ q.2.2.1 = w) :
      line[ℝ, x, w] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨q, hq, rfl, rfl⟩ := hex
    obtain ⟨h0, _, h2, _, hL, hz, _⟩ := hQ q hq
    rwa [OMA.R_Erdos101_erdos_101_R4.line_through hL (left_mem_affineSpan_pair ℝ _ _)
      hz (ne_of_parts d02 h0 h2)]
  have spokes {w : ℝ²} {e : ℝ² × ℝ²} (he : e ∈ M w) :
      line[ℝ, w, e.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, w, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨q, hq, rfl, rfl⟩ := hrepr he
    obtain ⟨_, h1, h2, h3, hL, hz, hb⟩ := hQ q hq
    change line[ℝ, q.2.2.1, q.2.1] ∈ _ ∧ line[ℝ, q.2.2.1, q.2.2.2] ∈ _
    rw [OMA.R_Erdos101_erdos_101_R4.line_through hL hz (right_mem_affineSpan_pair ℝ _ _)
      (ne_of_parts d12 h1 h2).symm,
      OMA.R_Erdos101_erdos_101_R4.line_through hL hz hb (ne_of_parts d23 h2 h3)]
    exact ⟨hL, hL⟩
  have flag {w : ℝ²} {e : ℝ² × ℝ²} (hp : (w, e) ∈ F) :
      line[ℝ, w, e.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, w, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      w ∉ line[ℝ, e.1, e.2] ∧ ∃ z ∈ W, z ∈ line[ℝ, e.1, e.2] := by
    obtain ⟨hw, ⟨z, hzw, hne, he⟩, ⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩ := hF _ hp
    refine ⟨hea ▸ (spokes ha).1, heb ▸ (spokes hb).2, ?_⟩
    obtain ⟨q, hq, hqz, rfl⟩ := hrepr he
    obtain ⟨h0, h1, h2, h3, hL, l2, l3⟩ := hQ q hq
    have l0 := left_mem_affineSpan_pair ℝ q.1 q.2.1
    have l1 := right_mem_affineSpan_pair ℝ q.1 q.2.1
    change line[ℝ, q.2.1, q.2.2.2] ∈ _ ∧ w ∉ line[ℝ, q.2.1, q.2.2.2] ∧
      ∃ z ∈ W, z ∈ line[ℝ, q.2.1, q.2.2.2]
    rw [OMA.R_Erdos101_erdos_101_R4.line_through hL l1 l3 (ne_of_parts d13 h1 h3)]
    refine ⟨hL, ?_, q.2.2.1, hqz ▸ hzw, l2⟩
    intro lw
    have hw2 := iW hw
    have heq := only_marker hL (i0 h0) (i1 h1) (i2 h2) (i3 h3) (i2 hw2)
      l0 l1 l2 l3 lw (ne_of_parts d01 h0 h1) (ne_of_parts d02 h0 h2)
      (ne_of_parts d03 h0 h3) (ne_of_parts d12 h1 h2) (ne_of_parts d13 h1 h3)
      (ne_of_parts d23 h2 h3) (ne_of_parts d02 h0 hw2).symm
      (ne_of_parts d12 h1 hw2).symm (ne_of_parts d23 hw2 h3)
    exact hne (hqz.symm.trans heq.symm)
  apply (not_lt_of_ge hEsize)
  apply hbound V W ((le_max_right ..).trans hN') hnc iWV u (i0 hu) v (i0 hv) huv
    (fun w hw => ⟨focal (hW w hw).1, focal (hW w hw).2.1⟩) s hs t ht hst E
  · intro e he
    exact (Finset.mem_product.mp (hFsub (hE e he).1)).2
  · intro e he
    obtain ⟨hs₁, hs₂, hl, hns, hz⟩ := flag (hE e he).1
    obtain ⟨ht₁, ht₂, _, hnt, _⟩ := flag (hE e he).2
    exact ⟨hs₁, hs₂, ht₁, ht₂, hl, hns, hnt, hz⟩

end OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R2
