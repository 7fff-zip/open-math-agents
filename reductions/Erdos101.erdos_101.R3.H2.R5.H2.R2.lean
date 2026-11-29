import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5

/-!
Assign a secant to each generated point in each anchor block. Two points from
the first two blocks determine a member of the line family, and each assigned
secant carries at most two points of the ambient set. This encodes the family
in a bipartite graph to which four-coordinate box counting applies.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Box supersaturation for a bipartite graph whose vertices have two-coordinate
labels with fibres of size at most two. A box has eight distinct labels.
Its four left lifts and four right lifts realize all sixteen graph edges.
One can index the two lifts in each fibre, keep a dense pair of index classes,
then apply four rounds of Cauchy-Schwarz to the resulting four-coordinate set.
Boxes with repeated labels cost at most 28 times the seventh power of the
alphabet size. -/
def H1 : Prop :=
  ∀ (K : ℕ) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ B S T : Finset ℝ², B.card ^ 2 ≤ K * n →
    ∀ f g : ℝ² → ℝ² × ℝ²,
      (∀ x ∈ S, f x ∈ B ×ˢ B) → (∀ x ∈ T, g x ∈ B ×ˢ B) →
      (∀ e, (S.filter (fun x => f x = e)).card ≤ 2) →
      (∀ e, (T.filter (fun x => g x = e)).card ≤ 2) →
      ∀ D : Finset (ℝ² × ℝ²), D ⊆ S ×ˢ T → η * (n : ℝ) ^ 2 ≤ D.card →
      ∃ Q : Finset (Fin 4 → Fin 2 → ℝ²), δ * (n : ℝ) ^ 4 ≤ Q.card ∧
        ∀ z ∈ Q, Function.Injective (fun ij : Fin 4 × Fin 2 => z ij.1 ij.2) ∧
          ∃ s t : Fin 2 → Fin 2 → ℝ²,
            (∀ i j, f (s i j) = (z 0 i, z 1 j) ∧ g (t i j) = (z 2 i, z 3 j)) ∧
            ∀ i j k l, (s i j, t k l) ∈ D

/-- Count pairs of anchor quadrilaterals. On the four cross-secants of each
quadrilateral choose one generated point per secant. All sixteen lines joining
the two sets of four chosen points must have completions in both remaining
anchor blocks. The secant assignment F is fixed across all quadrilaterals. -/
def H2 : Prop :=
  ∀ (K : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ², (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
    ∀ F : Fin 4 → ℝ² → ℝ² × ℝ²,
    let gen := fun (i : Fin 4) (x : ℝ²) =>
      let e := F i x
      e.1 ∈ P i ∧ e.2 ∈ P i ∧ e.1 ≠ e.2 ∧ x ∈ line[ℝ, e.1, e.2] ∧
        ∃ c ∈ P i, ∃ d ∈ P i, c ≠ d ∧ line[ℝ, e.1, e.2] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, c, d]
    ∀ Q : Finset (Fin 4 → Fin 2 → ℝ²),
      (∀ z ∈ Q, Function.Injective (fun ij : Fin 4 × Fin 2 => z ij.1 ij.2) ∧
        ∃ s t : Fin 2 → Fin 2 → ℝ²,
          (∀ i j, F 0 (s i j) = (z 0 i, z 1 j) ∧ F 1 (t i j) = (z 2 i, z 3 j)) ∧
          ∀ i j k l, ∃ p : Fin 4 → ℝ², p 0 = s i j ∧ p 1 = t k l ∧
            Function.Injective p ∧ ∀ h, p h ∈ U ∧ p h ∈ line[ℝ, s i j, t k l] ∧ gen h (p h)) →
      (Q.card : ℝ) < δ * (U.card : ℝ) ^ 4

/-- All points with the same assigned ordered secant belong to a single
line containing its two anchor endpoints. There are at most two more places
on that line. -/
lemma secant_fibre {U B S : Finset ℝ²} (hUB : Disjoint U B)
    (hnc : NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²))
    (hSU : S ⊆ U) (f : ℝ² → ℝ² × ℝ²)
    (hf : ∀ x ∈ S, (f x).1 ∈ B ∧ (f x).2 ∈ B ∧ (f x).1 ≠ (f x).2 ∧
      x ∈ line[ℝ, (f x).1, (f x).2]) (e : ℝ² × ℝ²) :
    (S.filter (fun x => f x = e)).card ≤ 2 := by
  let V := S.filter (fun x => f x = e)
  by_cases hV : V.Nonempty
  · obtain ⟨y, hy⟩ := hV
    obtain ⟨hyS, hye⟩ := Finset.mem_filter.mp hy
    obtain ⟨ha, hb, hab, _⟩ := hye ▸ hf y hyS
    apply le_trans _ (OMA.R_Erdos101_erdos_101_R3_H2_R5.anchor_line_cap_two hUB hnc ha hb hab)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxS, hxe⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hSU hxS, hxe ▸ (hf x hxS).2.2.2⟩
  · change V.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp hV]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5.H2 := by
  intro hbox hgeom K η hη
  obtain ⟨δ, hδ, N₁, boxes⟩ := hbox K η hη
  obtain ⟨N₂, sparse⟩ := hgeom K δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro U hN P hdis hUP hnc hbudget A hA
  by_contra! hdense
  let B := Finset.univ.biUnion P
  have hPB (i : Fin 4) : P i ⊆ B := fun _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hUB : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxB
    exact Finset.disjoint_left.mp (hUP i) hx hi
  have hBsq : B.card ^ 2 ≤ K * U.card :=
    (Nat.pow_le_pow_left Finset.card_biUnion_le 2).trans hbudget
  let G := fun (i : Fin 4) (x : ℝ²) (e : ℝ² × ℝ²) =>
    e.1 ∈ P i ∧ e.2 ∈ P i ∧ e.1 ≠ e.2 ∧ x ∈ line[ℝ, e.1, e.2] ∧
      ∃ c ∈ P i, ∃ d ∈ P i, c ≠ d ∧ line[ℝ, e.1, e.2] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, c, d]
  let F (i : Fin 4) (x : ℝ²) := if h : ∃ e, G i x e then h.choose else (x, x)
  have hF {i x} (h : ∃ e, G i x e) : G i x (F i x) := by
    simpa only [F, dif_pos h] using h.choose_spec
  let S (i : Fin 4) := U.filter (fun x => G i x (F i x))
  have hsec (i : Fin 4) (x : ℝ²) (hx : x ∈ S i) :
      (F i x).1 ∈ B ∧ (F i x).2 ∈ B ∧ (F i x).1 ≠ (F i x).2 ∧
      x ∈ line[ℝ, (F i x).1, (F i x).2] := by
    have hg : G i x (F i x) := (Finset.mem_filter.mp hx).2
    exact ⟨hPB i hg.1, hPB i hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
  have hlabel (i : Fin 4) (x : ℝ²) (hx : x ∈ S i) : F i x ∈ B ×ˢ B :=
    Finset.mem_product.mpr ⟨(hsec i x hx).1, (hsec i x hx).2.1⟩
  have hfibre (i : Fin 4) := secant_fibre hUB hnc (Finset.filter_subset _ U) (F i) (hsec i)
  let D := (S 0 ×ˢ S 1).filter (fun xy => ∃ p : Fin 4 → ℝ²,
    p 0 = xy.1 ∧ p 1 = xy.2 ∧ Function.Injective p ∧
      ∀ h, p h ∈ U ∧ p h ∈ line[ℝ, xy.1, xy.2] ∧ G h (p h) (F h (p h)))
  have hcover : A ⊆ D.image (fun xy => line[ℝ, xy.1, xy.2]) := by
    intro L hL
    obtain ⟨hfour, p, hinj, hp⟩ := hA L hL
    have hgood (i : Fin 4) : G i (p i) (F i (p i)) := by
      obtain ⟨_, _, a, ha, b, hb, c, hc, d, hd, hab, _, _, _, _, hcd, hne, hp₁, hp₂⟩ := hp i
      exact hF ⟨(a,b), ha, hb, hab, hp₁, c, hc, d, hd, hcd, hne, hp₂⟩
    have heq := OMA.R_Erdos101_erdos_101_R3_H2_R5.line_through hfour
      (hp 0).2.1 (hp 1).2.1 (hinj.ne (by decide : (0 : Fin 4) ≠ 1))
    refine Finset.mem_image.mpr ⟨(p 0, p 1), Finset.mem_filter.mpr ⟨?_, ?_⟩, heq⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hp 0).1, hgood 0⟩,
        Finset.mem_filter.mpr ⟨(hp 1).1, hgood 1⟩⟩
    · exact ⟨p, rfl, rfl, hinj, fun i => ⟨(hp i).1, heq ▸ (hp i).2.1, hgood i⟩⟩
  have hcount : A.card ≤ D.card := (Finset.card_le_card hcover).trans Finset.card_image_le
  obtain ⟨Q, hQ, hboxes⟩ := boxes U.card ((le_max_left _ _).trans hN) B (S 0) (S 1) hBsq
    (F 0) (F 1) (hlabel 0) (hlabel 1) (hfibre 0) (hfibre 1)
    D (Finset.filter_subset _ _) (hdense.trans (by exact_mod_cast hcount))
  apply (not_lt_of_ge hQ) (sparse U ((le_max_right _ _).trans hN) P hdis hUP hnc hbudget F Q ?_)
  intro z hz
  obtain ⟨hzI, s, t, hst, hedges⟩ := hboxes z hz
  exact ⟨hzI, s, t, hst, fun i j k l => (Finset.mem_filter.mp (hedges i j k l)).2⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R2
