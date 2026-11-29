import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3

/-!
A counterexample with density δ supplies at least δ² |V|² / 4 distinct
nonfocal lines. Mark a center on each line and sample outside the four
foci. Keeping three partners on the line and two on each focal ray, while
excluding the center, converts the line into a trisecant through a common
point of four ordinary secants.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5

/-- A fair random subset includes eleven prescribed witnesses and excludes
one marked point with probability at least one in 4096. Averaging over
all subsets works even when the witness sets of different indices overlap. -/
def H1 : Prop :=
  ∀ {α β : Type} (U : Finset α) (E : Finset β) (x : β → α) (s : β → Finset α),
    (∀ e ∈ E, x e ∈ U ∧ x e ∉ s e ∧ s e ⊆ U ∧ (s e).card ≤ 11) →
    ∃ B ⊆ U, ∃ G ⊆ E, E.card ≤ 4096 * G.card ∧
      ∀ e ∈ G, x e ∉ B ∧ s e ⊆ B

/-- Among the trisecants of B, count those passing through an external
point of P. Seen from each of four foci, the points of P lie on distinct
ordinary secants of B. All three sets are contained in a five-free set V. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B P : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      B ⊆ V → P ⊆ V → Disjoint P B →
      ∀ q : Fin 4 → ℝ², (∀ i, q i ∈ V ∧ q i ∉ B ∧ q i ∉ P) →
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
        (∀ i, Set.InjOn (fun p : ℝ² => line[ℝ, q i, p]) (P : Set ℝ²)) →
        (∀ p ∈ P, ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 2 (B : Set ℝ²)) →
        ∀ G : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ G, L ∈ linesWithPointsFor 3 (B : Set ℝ²) ∧ ∃ p ∈ P, p ∈ L) →
          (G.card : ℝ) < ε * (V.card : ℝ) ^ 2

lemma secant_of_trace {V B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) {k : ℕ} (hk : 1 < k)
    (h : (B.filter (fun p => p ∈ L)).card = k) :
    L ∈ linesWithPointsFor k (B : Set ℝ²) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (h.trans_gt hk)
  obtain ⟨haB, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbB, hbL⟩ := Finset.mem_filter.mp hb
  refine ⟨⟨a, haB, b, hbB, hab, line_through hL haL hbL hab⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ B = (B.filter (fun p => p ∈ L) : Finset ℝ²) := by
    ext p
    simp [and_comm]
  rwa [he, Set.ncard_coe_finset]

lemma count_marked_lines {V W : Finset ℝ²} (hWV : W ⊆ V)
    {E : Finset (AffineSubspace ℝ ℝ²)}
    (hE : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    {d : ℝ} (hd : ∀ p ∈ W, d ≤ ((E.filter (fun L => p ∈ L)).card : ℝ)) :
    (W.card : ℝ) * d ≤ 4 * E.card := by
  have hcount : (∑ p ∈ W, (E.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ E, (W.filter (fun p => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  have hcap : (∑ p ∈ W, (E.filter (fun L => p ∈ L)).card) ≤ E.card * 4 := by
    rw [hcount]
    calc
      _ ≤ ∑ _L ∈ E, 4 := Finset.sum_le_sum fun L hL =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hWV)).trans_eq (four_points (hE L hL))
      _ = _ := by simp
  calc
    _ = ∑ _p ∈ W, d := by simp
    _ ≤ ∑ p ∈ W, ((E.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum hd
    _ ≤ _ := by rw [mul_comm]; exact_mod_cast hcap

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3.H2 := by
  intro sample sparse δ hδ
  obtain ⟨N, hN⟩ := sparse (δ ^ 2 / 16384) (by positivity)
  refine ⟨N, ?_⟩
  intro V W hVN hWV hnc q _ _ _ _ _ _ hq hqnc hweb _ hbij hdeg
  have hside (p) (hp : p ∈ W) := (hweb p hp).2.2.2.1
  have hray (p) (hp : p ∈ W) := (hweb p hp).2.2.2.2
  have hpq (p) (hp : p ∈ W) (i : Fin 4) : p ≠ q i := by
    obtain ⟨j, hij⟩ := exists_ne i
    rintro rfl
    exact hside _ hp i j hij.symm (left_mem_affineSpan_pair ℝ _ _)
  by_cases hlarge : 1 / 3 ≤ δ
  · have hb := focal_pencil_upper_bound (hq 0) (fun p hp => hray p hp 0)
    rw [hbij 0] at hb
    have hpos : 0 < V.card := Finset.card_pos.mpr ⟨_, hq 0⟩
    have hlt : 3 * W.card < V.card := by omega
    have hreal : 3 * (W.card : ℝ) < V.card := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)]
  by_contra! hw
  let E := (four_lines_finite V).toFinset.filter
    (fun L => (∃ p ∈ W, p ∈ L) ∧ ∀ i, q i ∉ L)
  have hE (L) (hL : L ∈ E) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp hL).1
  have hcount : (W.card : ℝ) * (δ * V.card) ≤ 4 * E.card := by
    apply count_marked_lines hWV hE
    intro p hp
    obtain ⟨A, hA, hall⟩ := hdeg p hp
    apply hA.trans
    exact_mod_cast Finset.card_le_card (show A ⊆ E.filter (fun L => p ∈ L) from by
      intro L hL
      obtain ⟨hpL, hfour, havoid⟩ := hall L hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(four_lines_finite V).mem_toFinset.mpr hfour, ⟨p, hp, hpL⟩, havoid⟩, hpL⟩)
  let x (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if h : ∃ p ∈ W, p ∈ L then h.choose else 0
  have hx (L) (hL : L ∈ E) : x L ∈ W ∧ x L ∈ L := by
    have he := (Finset.mem_filter.mp hL).2.1
    simpa only [x, dif_pos he] using he.choose_spec
  let U := V.filter (fun a => ∀ i, a ≠ q i)
  let ray (p : ℝ²) (i : Fin 4) := line[ℝ, q i, p]
  let pair (p : ℝ²) (i : Fin 4) := ((V.filter (fun a => a ∈ ray p i)).erase p).erase (q i)
  have hpair (p) (hp : p ∈ W) (i : Fin 4) : (pair p i).card = 2 := by
    have hm : p ∈ V.filter (fun a => a ∈ ray p i) :=
      Finset.mem_filter.mpr ⟨hWV hp, right_mem_affineSpan_pair ℝ _ _⟩
    have hqmem : q i ∈ (V.filter (fun a => a ∈ ray p i)).erase p :=
      Finset.mem_erase.mpr ⟨(hpq p hp i).symm, Finset.mem_filter.mpr
        ⟨hq i, left_mem_affineSpan_pair ℝ _ _⟩⟩
    dsimp only [pair]
    rw [Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem hm, four_points (hray p hp i)]
  let triple (L : AffineSubspace ℝ ℝ²) := (V.filter (fun a => a ∈ L)).erase (x L)
  let s (L : AffineSubspace ℝ ℝ²) := triple L ∪ Finset.univ.biUnion (pair (x L))
  have htr (L) (hL : L ∈ E) : (triple L).card = 3 := by
    dsimp only [triple]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hWV (hx L hL).1, (hx L hL).2⟩),
      four_points (hE L hL)]
  obtain ⟨B, hBU, G, hGE, hsize, hkeep⟩ := sample U E x s (by
    intro L hL
    obtain ⟨hp, hpL⟩ := hx L hL
    refine ⟨Finset.mem_filter.mpr ⟨hWV hp, hpq _ hp⟩, ?_, ?_, ?_⟩
    · intro h
      rcases Finset.mem_union.mp h with ht | hb
      · exact (Finset.mem_erase.mp ht).1 rfl
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 rfl
    · intro a ha
      rcases Finset.mem_union.mp ha with ht | hb
      · obtain ⟨haV, haL⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp ht).2
        exact Finset.mem_filter.mpr ⟨haV, fun i h => (Finset.mem_filter.mp hL).2.2 i (h ▸ haL)⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hai, hi'⟩ := Finset.mem_erase.mp hi
        obtain ⟨haV, haR⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hi').2
        refine Finset.mem_filter.mpr ⟨haV, ?_⟩
        intro j haj
        have hij : i ≠ j := fun h => hai (h ▸ haj)
        have he := line_through (hray _ hp i) (left_mem_affineSpan_pair ℝ (q i) (x L))
          (haj ▸ haR : q j ∈ ray (x L) i)
          (OMA.R_Erdos101_erdos_101_R5_H2_R3.quadrangle_pairwise_ne hqnc hij)
        exact hside _ hp i j hij (he ▸ right_mem_affineSpan_pair ℝ _ _)
    · have hu : (Finset.univ.biUnion (pair (x L))).card ≤ 8 := by
        apply Finset.card_biUnion_le.trans
        simp [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
          hpair _ hp i)]
      exact (Finset.card_union_le ..).trans (by have ht := htr L hL; omega))
  have hBV : B ⊆ V := hBU.trans (Finset.filter_subset _ _)
  have hqB (i : Fin 4) : q i ∉ B := fun h => (Finset.mem_filter.mp (hBU h)).2 i rfl
  let P := G.image x
  have hPW : P ⊆ W := by
    rintro p hp
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
    exact (hx L (hGE hL)).1
  have hPB : Disjoint P B := by
    apply Finset.disjoint_left.mpr
    intro p hp
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
    exact (hkeep L hL).1
  have hbound := hN V B P hVN hnc hBV (hPW.trans hWV) hPB q
    (fun i => ⟨hq i, hqB i, fun h => hpq _ (hPW h) i rfl⟩) hqnc
    (fun i => (Finset.card_image_iff.mp (hbij i)).mono hPW) (by
      intro p hp i
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
      have hpW := (hx L (hGE hL)).1
      apply secant_of_trace (hray _ hpW i) (by decide)
      have he : B.filter (fun a => a ∈ ray (x L) i) = pair (x L) i := by
        ext a
        constructor
        · intro ha
          obtain ⟨haB, haR⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_erase.mpr ⟨fun h => hqB i (h ▸ haB), Finset.mem_erase.mpr
            ⟨fun h => (hkeep L hL).1 (h ▸ haB), Finset.mem_filter.mpr ⟨hBV haB, haR⟩⟩⟩
        · intro ha
          exact Finset.mem_filter.mpr ⟨(hkeep L hL).2 (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)),
            (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).2⟩
      exact he ▸ hpair _ hpW i) G (by
        intro L hL
        obtain ⟨hpW, hpL⟩ := hx L (hGE hL)
        refine ⟨secant_of_trace (hE L (hGE hL)) (by decide) ?_,
          x L, Finset.mem_image_of_mem x hL, hpL⟩
        have he : B.filter (fun a => a ∈ L) = triple L := by
          ext a
          constructor
          · intro ha
            obtain ⟨haB, haL⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_erase.mpr ⟨fun h => (hkeep L hL).1 (h ▸ haB),
              Finset.mem_filter.mpr ⟨hBV haB, haL⟩⟩
          · intro ha
            exact Finset.mem_filter.mpr ⟨(hkeep L hL).2 (Finset.mem_union_left _ ha),
              (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2⟩
        rw [he, htr L (hGE hL)])
  have hs : (E.card : ℝ) ≤ 4096 * G.card := by exact_mod_cast hsize
  nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ δ * (V.card : ℝ) by positivity)]

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2
