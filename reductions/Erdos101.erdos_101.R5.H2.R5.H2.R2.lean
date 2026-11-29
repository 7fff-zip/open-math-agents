import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5

/-! A reduction to counting endpoint pairs whose open segment meets two prescribed
intermediate sets, with disjoint focal configurations at the marked layer. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5 (four_lines_finite four_points)

/-- Pack disjoint seven-point sets around marked points. Besides the mark, each
set contains the two companions on each of its three focal lines. To see the
packing constant, each nonfocal point belongs to at most nine candidate sets
(three marks per ray from each focus). A greedy selection therefore removes
at most 63 candidates per choice, including the choice itself. -/
def H1 : Prop :=
  ∀ (V B : Finset ℝ²) (u v w : ℝ²), B ⊆ V → u ∈ V → v ∈ V → w ∈ V →
    ¬ Collinear ℝ ({u, v, w} : Set ℝ²) →
    (∀ p ∈ B, p ∉ line[ℝ, u, v] ∧ p ∉ line[ℝ, v, w] ∧ p ∉ line[ℝ, w, u] ∧
      line[ℝ, u, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, v, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, w, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∃ S ⊆ B, B.card ≤ 63 * S.card ∧
      ∃ e : (↥S × Option (Fin 3 × Bool)) ↪ ℝ²,
        (∀ a, e a ∈ V ∧ e a ∉ ({u, v, w} : Set ℝ²)) ∧
        (∀ p : S, e (p, none) = ↑p) ∧
        ∀ (p : S) (i : Fin 3) (b : Bool),
          e (p, some (i, b)) ∈ line[ℝ, ![u, v, w] i, (p : ℝ²)]

/-- Select four strictly ordered blocks, one marked, traversed by a positive
fraction of all rich lines. Sort along a generic linear projection and cut
into m balanced blocks. A line with a repeated block uses an internal pair,
so these lines cost at most the sum of the binomial block sizes. Pigeonhole
the four remaining block indices and the position of a marked point. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ (V S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N ≤ V.card →
      S ⊆ V → δ * (V.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∃ p ∈ S, p ∈ L) →
      ∃ (t : ℝ) (X : Fin 4 → Finset ℝ²) (k : Fin 4),
        (∀ i, X i ⊆ V) ∧ X k ⊆ S ∧
        (∀ i j, i < j → ∀ p ∈ X i, ∀ r ∈ X j, p 0 + t * p 1 < r 0 + t * r 1) ∧
        ∃ F ⊆ A, κ * (V.card : ℝ) ^ 2 ≤ F.card ∧
          ∀ L ∈ F, ∀ i, ∃ p ∈ X i, p ∈ L

/-- Geometric residual. Count common transversals to four ordered point sets.
In the marked set each point has six distinct companions on the three lines
to fixed foci, and the entire collection of marked points and companions is
embedded without repetition. -/
def H3 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ (V : Finset ℝ²) (X : Fin 4 → Finset ℝ²)
    (k : Fin 4) (t : ℝ) (u v w : ℝ²), N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) → u ∈ V → v ∈ V → w ∈ V →
    ¬ Collinear ℝ ({u, v, w} : Set ℝ²) →
    (∀ i, X i ⊆ V) →
    (∀ i j, i < j → ∀ p ∈ X i, ∀ r ∈ X j, p 0 + t * p 1 < r 0 + t * r 1) →
    ∀ e : (↥(X k) × Option (Fin 3 × Bool)) ↪ ℝ²,
      (∀ a, e a ∈ V ∧ e a ∉ ({u, v, w} : Set ℝ²)) →
      (∀ p : X k, e (p, none) = ↑p) →
      (∀ (p : X k) (i : Fin 3) (b : Bool),
        e (p, some (i, b)) ∈ line[ℝ, ![u, v, w] i, (p : ℝ²)]) →
      ((((X 0) ×ˢ (X 3)).filter (fun z => ∃ a b : ℝ,
        0 < a ∧ a < b ∧ b < 1 ∧ AffineMap.lineMap z.1 z.2 a ∈ X 1 ∧
          AffineMap.lineMap z.1 z.2 b ∈ X 2)).card : ℝ) < κ * (V.card : ℝ) ^ 2

lemma marked_line_count (V S : Finset ℝ²) (D : ℕ) (hSV : S ⊆ V)
    (hD : ∀ p ∈ S, D ≤ ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), S.card * D ≤ 4 * A.card ∧
      ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∃ p ∈ S, p ∈ L := by
  let A := (four_lines_finite V).toFinset.filter (fun L => ∃ p ∈ S, p ∈ L)
  have hA (L) (hL : L ∈ A) := Finset.mem_filter.mp hL
  refine ⟨A, ?_, fun L hL => ⟨(four_lines_finite V).mem_toFinset.mp (hA L hL).1, (hA L hL).2⟩⟩
  have pencil (p) (hp : p ∈ S) :
      A.filter (fun L => p ∈ L) = (four_lines_finite V).toFinset.filter (fun L => p ∈ L) := by
    ext L
    simp only [A, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p, hp, h.2⟩, h.2⟩⟩
  calc
    S.card * D = ∑ _p ∈ S, D := by simp
    _ ≤ ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := Finset.sum_le_sum fun p hp => by
      rw [pencil p hp]
      exact hD p hp
    _ = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _L ∈ A, 4 := Finset.sum_le_sum fun L hL => by
      calc
        _ ≤ (V.filter (fun p => p ∈ L)).card := Finset.card_le_card (Finset.filter_subset_filter _ hSV)
        _ = 4 := four_points ((four_lines_finite V).mem_toFinset.mp (hA L hL).1)
    _ = 4 * A.card := by simp [mul_comm]

/-- Every transversal is determined by its outer pair, and the two interior
parameters are strictly ordered since the projection increases on the line. -/
lemma outer_pair_bound (V : Finset ℝ²) (X : Fin 4 → Finset ℝ²) (t : ℝ)
    (horder : ∀ i j, i < j → ∀ p ∈ X i, ∀ r ∈ X j, p 0 + t * p 1 < r 0 + t * r 1)
    (F : Finset (AffineSubspace ℝ ℝ²)) (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hmeet : ∀ L ∈ F, ∀ i, ∃ p ∈ X i, p ∈ L) :
    F.card ≤ (((X 0) ×ˢ (X 3)).filter (fun z => ∃ a b : ℝ,
      0 < a ∧ a < b ∧ b < 1 ∧ AffineMap.lineMap z.1 z.2 a ∈ X 1 ∧
        AffineMap.lineMap z.1 z.2 b ∈ X 2)).card := by
  apply le_trans _ (Finset.card_image_le (f := fun z : ℝ² × ℝ² => line[ℝ, z.1, z.2]))
  apply Finset.card_le_card
  intro L hL
  obtain ⟨p, hp, hpL⟩ := hmeet L hL 0
  obtain ⟨q, hq, hqL⟩ := hmeet L hL 1
  obtain ⟨r, hr, hrL⟩ := hmeet L hL 2
  obtain ⟨s, hs, hsL⟩ := hmeet L hL 3
  let proj (x : ℝ²) := x 0 + t * x 1
  have hpq : proj p < proj q := horder 0 1 (by decide) p hp q hq
  have hqr : proj q < proj r := horder 1 2 (by decide) q hq r hr
  have hrs : proj r < proj s := horder 2 3 (by decide) r hr s hs
  have hps := hpq.trans (hqr.trans hrs)
  have hline := OMA.R_Erdos101_erdos_101_R5.line_through (hF L hL) hpL hsL
    (fun h => hps.ne (congrArg proj h))
  rw [← hline] at hqL hrL
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hqL
  obtain ⟨b, hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrL
  have project (c : ℝ) :
      proj (AffineMap.lineMap p s c) = proj p + c * (proj s - proj p) := by
    simp only [proj, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have heqa := project a
  have heqb := project b
  rw [ha] at heqa
  rw [hb] at heqb
  have hpos : 0 < proj s - proj p := sub_pos.mpr hps
  have param : StrictMono (fun c : ℝ => proj p + c * (proj s - proj p)) :=
    fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right h hpos) _
  have h0 : 0 < a := param.lt_iff_lt.mp (by simpa only [zero_mul, add_zero, ← heqa] using hpq)
  have hab : a < b := param.lt_iff_lt.mp (by simpa only [← heqa, ← heqb] using hqr)
  have h1 : b < 1 := param.lt_iff_lt.mp (by
    change proj p + b * (proj s - proj p) < proj p + 1 * (proj s - proj p)
    linarith only [heqb, hrs])
  exact Finset.mem_image.mpr
    ⟨(p, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hs⟩,
      a, b, h0, hab, h1, ha ▸ hq, hb ▸ hr⟩, hline⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R5_H2_R5.H2 := by
  intro pack blocks sparse η c hη hc
  let δ := c * η / 252
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨κ, hκ, N₁, select⟩ := blocks δ hδ
  obtain ⟨N₂, bound⟩ := sparse κ hκ
  refine ⟨max N₁ N₂, ?_⟩
  intro V W B D hN hWV hBW h5 u v w hu hv hw htri hweb _ _ _ _ _ _ _ _ _ _ hB hD _ hdeg
  obtain ⟨S, hSB, hmass, e, heV, he0, heray⟩ :=
    pack V B u v w (hBW.trans hWV) hu hv hw htri (fun p hp => hweb p (hBW hp))
  have hSV := hSB.trans (hBW.trans hWV)
  obtain ⟨A, hcount, hA⟩ := marked_line_count V S D hSV (fun p hp => (hdeg p (hSB hp)).1)
  have hmassR : (B.card : ℝ) ≤ 63 * S.card := by exact_mod_cast hmass
  have hcountR : (S.card : ℝ) * D ≤ 4 * A.card := by exact_mod_cast hcount
  have hprod := mul_le_mul (hB.trans hmassR) hD
    (mul_nonneg hη.le (Nat.cast_nonneg _)) (by positivity : (0 : ℝ) ≤ 63 * S.card)
  have hdense : δ * (V.card : ℝ) ^ 2 ≤ A.card := by
    dsimp [δ]
    linarith only [hprod, hcountR]
  obtain ⟨t, X, k, hXV, hk, horder, F, hFA, hF, hmeet⟩ :=
    select V S A ((le_max_left _ _).trans hN) hSV hdense hA
  let incl : ↥(X k) ↪ ↥S :=
    ⟨fun p => ⟨p.val, hk p.property⟩, fun _ _ h => Subtype.ext (congrArg (fun z : S => (z : ℝ²)) h)⟩
  let restrict := (incl.prodMap (Function.Embedding.refl (Option (Fin 3 × Bool)))).trans e
  have hlt := bound V X k t u v w ((le_max_right _ _).trans hN) h5 hu hv hw htri hXV horder
    restrict (fun a => heV _) (fun p => he0 (incl p)) (fun p i b => heray (incl p) i b)
  have hpairs := outer_pair_bound V X t horder F (fun L hL => (hA L (hFA hL)).1) hmeet
  exact (hlt.not_ge (hF.trans (Nat.cast_le.mpr hpairs))).elim

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2
