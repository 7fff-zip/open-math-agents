import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4

/-!
Four ordered strips turn a transversal line into an edge between its outer
points. Its two inner points give two proper edge colorings, since an outer
point and an inner point together determine the line. A rectangle that is
rainbow in both colorings therefore gives a configuration of twelve distinct
points. The geometric sparsity hypothesis concerns only such configurations.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points four_lines_finite line_through)

/-- Localize a dense family of four-point lines to four ordered strips.
One can order the points by a generic projection and partition the order into
equal-sized blocks. A line missing four distinct blocks uses a pair in a single
block, and each such pair pays for at most one line. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      δ * (V.card : ℝ) ^ 2 ≤ F.card →
      ∃ S : Fin 4 → Finset ℝ², ∃ f : ℝ² →ₗ[ℝ] ℝ,
        (∀ i, S i ⊆ V) ∧
        (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, f x < f y) ∧
        ∃ G ⊆ F, ε * (V.card : ℝ) ^ 2 ≤ G.card ∧
          ∃ p : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²,
            ∀ L ∈ G, ∀ i, p i L ∈ S i ∧ p i L ∈ L

/-- A dense bipartite graph with two proper edge colorings contains quartically
many ordered rectangles that are rainbow in each coloring. Cauchy-Schwarz counts
all rectangles. Fixing three vertices leaves at most one fourth vertex for each
specified collision of opposite colors. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ A D : Finset ℝ², A.card ≤ n → D.card ≤ n →
    ∀ E ⊆ A ×ˢ D, ε * (n : ℝ) ^ 2 ≤ E.card →
    ∀ b c : ℝ² × ℝ² → ℝ²,
      (∀ e ∈ E, ∀ g ∈ E, (e.1 = g.1 ∨ e.2 = g.2) →
        (b e = b g ∨ c e = c g) → e = g) →
      ∃ Q : Finset ((Fin 2 → ℝ²) × (Fin 2 → ℝ²)),
        η * (n : ℝ) ^ 4 ≤ Q.card ∧ ∀ t ∈ Q,
          Function.Injective t.1 ∧ Function.Injective t.2 ∧
          (∀ i j, (t.1 i, t.2 j) ∈ E) ∧
          Function.Injective (fun ij : Fin 2 × Fin 2 => b (t.1 ij.1, t.2 ij.2)) ∧
          Function.Injective (fun ij : Fin 2 × Fin 2 => c (t.1 ij.1, t.2 ij.2))

/-- Count configurations of twelve distinct points in four ordered strips.
Two points in each outer strip determine four connecting lines. Each of these
must pass through its own witness in each of the two inner strips. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V : Finset ℝ², N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) →
    ∀ S : Fin 4 → Finset ℝ², ∀ f : ℝ² →ₗ[ℝ] ℝ, (∀ i, S i ⊆ V) →
    (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, f x < f y) →
    ∀ Q : Finset ((Fin 2 → ℝ²) × (Fin 2 → ℝ²)),
      (∀ t ∈ Q, Function.Injective t.1 ∧ Function.Injective t.2 ∧
        (∀ i, t.1 i ∈ S 0 ∧ t.2 i ∈ S 3) ∧
        ∃ b c : Fin 2 × Fin 2 → ℝ², Function.Injective b ∧ Function.Injective c ∧
          ∀ ij, b ij ∈ S 1 ∧ c ij ∈ S 2 ∧
            b ij ∈ line[ℝ, t.1 ij.1, t.2 ij.2] ∧ c ij ∈ line[ℝ, t.1 ij.1, t.2 ij.2]) →
      (Q.card : ℝ) < η * (V.card : ℝ) ^ 4

-- Incidence count from the sibling affine-normalization reduction.
lemma quad_lines_of_linear_deg {V W : Finset ℝ²} {η : ℝ} (hη : 0 < η)
    (hWV : W ⊆ V) (hW_sz : η * (V.card : ℝ) ≤ W.card)
    (hdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (η ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ ((four_lines_finite V).toFinset).card := by
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite V).toFinset
  have hdouble : (∑ p ∈ W, (L4.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := W) (t := L4) (r := fun p L => p ∈ L)
  have hlower : (W.card : ℝ) * (η * (V.card : ℝ)) ≤
      ∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ) := by
    calc
      (W.card : ℝ) * (η * (V.card : ℝ)) = ∑ _p ∈ W, (η * (V.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨A, hA_sz, hA⟩ := hdeg p hp
        have hsub : A ⊆ L4.filter (fun L => p ∈ L) := by
          intro L hL
          exact Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (hA L hL).2, (hA L hL).1⟩
        exact hA_sz.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hupper : ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card ≤ 4 * L4.card := by
    calc
      ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card ≤ ∑ _L ∈ L4, 4 := by
        refine Finset.sum_le_sum fun L hL => ?_
        have hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
          (Set.Finite.mem_toFinset _).mp hL
        have hsub : W.filter (fun p => p ∈ L) ⊆ V.filter (fun p => p ∈ L) :=
          Finset.filter_subset_filter _ hWV
        exact (Finset.card_le_card hsub).trans (four_points hL4).le
      _ = 4 * L4.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble_r : (∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ)) =
      ∑ L ∈ L4, ((W.filter (fun p => p ∈ L)).card : ℝ) := by
    exact_mod_cast hdouble
  have hupper_r : (∑ L ∈ L4, ((W.filter (fun p => p ∈ L)).card : ℝ)) ≤ 4 * (L4.card : ℝ) := by
    exact_mod_cast hupper
  have hsq : η ^ 2 * (V.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (η * (V.card : ℝ)) := by
    have hnonneg : 0 ≤ η * (V.card : ℝ) := by positivity
    calc
      η ^ 2 * (V.card : ℝ) ^ 2 = (η * (V.card : ℝ)) * (η * (V.card : ℝ)) := by ring
      _ ≤ (W.card : ℝ) * (η * (V.card : ℝ)) := mul_le_mul_of_nonneg_right hW_sz hnonneg
  linarith

/-- Any two different strips recover the line from its two marked points. -/
lemma recover_line {G : Finset (AffineSubspace ℝ ℝ²)} {V : Finset ℝ²}
    {p : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²} {S : Fin 4 → Finset ℝ²}
    {f : ℝ² →ₗ[ℝ] ℝ}
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hs : ∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, f x < f y)
    (hp : ∀ L ∈ G, ∀ i, p i L ∈ S i ∧ p i L ∈ L)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ G) {i j : Fin 4} (hij : i < j) :
    line[ℝ, p i L, p j L] = L := by
  apply line_through (hG L hL) (hp L hL i).2 (hp L hL j).2
  exact fun he => (hs i j hij _ (hp L hL i).1 _ (hp L hL j).1).ne (congrArg f he)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R5_H2_R4.H2 := by
  intro strips rectangles sparse c hc
  obtain ⟨ε, hε, N₁, hstrips⟩ := strips (c ^ 2 / 4) (by positivity)
  obtain ⟨η, hη, N₂, hrect⟩ := rectangles ε hε
  obtain ⟨N₃, hbound⟩ := sparse η hη
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro V W hN hWV hnc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdeg
  by_contra! hW
  let F := (four_lines_finite V).toFinset
  have hF (L) (hL : L ∈ F) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    (Set.Finite.mem_toFinset _).mp hL
  obtain ⟨S, f, hSV, horder, G, hGF, hsize, p, hp⟩ :=
    hstrips V (by omega) F hF (quad_lines_of_linear_deg hc hWV hW hdeg)
  have recover {L} (hL : L ∈ G) {i j : Fin 4} (hij : i < j) :=
    recover_line (fun l hl => hF l (hGF hl)) horder hp hL hij
  have unique {L M} (hL : L ∈ G) (hM : M ∈ G) {i j : Fin 4} (hij : i < j)
      (hi : p i L = p i M) (hj : p j L = p j M) : L = M := by
    rw [← recover hL hij, hi, hj, recover hM hij]
  let edge := fun L => (p 0 L, p 3 L)
  let E := G.image edge
  let join := fun z : ℝ² × ℝ² => line[ℝ, z.1, z.2]
  have hj {L} (hL : L ∈ G) : join (edge L) = L := recover hL (by decide : (0 : Fin 4) < 3)
  have hcard : E.card = G.card := by
    apply Finset.card_image_of_injOn
    intro L hL M hM he
    exact unique hL hM (by decide : (0 : Fin 4) < 3) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hsub : E ⊆ S 0 ×ˢ S 3 := by
    intro z hz
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨(hp L hL 0).1, (hp L hL 3).1⟩
  let color := fun i (z : ℝ² × ℝ²) => p i (join z)
  have proper : ∀ z ∈ E, ∀ w ∈ E, (z.1 = w.1 ∨ z.2 = w.2) →
      (color 1 z = color 1 w ∨ color 2 z = color 2 w) → z = w := by
    intro z hz w hw houter hinner
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hw
    simp only [color, hj hL, hj hM] at hinner
    change p 0 L = p 0 M ∨ p 3 L = p 3 M at houter
    apply congrArg edge
    rcases houter with h | h <;> rcases hinner with h' | h'
    · exact unique hL hM (by decide : (0 : Fin 4) < 1) h h'
    · exact unique hL hM (by decide : (0 : Fin 4) < 2) h h'
    · exact unique hL hM (by decide : (1 : Fin 4) < 3) h' h
    · exact unique hL hM (by decide : (2 : Fin 4) < 3) h' h
  obtain ⟨Q, hQsize, hQ⟩ := hrect V.card (by omega) (S 0) (S 3)
    (Finset.card_le_card (hSV 0)) (Finset.card_le_card (hSV 3)) E hsub
    (by rwa [hcard]) (color 1) (color 2) proper
  apply (hbound V (by omega) hnc S f hSV horder Q ?_).not_ge hQsize
  intro t ht
  obtain ⟨ha, hd, hall, hb, hc'⟩ := hQ t ht
  refine ⟨ha, hd, fun i => Finset.mem_product.mp (hsub (hall i i)), _, _, hb, hc', ?_⟩
  intro ij
  have hz := hall ij.1 ij.2
  have marks {z} (hz : z ∈ E) (i : Fin 4) : color i z ∈ S i ∧ color i z ∈ join z := by
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hz
    simpa only [color, hj hL] using hp L hL i
  exact ⟨(marks hz 1).1, (marks hz 2).1, (marks hz 1).2, (marks hz 2).2⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2
