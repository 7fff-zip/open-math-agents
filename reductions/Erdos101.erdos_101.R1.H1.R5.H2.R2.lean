import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5

/-!
Each four-point line accounts for at most four incidences with marked points.
After extracting four sets separated in x, the two outer points determine the
line and the inner points lie on their segment. Keeping track of which set
contains the marked point lets a curve found there count toward the target.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (four_lines_finite four_points line_through)

/-- Ordered extraction for a linear four-uniform hypergraph. Partition the ordered
vertices into equally sized consecutive intervals. Each pair in a single interval
spoils at most one edge. With sufficiently many intervals, a positive fraction of
the edges survive. Pigeonhole their four interval indices and the position of a
marked vertex, then restrict that interval to marked vertices. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (α ι : Type) (x : α → ℝ) (S T : Finset α) (E : Finset ι) (e : ι → Finset α),
      M ≤ S.card → Set.InjOn x (S : Set α) → T ⊆ S → δ * (S.card : ℝ)^2 ≤ E.card →
      (∀ l ∈ E, e l ⊆ S ∧ (e l).card = 4 ∧ ∃ p ∈ T, p ∈ e l) →
      (∀ l ∈ E, ∀ m ∈ E, ∀ p ∈ e l, ∀ q ∈ e l,
        p ≠ q → p ∈ e m → q ∈ e m → l = m) →
      ∃ (B : Fin 4 → Finset α) (j : Fin 4) (G : Finset ι),
        (∀ i, B i ⊆ S) ∧ B j ⊆ T ∧
        (∀ i k, i < k → ∀ p ∈ B i, ∀ q ∈ B k, x p < x q) ∧
        G ⊆ E ∧ η * (S.card : ℝ)^2 ≤ G.card ∧
        ∀ l ∈ G, ∀ i, ∃ p ∈ B i, p ∈ e l

/-- A segment incidence problem with two intermediate sets. A positive fraction
of the possible endpoint pairs have a segment meeting both sets. Obtain algebraic
concentration in a prescribed one of the four ordered sets. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (B : Fin 4 → Finset ℝ²), N ≤ n → (∀ i, (B i).card ≤ n) →
      (∀ i k, i < k → ∀ p ∈ B i, ∀ q ∈ B k, p 0 < q 0) →
      Set.InjOn (fun p : ℝ² => p 0) (↑(Finset.univ.biUnion B) : Set ℝ²) →
      NonCollinearFor 5 (↑(Finset.univ.biUnion B) : Set ℝ²) →
      η * (n : ℝ)^2 ≤ (((B 0) ×ˢ (B 3)).filter (fun ad =>
        (∃ b ∈ B 1, b ∈ line[ℝ, ad.1, ad.2]) ∧
        (∃ b ∈ B 2, b ∈ line[ℝ, ad.1, ad.2]))).card →
      ∀ j, ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * n ≤ ((B j).filter fun p => eval (fun i => p i) F = 0).card

lemma marked_lines (S T : Finset ℝ²) (τ : ℝ) (hτ : 0 < τ) (hTS : T ⊆ S)
    (hT : τ * S.card ≤ T.card)
    (hstar : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ E : Finset (AffineSubspace ℝ ℝ²), τ^2 / 4 * (S.card : ℝ)^2 ≤ E.card ∧
      ∀ L ∈ E, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
  let E := (four_lines_finite S).toFinset.filter fun L => ∃ p ∈ T, p ∈ L
  have memE (L) : L ∈ E ↔
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by simp [E]
  have hdeg (p) (hp : p ∈ T) : τ * S.card ≤ ((E.filter fun L => p ∈ L).card : ℝ) := by
    obtain ⟨A, hsize, hA⟩ := hstar p hp
    apply hsize.trans
    exact_mod_cast Finset.card_le_card (show A ⊆ E.filter (fun L => p ∈ L) from by
      intro L hL
      obtain ⟨hon, hrich⟩ := hA L hL
      exact Finset.mem_filter.mpr ⟨(memE L).mpr ⟨hrich, p, hp, hon⟩, hon⟩)
  have hcount : (∑ p ∈ T, (E.filter fun L => p ∈ L).card) ≤ E.card * 4 := by
    calc
      _ = ∑ L ∈ E, (T.filter fun p => p ∈ L).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
      _ ≤ ∑ _L ∈ E, 4 := by
        apply Finset.sum_le_sum
        intro L hL
        rw [← four_points ((memE L).mp hL).1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hTS)
      _ = _ := by simp
  have hreal : (∑ p ∈ T, ((E.filter fun L => p ∈ L).card : ℝ)) ≤ (E.card : ℝ) * 4 := by
    exact_mod_cast hcount
  have hlow := (Finset.sum_le_sum hdeg).trans hreal
  simp only [Finset.sum_const, nsmul_eq_mul] at hlow
  have hmul := mul_le_mul_of_nonneg_right hT (mul_nonneg hτ.le (Nat.cast_nonneg S.card))
  refine ⟨E, ?_, fun L hL => (memE L).mp hL⟩
  nlinarith [hmul]

lemma count_segments (S : Finset ℝ²) (B : Fin 4 → Finset ℝ²)
    (G : Finset (AffineSubspace ℝ ℝ²))
    (hord : ∀ i k, i < k → ∀ p ∈ B i, ∀ q ∈ B k, p 0 < q 0)
    (hrich : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hhit : ∀ L ∈ G, ∀ i, ∃ p ∈ B i, p ∈ L) :
    G.card ≤ (((B 0) ×ˢ (B 3)).filter (fun ad =>
      (∃ b ∈ B 1, b ∈ line[ℝ, ad.1, ad.2]) ∧
      (∃ b ∈ B 2, b ∈ line[ℝ, ad.1, ad.2]))).card := by
  classical
  let pt (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ² :=
    if h : L ∈ G then (hhit L h i).choose else 0
  have hpt (L) (hL : L ∈ G) (i) : pt L i ∈ B i ∧ pt L i ∈ L := by
    simpa only [pt, dif_pos hL] using (hhit L hL i).choose_spec
  have span_eq (L) (hL : L ∈ G) : line[ℝ, pt L 0, pt L 3] = L := by
    apply line_through (hrich L hL) (hpt L hL 0).2 (hpt L hL 3).2
    have hlt := hord 0 3 (by decide) _ (hpt L hL 0).1 _ (hpt L hL 3).1
    exact fun heq => hlt.ne (congrArg (fun p : ℝ² => p 0) heq)
  apply Finset.card_le_card_of_injOn (fun L => (pt L 0, pt L 3))
  · intro L hL
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(hpt L hL 0).1, (hpt L hL 3).1⟩, ?_⟩
    dsimp only
    rw [span_eq L hL]
    exact ⟨⟨pt L 1, hpt L hL 1⟩, ⟨pt L 2, hpt L hL 2⟩⟩
  · intro L hL M hM heq
    exact (span_eq L hL).symm.trans ((congrArg
      (fun ad : ℝ² × ℝ² => line[ℝ, ad.1, ad.2]) heq).trans (span_eq M hM))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5.H2 := by
  intro extract capture τ hτ
  obtain ⟨η, hη, M, hsplit⟩ := extract (τ^2 / 4) (by positivity)
  obtain ⟨d, c, hc, N, hcap⟩ := capture η hη
  refine ⟨max 2 d, 1, le_max_left _ _, le_rfl, c, hc, max M N, ?_⟩
  intro S T hsize hTS hx hnc hT hstar
  obtain ⟨E, hEcard, hE⟩ := marked_lines S T τ hτ hTS hT hstar
  let e (L : AffineSubspace ℝ ℝ²) := S.filter fun p => p ∈ L
  obtain ⟨B, j, G, hBS, hj, hord, hGE, hG, hhit⟩ :=
    hsplit ℝ² (AffineSubspace ℝ ℝ²) (fun p => p 0) S T E e (le_of_max_le_left hsize)
      (fun p hp q hq heq => hx p hp q hq heq) hTS hEcard (by
        intro L hL
        obtain ⟨hl, p, hp, hon⟩ := hE L hL
        exact ⟨Finset.filter_subset _ _, four_points hl, p, hp,
          Finset.mem_filter.mpr ⟨hTS hp, hon⟩⟩) (by
        intro L hL K hK p hp q hq hpq hpK hqK
        exact (line_through (hE L hL).1 (Finset.mem_filter.mp hp).2
          (Finset.mem_filter.mp hq).2 hpq).symm.trans
          (line_through (hE K hK).1 (Finset.mem_filter.mp hpK).2
            (Finset.mem_filter.mp hqK).2 hpq))
  have hsub : Finset.univ.biUnion B ⊆ S := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact hBS i hi
  have hseg := count_segments S B G hord (fun L hL => (hE L (hGE hL)).1) (by
    intro L hL i
    obtain ⟨p, hp, he⟩ := hhit L hL i
    exact ⟨p, hp, (Finset.mem_filter.mp he).2⟩)
  obtain ⟨F, hF, hdeg, hmany⟩ :=
    hcap S.card B (le_of_max_le_right hsize) (fun i => Finset.card_le_card (hBS i))
      hord (fun p hp q hq heq => hx p (hsub hp) q (hsub hq) heq)
      (hnc.subset (Finset.coe_subset.mpr hsub)) (hG.trans (by exact_mod_cast hseg)) j
  refine Or.inr (Or.inr ⟨{F}, Finset.singleton_nonempty _, by simp, ?_, hmany.trans ?_⟩)
  · intro f hf
    rcases Finset.mem_singleton.mp hf with rfl
    exact ⟨hF, hdeg.trans (le_max_right _ _)⟩
  · exact_mod_cast Finset.card_le_card (by
      intro p hp
      obtain ⟨hb, hz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hj hb, F, Finset.mem_singleton_self _, hz⟩)

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R2
