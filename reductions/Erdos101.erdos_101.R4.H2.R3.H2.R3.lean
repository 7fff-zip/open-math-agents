import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3

/-! Shared vertical cuts and the cost of blocking a dense bipartite drawing twice. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Three common cuts in a dense ordered relation. Partition the ordered keys into
consecutive blocks, making heavy atoms singleton blocks and keeping the remaining
blocks small. Strict order excludes a repeated singleton block. Each other repeated
block costs at most its squared size for each of the three adjacent projections.
Pigeonholing the surviving block patterns gives the cuts. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α : Type) (V : Finset α) (x : α → ℝ) (Q : Finset (α × α × α × α)),
      N ≤ V.card → ε * (V.card : ℝ) ^ 2 ≤ Q.card →
      (∀ q ∈ Q, q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V ∧
        x q.1 < x q.2.1 ∧ x q.2.1 < x q.2.2.1 ∧ x q.2.2.1 < x q.2.2.2) →
      Set.InjOn (fun q : α × α × α × α => (q.1, q.2.1)) (Q : Set _) →
      Set.InjOn (fun q : α × α × α × α => (q.2.1, q.2.2.1)) (Q : Set _) →
      Set.InjOn (fun q : α × α × α × α => (q.2.2.1, q.2.2.2)) (Q : Set _) →
      ∃ s t u : ℝ, ∃ F ⊆ Q, δ * (V.card : ℝ) ^ 2 ≤ F.card ∧
        ∀ q ∈ F, x q.1 < s ∧ s < x q.2.1 ∧ x q.2.1 < t ∧
          t < x q.2.2.1 ∧ x q.2.2.1 < u ∧ u < x q.2.2.2

/-- A dense bipartite straight-line drawing needs superlinearly many blockers to
hit every edge in each of two prescribed intermediate strips, when the vertices
and blockers together contain no five collinear points. -/
def H2 : Prop :=
  ∀ δ K : ℝ, 0 < δ → 0 < K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ (A D B : Finset ℝ²) (E : Finset (ℝ² × ℝ²)) (s t u : ℝ),
      A.card ≤ m → D.card ≤ m → E ⊆ A ×ˢ D →
      δ * (m : ℝ) ^ 2 ≤ E.card →
      NonCollinearFor 5 ((A ∪ D ∪ B : Finset ℝ²) : Set ℝ²) →
      (∀ a ∈ A, a 0 < s) → (∀ d ∈ D, u < d 0) →
      (∀ e ∈ E, ∃ b ∈ B, ∃ c ∈ B,
        s < b 0 ∧ b 0 < t ∧ t < c 0 ∧ c 0 < u ∧
        b ∈ line[ℝ, e.1, e.2] ∧ c ∈ line[ℝ, e.1, e.2]) →
      K * (m : ℝ) < B.card

lemma interior_on_chord {a b c d : ℝ²} (hab : a 0 < b 0)
    (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (hb : b ∈ line[ℝ, a, c]) (hc : c ∈ line[ℝ, b, d]) :
    b ∈ line[ℝ, a, d] ∧ c ∈ line[ℝ, a, d] := by
  have hne : b ≠ c := fun h => hbc.ne (congrArg (fun p : ℝ² => p 0) h)
  have houter : a ≠ d := fun h =>
    ((hab.trans hbc).trans hcd).ne (congrArg (fun p : ℝ² => p 0) h)
  have hleft : line[ℝ, b, c] = line[ℝ, a, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hb (right_mem_affineSpan_pair ..) hne
  have hright : line[ℝ, b, c] = line[ℝ, b, d] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hc hne
  have ha : a ∈ line[ℝ, b, c] := hleft.symm ▸ left_mem_affineSpan_pair ℝ a c
  have hd : d ∈ line[ℝ, b, c] := hright.symm ▸ right_mem_affineSpan_pair ℝ b d
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne ha hd houter]
  exact ⟨left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3.H2 := by
  intro cuts blockers ε hε
  obtain ⟨δ, hδ, N, extract⟩ := cuts ε hε
  obtain ⟨M, cost⟩ := blockers δ (1 / δ) hδ (by positivity)
  refine ⟨max N (⌈(M : ℝ) / δ⌉₊ + 1), ?_⟩
  intro V W0 W1 W2 W3 hN hnc h0 h1 h2 h3 _ _ _ _ _ _ Q hQ unique
  by_contra! dense
  obtain ⟨s, t, u, F, hF, many, sep⟩ :=
    extract ℝ² V (fun p => p 0) Q ((le_max_left ..).trans hN) dense
      (fun q hq => by
        obtain ⟨a, b, c, d, ab, bc, cd, _⟩ := hQ q hq
        exact ⟨h0 a, h1 b, h2 c, h3 d, ab, bc, cd⟩)
      (fun q hq r hr eq => unique q hq r hr
        (Or.inl (Prod.mk.inj eq)))
      (fun q hq r hr eq => unique q hq r hr
        (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj eq))))))
      (fun q hq r hr eq => unique q hq r hr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.mk.inj eq)))))))
  let A := W0.filter (fun p => p 0 < s)
  let D := W3.filter (fun p => u < p 0)
  let B := W1 ∪ W2
  let E := F.image (fun q => (q.1, q.2.2.2))
  have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.2)) (F : Set _) := by
    intro q hq r hr eq
    exact unique q (hF hq) r (hF hr)
      (Or.inr (Or.inr (Or.inl (Prod.mk.inj eq))))
  have hE : E.card = F.card := Finset.card_image_of_injOn hinj
  have edges : E ⊆ A ×ˢ D := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, _, d, _⟩ := hQ q (hF hq)
    obtain ⟨hs, _, _, _, _, hu⟩ := sep q hq
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨a, hs⟩,
      Finset.mem_filter.mpr ⟨d, hu⟩⟩
  have hAV : A ⊆ V := (Finset.filter_subset ..).trans h0
  have hDV : D ⊆ V := (Finset.filter_subset ..).trans h3
  have hBV : B ⊆ V := Finset.union_subset h1 h2
  let m := max A.card D.card
  have hmV : m ≤ V.card := max_le (Finset.card_le_card hAV) (Finset.card_le_card hDV)
  have hcap : E.card ≤ m * V.card := calc
    E.card ≤ (A ×ˢ D).card := Finset.card_le_card edges
    _ = A.card * D.card := Finset.card_product ..
    _ ≤ m * V.card := Nat.mul_le_mul (le_max_left ..) (Finset.card_le_card hDV)
  have hn : ⌈(M : ℝ) / δ⌉₊ + 1 ≤ V.card := (le_max_right ..).trans hN
  have hnpos : 0 < (V.card : ℝ) := by exact_mod_cast (show 0 < V.card by omega)
  have lower : δ * (V.card : ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ hnpos
    calc
      δ * V.card * V.card = δ * (V.card : ℝ) ^ 2 := by ring
      _ ≤ E.card := hE.symm ▸ many
      _ ≤ (m : ℝ) * V.card := by exact_mod_cast hcap
  have hM : M ≤ m := by
    have hlarge : (M : ℝ) / δ ≤ V.card :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(M : ℝ) / δ⌉₊ ≤ V.card by omega))
    exact_mod_cast ((div_le_iff₀ hδ).mp hlarge).trans (mul_comm δ (V.card : ℝ) ▸ lower)
  have hdense : δ * (m : ℝ) ^ 2 ≤ E.card := by
    rw [hE]
    have hm : (m : ℝ) ≤ V.card := by exact_mod_cast hmV
    exact (mul_le_mul_of_nonneg_left (by gcongr) hδ.le).trans many
  have hcost := cost m hM A D B E s t u (le_max_left ..) (le_max_right ..) edges hdense
    (NonCollinearFor.subset (Finset.coe_subset.mpr
      (Finset.union_subset (Finset.union_subset hAV hDV) hBV)) hnc)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have hit : ∀ e ∈ E, ∃ b ∈ B, ∃ c ∈ B,
      s < b 0 ∧ b 0 < t ∧ t < c 0 ∧ c 0 < u ∧
      b ∈ line[ℝ, e.1, e.2] ∧ c ∈ line[ℝ, e.1, e.2] := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, b, c, _, ab, bc, cd, _, ⟨i, _, _, hi⟩, ⟨j, _, _, hj⟩, _⟩ := hQ q (hF hq)
    obtain ⟨_, sb, bt, tc, cu, _⟩ := sep q hq
    exact ⟨_, Finset.mem_union_left _ b, _, Finset.mem_union_right _ c, sb, bt, tc, cu,
      interior_on_chord ab bc cd
        (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨i, hi.symm⟩)
        (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨j, hj.symm⟩)⟩
  have small : (B.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hBV
  have impossible := (hcost hit).trans_le small
  rw [one_div_mul_eq_div, div_lt_iff₀ hδ] at impossible
  linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3
