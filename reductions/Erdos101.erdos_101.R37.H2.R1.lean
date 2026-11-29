import OMAReductions.R_Erdos101_erdos_101_R37

-- Reduction Erdos101.erdos_101.R37.H2.R1 of step Erdos101.erdos_101.R37.H2

/-!
# `Θ ≤ 1 / 12` Steiner Cutoff, Exact Induced 4-Hypergraph Transfer, and `(2, 2)` Core Bipartition (`R37.H2.R1`)

Target `OMA.R_Erdos101_erdos_101_R37.H2` asks to rule out, for every `Θ > 0`, arbitrarily large
five-free planar configurations `S ⊆ ℝ²` that are simultaneously deletion-robust at density
`Θ - δ` and hereditary-bounded at density `Θ + δ` on subsets of size `≥ M`.

We prove unconditionally:
1. **Steiner pair-packing cutoff (`1 / 12 < Θ` settled unconditionally)**: the finite family `B` of
   four-point lines of `S` satisfies `12 * B.card ≤ S.card * (S.card - 1) < S.card ^ 2` for
   `1 ≤ S.card`, while deletion robustness against `C = ∅` gives `(Θ - δ) * |S|² ≤ |B|`. Choosing
   `δ = (Θ - 1 / 12) / 2` settles `R37.H2` unconditionally whenever `1 / 12 < Θ`.
2. **Exact induced four-uniform hypergraph identity (`subset_four_lines_ncard_eq`)**: because `S`
   has no five collinear points (`line_card_le_four`), passing to *any* subset `C ⊆ S` creates zero
   emergent four-point lines: `linesWithPointsFor 4 C` has cardinality equal to
   `(B.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ C)).card`, and deleting any `K ⊆ S` (`C = S \ K`)
   destroys *exact* hitting count `(B.filter (fun L => ∃ p ∈ K, p ∈ L)).card`.
3. **Balanced `(2, 2)` core bipartition (`H1`) + chord-matching bounds + Bézout cubic exclusion**:
   in the remaining regime `0 < Θ ≤ 1 / 12`, `H1` extracts disjoint parts `SL, SR ⊆ S` and a
   `(2, 2)` sub-family `B' ⊆ B` of density `≥ (3 / 16)(Θ - δ) |S|²` and minimum degree
   `≥ (3 / 16)(Θ - δ) |S|` on `SL ∪ SR`, satisfying left/right chord packing
   `2 |B'| ≤ |SL|(|SL| - 1)`, `2 |B'| ≤ |SR|(|SR| - 1)`, cross-pair bound `4 |B'| ≤ |SL| * |SR|`,
   macroscopic hereditary-bounded parts `M ≤ |SL|, |SR|`, and real algebraic cubic curve exclusion
   (`deg P ≤ 3 → ≤ 3` lines of `B`).
-/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Quantitative `(2, 2)` bipartition and minimum-degree pruning (`3 * η / 16`) on any dense
four-uniform line hypergraph `(S, B)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
    0 < η →
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
    ∃ (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
      (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) ∧
      (∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))

/-- Core: in the non-trivial Steiner regime `0 < Θ ≤ 1 / 12`, there are no arbitrarily large
five-free configurations equipped with exact induced/hitting hypergraph bounds at level `Θ ± δ`,
a minimum-degree `(2, 2)` chord-matched sub-hypergraph `(SL, SR, B')` with macroscopic
hereditary-bounded parts, and Bézout cubic curve exclusion. -/
def H2 : Prop :=
  ∀ Θ : ℝ, 0 < Θ → Θ ≤ 1 / 12 → ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ Θ ∧ ∀ M : ℕ, ∃ N : ℕ,
    ∀ (S SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      (Θ - δ) * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ (Θ + δ) * (S.card : ℝ) ^ 2 →
      (∀ p ∈ S,
        (Θ - δ) * (2 * (S.card : ℝ) - 1) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
      (∀ K : Finset ℝ², K ⊆ S →
        (Θ - δ) * ((S.card : ℝ) ^ 2 - ((S \ K).card : ℝ) ^ 2) ≤
          ((B.filter (fun L => ∃ p ∈ K, p ∈ L)).card : ℝ)) →
      (∀ C : Finset ℝ², C ⊆ S → M ≤ C.card →
        ((B.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ C)).card : ℝ) ≤ (Θ + δ) * (C.card : ℝ) ^ 2) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      M ≤ SL.card → M ≤ SR.card →
      (3 * (Θ - δ) / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (3 * (Θ - δ) / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      False

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- No affine line `line[ℝ, a, b]` contains five or more points of a `NonCollinearFor 5` set `S`. -/
lemma line_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlt
  obtain ⟨G, hGSf, hG5⟩ :=
    Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  have hGS : G ⊆ S := fun p hp => (Finset.mem_filter.mp (hGSf hp)).1
  have hGL : ∀ p ∈ G, p ∈ line[ℝ, a, b] := fun p hp => (Finset.mem_filter.mp (hGSf hp)).2
  have h1lt : 1 < G.card := by omega
  obtain ⟨u, huG, v, hvG, huv⟩ := Finset.one_lt_card.mp h1lt
  have hL_eq : line[ℝ, u, v] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (hGL u huG) (hGL v hvG) huv
  have hcol : Collinear ℝ (G : Set ℝ²) := by
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr huG)]
    refine ⟨v - u, fun p hpG => ?_⟩
    have hp_uv : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hGL p hpG
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_uv
    exact ⟨t, by simp [AffineMap.lineMap_apply]⟩
  have hncG : (G : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset, hG5]
  exact hnc (G : Set ℝ²) (Finset.coe_subset.mpr hGS) G.finite_toSet hncG hcol

/-- Exact induced four-uniform hypergraph identity: under `NonCollinearFor 5 S`, every subset
`C ⊆ S` has `linesWithPointsFor 4 C` given *exactly* by the lines of `B` whose `S`-points lie in `C`. -/
lemma subset_four_lines_ncard_eq {S C : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (hB : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hCS : C ⊆ S) :
    (linesWithPointsFor 4 (C : Set ℝ²)).ncard =
      (B.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ C)).card := by
  have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² => ∀ p ∈ S, p ∈ L → p ∈ C)),
      (linesWithPointsFor 4 (C : Set ℝ²)).ncard =
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B).card := by
    intro inst
    let BF := @Finset.filter (AffineSubspace ℝ ℝ²) (fun L => ∀ p ∈ S, p ∈ L → p ∈ C) inst B
    have hset : linesWithPointsFor 4 (C : Set ℝ²) = (BF : Set (AffineSubspace ℝ ℝ²)) := by
      ext L
      rw [Finset.mem_coe, @Finset.mem_filter _ _ inst B L]
      constructor
      · intro hLC
        have hcC : (C.filter (fun p => p ∈ L)).card = 4 := four_points hLC
        obtain ⟨⟨u, huC, v, hvC, huv, hLuv⟩, _⟩ := hLC
        have hsub_f : C.filter (fun p => p ∈ L) ⊆ S.filter (fun p => p ∈ L) :=
          Finset.filter_subset_filter _ hCS
        have hcS_le : (S.filter (fun p => p ∈ L)).card ≤ 4 := by
          rw [← hLuv]; exact line_card_le_four hnc u v
        have hcS_ge : 4 ≤ (S.filter (fun p => p ∈ L)).card :=
          hcC ▸ Finset.card_le_card hsub_f
        have hcS_eq : (S.filter (fun p => p ∈ L)).card = 4 := le_antisymm hcS_le hcS_ge
        have hfeq : C.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) :=
          Finset.eq_of_subset_of_card_le hsub_f (by rw [hcC, hcS_eq])
        have hLS_ncard : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := by
          have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
            ext p; simp [and_comm]
          rw [← he, Set.ncard_coe_finset, hcS_eq]
        have hLB : L ∈ B := (hB L).mpr ⟨⟨u, hCS huC, v, hCS hvC, huv, hLuv⟩, hLS_ncard⟩
        refine ⟨hLB, fun p hpS hpL => ?_⟩
        have hpSf : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
        rw [← hfeq] at hpSf
        exact (Finset.mem_filter.mp hpSf).1
      · rintro ⟨hLB, hall⟩
        have hLS := (hB L).mp hLB
        have hcS : (S.filter (fun p => p ∈ L)).card = 4 := four_points hLS
        have hfeq : C.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hpC, hpL⟩ => ⟨hCS hpC, hpL⟩, fun ⟨hpS, hpL⟩ => ⟨hall p hpS hpL, hpL⟩⟩
        have h1lt : 1 < (C.filter (fun p => p ∈ L)).card := by rw [hfeq, hcS]; decide
        obtain ⟨u, huCf, v, hvCf, huv⟩ := Finset.one_lt_card.mp h1lt
        have hLuv : line[ℝ, u, v] = L :=
          line_through hLS (Finset.mem_filter.mp huCf).2 (Finset.mem_filter.mp hvCf).2 huv
        have hLC_ncard : ((L : Set ℝ²) ∩ (C : Set ℝ²)).ncard = 4 := by
          have he : ((C.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ C := by
            ext p; simp [and_comm]
          rw [← he, Set.ncard_coe_finset, hfeq, hcS]
        exact ⟨⟨u, (Finset.mem_filter.mp huCf).1, v, (Finset.mem_filter.mp hvCf).1, huv, hLuv⟩,
          hLC_ncard⟩
    rw [hset, Set.ncard_coe_finset]
  exact hgen _

/-- Exact vertex-set deletion identity: deleting `K ⊆ S` (`C = S \ K`) destroys *exact* hitting
count `(B.filter (fun L => ∃ p ∈ K, p ∈ L)).card`. -/
lemma deletion_hit_lines_eq {S K : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (hB : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hKS : K ⊆ S) :
    B.card = (linesWithPointsFor 4 ((S \ K : Finset ℝ²) : Set ℝ²)).ncard +
      (B.filter (fun L => ∃ p ∈ K, p ∈ L)).card := by
  rw [subset_four_lines_ncard_eq hnc hB Finset.sdiff_subset]
  have hgen : ∀ (i1 : DecidablePred (fun L : AffineSubspace ℝ ℝ² => ∀ p ∈ S, p ∈ L → p ∈ S \ K))
      (i2 : DecidablePred (fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ K, p ∈ L)),
      B.card = (@Finset.filter _ _ i1 B).card + (@Finset.filter _ _ i2 B).card := by
    intro i1 i2
    let F1 := @Finset.filter (AffineSubspace ℝ ℝ²) (fun L => ∀ p ∈ S, p ∈ L → p ∈ S \ K) i1 B
    let F2 := @Finset.filter (AffineSubspace ℝ ℝ²) (fun L => ∃ p ∈ K, p ∈ L) i2 B
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      obtain ⟨_, hall⟩ := (@Finset.mem_filter _ _ i1 B L).mp h1
      obtain ⟨_, p, hpK, hpL⟩ := (@Finset.mem_filter _ _ i2 B L).mp h2
      exact (Finset.mem_sdiff.mp (hall p (hKS hpK) hpL)).2 hpK
    have hunion : F1 ∪ F2 = B := by
      ext L
      rw [Finset.mem_union, @Finset.mem_filter _ _ i1 B L, @Finset.mem_filter _ _ i2 B L]
      constructor
      · rintro (⟨hLB, _⟩ | ⟨hLB, _⟩) <;> exact hLB
      · intro hLB
        by_cases hex : ∃ p ∈ K, p ∈ L
        · exact Or.inr ⟨hLB, hex⟩
        · refine Or.inl ⟨hLB, fun p hpS hpL => Finset.mem_sdiff.mpr ⟨hpS, fun hpK => ?_⟩⟩
          exact hex ⟨p, hpK, hpL⟩
    exact (congrArg Finset.card hunion.symm).trans (Finset.card_union_of_disjoint hdisj)
  exact hgen _ _

lemma star_three_packing {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {p : ℝ²}
    (hpT : p ∈ T)
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    3 * A.card ≤ T.card - 1 := by
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have e1 := line_through (hA L1 hL1).2 (hA L1 hL1).1 (Finset.mem_filter.mp hqL1_f).2 hqp.symm
    have e2 := line_through (hA L2 hL2).2 (hA L2 hL2).1 (Finset.mem_filter.mp hqL2_f).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have hp_mem : p ∈ T.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpT, (hA L hL).1⟩
    have hc4 := four_points (hA L hL).2
    have h1 := Finset.card_erase_add_one hp_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ T.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (T.erase p).card := Finset.card_le_card hsub
    _ = T.card - 1 := Finset.card_erase_of_mem hpT

lemma four_lines_pair_packing {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    12 * B.card ≤ T.card * (T.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (T.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL
    dsimp [pairsOf]
    rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ T.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.offDiag.card := Finset.card_le_card hsub
    _ = T.card * T.card - T.card := T.offDiag_card
    _ = T.card * (T.card - 1) := (Nat.mul_sub_one T.card T.card).symm

/-- Chord-matching bound on a part `X` where each line in `B'` meets `X` in `2` points. -/
lemma part_chord_packing {S X : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hX2 : ∀ L ∈ B', (X.filter (fun p => p ∈ L)).card = 2) :
    2 * B'.card ≤ X.card * (X.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (X.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard2 : ∀ L ∈ B', (pairsOf L).card = 2 := by
    intro L hL
    dsimp [pairsOf]
    rw [Finset.offDiag_card, hX2 L hL]
  have hsub : B'.biUnion pairsOf ⊆ X.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    2 * B'.card = ∑ L ∈ B', (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

/-- Cross-pair packing between disjoint parts `SL` and `SR`: each `(2, 2)` line in `B'` claims `4`
pairwise disjoint pairs in `SL ×ˢ SR`, yielding `4 * B'.card ≤ SL.card * SR.card`. -/
lemma cross_pair_packing {S SL SR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hLR : Disjoint SL SR)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h22 : ∀ L ∈ B',
      (SL.filter (fun p => p ∈ L)).card = 2 ∧
      (SR.filter (fun p => p ∈ L)).card = 2) :
    4 * B'.card ≤ SL.card * SR.card := by
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SL.filter (fun p => p ∈ L)) ×ˢ (SR.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard4 : ∀ L ∈ B', (crossOf L).card = 4 := by
    intro L hL
    dsimp [crossOf]
    rw [Finset.card_product, (h22 L hL).1, (h22 L hL).2]
  have hsub : B'.biUnion crossOf ⊆ SL ×ˢ SR := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    4 * B'.card = ∑ L ∈ B', (crossOf L).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion crossOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
    _ = SL.card * SR.card := Finset.card_product SL SR

lemma eval_line_poly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma sq_norm_pos_r2 {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  by_contra! hle
  have h0 : v 0 = u 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 = u 1 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (r2_ext h0.symm h1.symm)

lemma vanish_on_affine_line {F : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hF4 : F.card = 4) (hFL : ∀ p ∈ F, p ∈ L)
    {u v : ℝ²} (_hu : u ∈ F) (_hv : v ∈ F) (huv : u ≠ v)
    (hL_eq : line[ℝ, u, v] = L)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0) :
    ∀ x : ℝ², (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
  let dir : ℝ² := v - u
  let d : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hd_pos : 0 < d := sq_norm_pos_r2 huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / d
  have hparam : ∀ x : ℝ²,
      (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      x = u + tOf x • dir := by
    intro x hx
    apply r2_ext
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination -(v 1 - u 1) * hx
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination (v 0 - u 0) * hx
  have hon_F : ∀ p ∈ F, (-(v 1 - u 1)) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1) = 0 := by
    intro p hp
    have hp_line : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hFL p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
    rw [lineMap_coord u v t 0, lineMap_coord u v t 1]
    ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (F : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      have e1 := hparam p1 (hon_F p1 hp1)
      have e2 := hparam p2 (hon_F p2 hp2)
      rw [e1, e2, heq]
    let R : Finset ℝ := F.image tOf
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p (hon_F p hpF)]
      exact hvan p hpF
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P u dir).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly P u dir (tOf x)]
  exact hev

lemma four_lines_le_deg_of_deg_le_three {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hP : P ≠ 0) (hk3 : k ≤ 3) (hd : P.totalDegree ≤ k) :
    (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ k := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B ∧ ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) →
      BF.card ≤ k by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B).card ≤ k :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ T.filter (fun p => p ∈ L) ∧ uv.2 ∈ T.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := four_points (hB L (hBF L hL).1)
    have h1lt : 1 < (T.filter (fun p => p ∈ L)).card := by rw [hL4]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ BF then (uv L h).1 else 0
  let vOf : AffineSubspace ℝ ℝ² → ℝ² :=
    fun L => if h : L ∈ BF then (uv L h).2 else EuclideanSpace.single 0 1
  let n0 : AffineSubspace ℝ ℝ² → ℝ := fun L => -((vOf L) 1 - (uOf L) 1)
  let n1 : AffineSubspace ℝ ℝ² → ℝ := fun L => (vOf L) 0 - (uOf L) 0
  let c0 : AffineSubspace ℝ ℝ² → ℝ := fun L => n0 L * (uOf L) 0 + n1 L * (uOf L) 1
  let r : AffineSubspace ℝ ℝ² → ℝ := fun L => c0 L - (n0 L * p0 0 + n1 L * p0 1)
  have huv_mem : ∀ L (hL : L ∈ BF),
      uOf L ∈ T.filter (fun p => p ∈ L) ∧
      vOf L ∈ T.filter (fun p => p ∈ L) ∧ uOf L ≠ vOf L := by
    intro L hL
    dsimp [uOf, vOf]; rw [dif_pos hL, dif_pos hL]
    exact ⟨huv1 L hL, huv2 L hL, huv_ne L hL⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro L hL x hx
    obtain ⟨hLB, hLvan⟩ := hBF L hL
    have hL4 := hB L hLB
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line (four_points hL4)
      (fun p hp => (Finset.mem_filter.mp hp).2) hu hv huv hLeq (hd.trans hk3)
      (fun p hp => hLvan p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) x hdet
  have hr_nz : ∀ L ∈ BF, r L ≠ 0 := by
    intro L hL hr0
    have hon : n0 L * p0 0 + n1 L * p0 1 = c0 L := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van L hL p0 hon)
  have hnorm_pos : ∀ L ∈ BF, 0 < (n0 L) ^ 2 + (n1 L) ^ 2 := by
    intro L hL
    obtain ⟨_, _, huv⟩ := huv_mem L hL
    have hd_pos := sq_norm_pos_r2 huv
    dsimp [n0, n1]; linarith
  let bad1 : Finset ℝ := BF.image (fun L => -n0 L / n1 L)
  let bad2 : Finset ℝ := (BF ×ˢ BF).image (fun LL =>
    (r LL.2 * n0 LL.1 - r LL.1 * n0 LL.2) / (r LL.1 * n1 LL.2 - r LL.2 * n1 LL.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ L ∈ BF, n0 L + s * n1 L ≠ 0 := by
    intro L hL h0
    by_cases hn1_0 : n1 L = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos L hL
      rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨L, hL, ?_⟩
      field_simp [hn1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : AffineSubspace ℝ ℝ² → ℝ := fun L => r L / (n0 L + s * n1 L)
  have ht_inj : Set.InjOn tval (BF : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 hxy
    have hL1m : L1 ∈ BF := hL1
    have hL2m : L2 ∈ BF := hL2
    have hd1 := hden_nz L1 hL1m
    have hd2 := hden_nz L2 hL2m
    have hcross : r L1 * (n0 L2 + s * n1 L2) = r L2 * (n0 L1 + s * n1 L1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r L1 * n1 L2 - r L2 * n1 L1 = 0
    · have hnum : r L2 * n0 L1 - r L1 * n0 L2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r L1 ≠ 0 := hr_nz L1 hL1m
      have hL14 := hB L1 (hBF L1 hL1m).1
      have hL24 := hB L2 (hBF L2 hL2m).1
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem L1 hL1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem L2 hL2m
      have hon_L2 : ∀ q : ℝ², n0 L1 * q 0 + n1 L1 * q 1 = c0 L1 → q ∈ L2 := by
        intro q hq
        have hid : r L1 * (n0 L2 * (q 0 - (uOf L2) 0) + n1 L2 * (q 1 - (uOf L2) 1)) = 0 := by
          have hq' : n0 L1 * q 0 + n1 L1 * q 1 - c0 L1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 L2 * (uOf L2) 0 + n1 L2 * (uOf L2) 1 -
             (n0 L2 * p0 0 + n1 L2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        have hd2_nz := (sq_norm_pos_r2 huv2_ne).ne'
        let tq : ℝ := ((q 0 - (uOf L2) 0) * ((vOf L2) 0 - (uOf L2) 0) +
            (q 1 - (uOf L2) 1) * ((vOf L2) 1 - (uOf L2) 1)) /
            (((vOf L2) 0 - (uOf L2) 0) ^ 2 + ((vOf L2) 1 - (uOf L2) 1) ^ 2)
        have hq_lm : AffineMap.lineMap (uOf L2) (vOf L2) tq = q := by
          apply r2_ext
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination ((vOf L2) 1 - (uOf L2) 1) * hdet
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination -((vOf L2) 0 - (uOf L2) 0) * hdet
        have hmem_span : q ∈ line[ℝ, uOf L2, vOf L2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hLeq2 : line[ℝ, uOf L2, vOf L2] = L2 :=
          line_through hL24 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv2_ne
        exact hLeq2 ▸ hmem_span
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      have e1 := line_through hL14 (Finset.mem_filter.mp hu1).2
        (Finset.mem_filter.mp hv1).2 huv1_ne
      have e2 := line_through hL24 hu1_L2 hv1_L2 huv1_ne
      exact e1.symm.trans e2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(L1, L2), Finset.mem_product.mpr ⟨hL1m, hL2m⟩, ?_⟩
      dsimp
      field_simp [hcoef]
      linarith
  let rootsF : Finset ℝ := BF.image tval
  have hroots_card : rootsF.card = BF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van L hL (p0 + tval L • dir)
    have hd_L := hden_nz L hL
    have ht_mul : tval L * (n0 L + s * n1 L) = r L := div_mul_cancel₀ _ hd_L
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : n0 L * (p0 0 + tval L * 1) + n1 L * (p0 1 + tval L * s) =
        n0 L * p0 0 + n1 L * p0 1 + tval L * (n0 L + s * n1 L) := by ring
    rw [hexp, ht_mul]
    dsimp [r]
    ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ k := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37.H2 := by
  intro h1 h2 Θ hΘ
  by_cases hΘ_big : 1 / 12 < Θ
  · let δ : ℝ := (Θ - 1 / 12) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    refine ⟨δ, hδ_pos, fun _M => ⟨1, fun S hS1 hnc _ hrob _ => ?_⟩⟩
    let B : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L => Set.Finite.mem_toFinset _
    have hB_ncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = B.card := by
      have he : (B : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) :=
        Set.Finite.coe_toFinset _
      rw [← he, Set.ncard_coe_finset]
    have hempty_ncard : (linesWithPointsFor 4 ((∅ : Finset ℝ²) : Set ℝ²)).ncard = 0 := by
      rw [subset_four_lines_ncard_eq hnc hB_iff (Finset.empty_subset S)]
      have h0 : (B.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ (∅ : Finset ℝ²))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro L hLB hall
        have hc4 := four_points ((hB_iff L).mp hLB)
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hc4]; decide)
        exact Finset.notMem_empty p (hall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
      rw [h0, Finset.card_empty]
    have hlow := hrob ∅ (Finset.empty_subset S)
    rw [hB_ncard, hempty_ncard, Finset.card_empty] at hlow
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) :=
      four_lines_pair_packing (fun L hL => (hB_iff L).mp hL)
    have hpair_sq : 12 * B.card < S.card ^ 2 := by
      have h1 : S.card * (S.card - 1) < S.card * S.card :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hS1 (by decide)) hS1
      calc
        12 * B.card ≤ S.card * (S.card - 1) := hpair
        _ < S.card * S.card := h1
        _ = S.card ^ 2 := (sq _).symm
    have hpair_r : 12 * (B.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast hpair_sq
    dsimp [δ] at hlow
    nlinarith
  · push Not at hΘ_big
    obtain ⟨δ, hδ_pos, h2δ_Θ, hcore⟩ := h2 Θ hΘ hΘ_big
    have hη_pos : 0 < Θ - δ := by linarith
    let μ : ℝ := 3 * (Θ - δ) / 8
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    obtain ⟨K, hK⟩ := exists_nat_ge (max (1 / μ) 1)
    have hK1 : 1 ≤ μ * (K : ℝ) := by
      have h := (le_max_left (1 / μ) 1).trans hK
      rwa [div_le_iff₀' hμ_pos] at h
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := (le_max_right (1 / μ) 1).trans hK
    have hK_sq : (1 : ℝ) ≤ μ * (K : ℝ) ^ 2 := by nlinarith
    refine ⟨δ, hδ_pos, fun M => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hcore M
    refine ⟨max (max 1 M) (max N₀ (M * K)), fun S hS hnc hdeg hrob hup => ?_⟩
    have hSM : M ≤ S.card := ((le_max_right 1 M).trans (le_max_left _ _)).trans hS
    have hSN₀ : N₀ ≤ S.card := ((le_max_left N₀ (M * K)).trans (le_max_right _ _)).trans hS
    have hSMK : M * K ≤ S.card := ((le_max_right N₀ (M * K)).trans (le_max_right _ _)).trans hS
    let B : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L => Set.Finite.mem_toFinset _
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hB_iff L).mp hL
    have hB4 : ∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4 :=
      fun L hL => four_points (hB_mem L hL)
    have hB_ncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = B.card := by
      have he : (B : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) :=
        Set.Finite.coe_toFinset _
      rw [← he, Set.ncard_coe_finset]
    have hhit : ∀ K0 : Finset ℝ², K0 ⊆ S →
        (Θ - δ) * ((S.card : ℝ) ^ 2 - ((S \ K0).card : ℝ) ^ 2) ≤
          ((B.filter (fun L => ∃ p ∈ K0, p ∈ L)).card : ℝ) := by
      intro K0 hK0S
      have h_rob := hrob (S \ K0) Finset.sdiff_subset
      have h_del := deletion_hit_lines_eq hnc hB_iff hK0S
      rw [hB_ncard] at h_rob
      have h_del_r : (B.card : ℝ) =
          ((linesWithPointsFor 4 ((S \ K0 : Finset ℝ²) : Set ℝ²)).ncard : ℝ) +
          ((B.filter (fun L => ∃ p ∈ K0, p ∈ L)).card : ℝ) := by exact_mod_cast h_del
      linarith
    have hBlow : (Θ - δ) * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      have hS_hit := hhit S Finset.Subset.rfl
      rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_pow (by decide), sub_zero] at hS_hit
      have hsub : B.filter (fun L => ∃ p ∈ S, p ∈ L) ⊆ B := Finset.filter_subset _ B
      have hle : ((B.filter (fun L => ∃ p ∈ S, p ∈ L)).card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    have hBup : (B.card : ℝ) ≤ (Θ + δ) * (S.card : ℝ) ^ 2 := by
      have h := hup S Finset.Subset.rfl hSM
      rwa [hB_ncard] at h
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) := four_lines_pair_packing hB_mem
    have hp_bounds : ∀ p ∈ S,
        (Θ - δ) * (2 * (S.card : ℝ) - 1) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
      intro p hpS
      obtain ⟨A, hAcard, hAmem⟩ := hdeg p hpS
      have hAsub : A ⊆ B.filter (fun L => p ∈ L) := by
        intro L hLA
        exact Finset.mem_filter.mpr ⟨(hB_iff L).mpr (hAmem L hLA).2, (hAmem L hLA).1⟩
      have hAle : (A.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hAsub
      refine ⟨hAcard.trans hAle, ?_⟩
      exact star_three_packing hpS (fun L hL =>
        ⟨(Finset.mem_filter.mp hL).2, (hB_iff L).mp (Finset.mem_filter.mp hL).1⟩)
    have hind : ∀ C : Finset ℝ², C ⊆ S → M ≤ C.card →
        ((B.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ C)).card : ℝ) ≤ (Θ + δ) * (C.card : ℝ) ^ 2 := by
      intro C hCS hMC
      have h := hup C hCS hMC
      rwa [subset_four_lines_ncard_eq hnc hB_iff hCS] at h
    obtain ⟨SL, SR, B', hSLS, hSRS, hLR, hB'B, hB'card, hB'22, hB'deg⟩ :=
      h1 S B (Θ - δ) hη_pos hB4 hBlow
    have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB_mem L (hB'B hL)
    have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
    have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
    have hcross : 4 * B'.card ≤ SL.card * SR.card :=
      cross_pair_packing hLR hB'_mem hB'22
    have hM_sq_le : (M : ℝ) ^ 2 ≤ μ * (S.card : ℝ) ^ 2 := by
      have hMK_r : (M : ℝ) * (K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSMK
      have hMK_sq : ((M : ℝ) * (K : ℝ)) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hMK_r 2
      calc
        (M : ℝ) ^ 2 = (M : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) ^ 2 * (μ * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
        _ = μ * ((M : ℝ) * (K : ℝ)) ^ 2 := by ring
        _ ≤ μ * (S.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hMK_sq hμ_pos.le
    have hM_SL : M ≤ SL.card := by
      have hsq_nat : 2 * B'.card ≤ SL.card ^ 2 :=
        hL_chord.trans (by rw [sq]; exact Nat.mul_le_mul_left SL.card (Nat.sub_le SL.card 1))
      have hsq_r : 2 * (B'.card : ℝ) ≤ (SL.card : ℝ) ^ 2 := by exact_mod_cast hsq_nat
      have hM_le_SLsq : (M : ℝ) ^ 2 ≤ (SL.card : ℝ) ^ 2 := by
        dsimp [μ] at hM_sq_le; linarith
      by_contra! hlt
      have hlt_r : (SL.card : ℝ) < (M : ℝ) := by exact_mod_cast hlt
      have hsq_lt : (SL.card : ℝ) ^ 2 < (M : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlt_r (Nat.cast_nonneg _) (by decide)
      linarith
    have hM_SR : M ≤ SR.card := by
      have hsq_nat : 2 * B'.card ≤ SR.card ^ 2 :=
        hR_chord.trans (by rw [sq]; exact Nat.mul_le_mul_left SR.card (Nat.sub_le SR.card 1))
      have hsq_r : 2 * (B'.card : ℝ) ≤ (SR.card : ℝ) ^ 2 := by exact_mod_cast hsq_nat
      have hM_le_SRsq : (M : ℝ) ^ 2 ≤ (SR.card : ℝ) ^ 2 := by
        dsimp [μ] at hM_sq_le; linarith
      by_contra! hlt
      have hlt_r : (SR.card : ℝ) < (M : ℝ) := by exact_mod_cast hlt
      have hsq_lt : (SR.card : ℝ) ^ 2 < (M : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlt_r (Nat.cast_nonneg _) (by decide)
      linarith
    have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hd => four_lines_le_deg_of_deg_le_three hB_mem hP le_rfl hd
    exact hN₀ S SL SR B B' hSN₀ hnc hB_iff hpair hBlow hBup hp_bounds hhit hind
      hSLS hSRS hLR hB'B hM_SL hM_SR hB'card hL_chord hR_chord hcross hB'22 hB'deg hbezout

end OMA.R_Erdos101_erdos_101_R37_H2_R1
