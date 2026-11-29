import OMAReductions.R_Erdos101_erdos_101_R15

-- Reduction Erdos101.erdos_101.R15.H2.R1 of step Erdos101.erdos_101.R15.H2
-- Credit: @TheBarLab

/-!
# Exact V-Triple Hinge Identity, Threshold Elimination, and Heavy-Center Extraction (`R15.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R15.H2` (vanishing density `o(|S|³)` of nondegenerate 2-paths
of four-point lines in a five-free planar set `S ⊆ ℝ²`) by proving unconditionally:

1. **Exact V-triple hinge identity (`vtriple_card_eq_hinge_sum`)**:
   Every nondegenerate 2-path `(a, b, c')` of four-point lines decomposes uniquely over its middle
   vertex `b ∈ S`, an ordered pair `(L1, L2)` of distinct four-point lines through `b`, and pairs
   `(a, c') ∈ ((S ∩ L1) \ {b}) × ((S ∩ L2) \ {b})`, yielding
   `|V₃(S)| = 9 * ∑ b ∈ S, deg₄(b) * (deg₄(b) - 1)`.
2. **Star-packing bound and unconditional `c ≥ 1` threshold elimination (`star_packing_bound`,
   `vtriple_global_cap`)**:
   Each `b ∈ S` satisfies `3 * deg₄(b) ≤ |S| - 1`, hence `|V₃(S)| ≤ |S| * (|S| - 1) * (|S| - 4)`,
   so `|V₃(S)| < c * |S|³` holds unconditionally for all `c ≥ 1` and `|S| ≥ 1`.
3. **Exact incidence double counting and quadratic line-density bridge (`incidence_double_count`,
   `twelve_mul_four_lines_le`, `vtriple_le_twelve_mul_lines`)**:
   `∑ b ∈ S, deg₄(b) = 4 * |L₄(S)|`, `12 * |L₄(S)| ≤ |S| * (|S| - 1)`, and
   `|V₃(S)| ≤ 12 * (|S| - 1) * |L₄(S)|`, forcing `|L₄(S)| ≥ (c / 12) * |S|²` whenever
   `|V₃(S)| ≥ c * |S|³`.
4. **Unconditional heavy-center extraction (`heavy_center_extraction`)**:
   Whenever `0 < c`, `1 ≤ |S|`, and `c * |S|³ ≤ |V₃(S)|`, the heavy-center set
   `H = {b ∈ S | c * |S| ≤ 6 * deg₄(b)}` automatically has size `|H| ≥ (c / 2) * |S|`.

This splits `OMA.R_Erdos101_erdos_101_R15.H2` into:
- `H1`: Two-center common-neighbor pencil extraction from a linear-size heavy-center set `H ⊆ S`
  (Cauchy–Schwarz + pigeonhole on pairs `(u, v) ∈ H.offDiag`);
- `H2`: Impossibility of quadratic four-point line density (`η |S|² ≤ |L₄(S)|`) together with
  two distinct heavy centers `u ≠ v` sharing a linear-size common-neighbor pencil grid `T ⊆ S`.
-/

namespace OMA.R_Erdos101_erdos_101_R15_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Two-center common-neighbor pencil extraction: from a linear-size heavy-center subset `H ⊆ S`
in which every `b ∈ H` lies on at least `η * |S|` four-point lines, extract distinct centers
`u, v ∈ H` and a linear-size common-neighbor set `T ⊆ S` (`|T| ≥ ρ * |S|`) whose elements each
connect to `u` and `v` via distinct four-point lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S H : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      H ⊆ S → η * (S.card : ℝ) ≤ (H.card : ℝ) →
      (∀ b ∈ H, η * (S.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ)) →
      ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ∃ T : Finset ℝ², T ⊆ S ∧ ρ * (S.card : ℝ) ≤ (T.card : ℝ) ∧
        ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
          line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, u, x] ≠ line[ℝ, v, x]

/-- Core: no large five-free configuration `S ⊆ ℝ²` with quadratic four-point line density
`η * |S|² ≤ |L₄(S)|` admits two distinct heavy centers `u, v ∈ S` sharing a linear-size
common-neighbor pencil grid `T ⊆ S`. -/
def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ N : ℕ,
    ∀ S T : Finset ℝ², ∀ u v : ℝ²,
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) →
      η * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      u ∈ S → v ∈ S → u ≠ v →
      η * (S.card : ℝ) ≤ (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | u ∈ L}).ncard : ℝ) →
      η * (S.card : ℝ) ≤ (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | v ∈ L}).ncard : ℝ) →
      T ⊆ S →
      (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      (T.card : ℝ) < ρ * (S.card : ℝ)

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

lemma line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

lemma line_eq_of_mem_of_mem {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma deg_ncard_eq_filter_card (S : Finset ℝ²) (b : ℝ²) :
    ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard =
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card := by
  have hset : ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L} : Set (AffineSubspace ℝ ℝ²)) =
      (((four_lines_finite S).toFinset.filter (fun L => b ∈ L) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) := by
    ext L
    simp [(four_lines_finite S).mem_toFinset]
  rw [hset, Set.ncard_coe_finset]

/-- Star-packing bound: distinct four-point lines through `b ∈ S` partition disjoint `3`-element
subsets of `S.erase b`, giving `3 * deg₄(b) ≤ |S| - 1`. -/
lemma star_packing_bound (S : Finset ℝ²) {b : ℝ²} (hb : b ∈ S) :
    3 * ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ≤ S.card - 1 := by
  let L4 := (four_lines_finite S).toFinset
  let Lb := L4.filter (fun L => b ∈ L)
  let fib (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun p => p ∈ L)).erase b
  have hsub : Lb.biUnion fib ⊆ S.erase b := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpb, hpS⟩ := Finset.mem_erase.mp hpL
    exact Finset.mem_erase.mpr ⟨hpb, (Finset.mem_filter.mp hpS).1⟩
  have hdisj : Set.PairwiseDisjoint (Lb : Set (AffineSubspace ℝ ℝ²)) fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hpb, hp1'⟩ := Finset.mem_erase.mp hp1
    obtain ⟨_, hp2'⟩ := Finset.mem_erase.mp hp2
    have h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have hb1 : b ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hb2 : b ∈ L2 := (Finset.mem_filter.mp hL2).2
    have e1 := line_eq_of_mem_of_mem h1 (Finset.mem_filter.mp hp1').2 hb1 hpb
    have e2 := line_eq_of_mem_of_mem h2 (Finset.mem_filter.mp hp2').2 hb2 hpb
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ Lb, (fib L).card = 3 := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hbL : b ∈ L := (Finset.mem_filter.mp hL).2
    have hbm : b ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hb, hbL⟩
    rw [Finset.card_erase_of_mem hbm, line_card_eq_four hL4]
  have hbi : (Lb.biUnion fib).card = 3 * Lb.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Lb.biUnion fib).card ≤ (S.erase b).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hb] at hle
  exact hle

/-- Exact incidence double counting: `∑ b ∈ S, deg₄(b) = 4 * |L₄(S)|`. -/
lemma incidence_double_count (S : Finset ℝ²) :
    ∑ b ∈ S, ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card =
      4 * (four_lines_finite S).toFinset.card := by
  let L4 := (four_lines_finite S).toFinset
  have h1 : ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card =
      ∑ L ∈ L4, (S.filter (fun b => b ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∀ L ∈ L4, (S.filter (fun b => b ∈ L)).card = 4 := fun L hL =>
    line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL)
  rw [h1, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Global Steiner pair-packing bound: `12 * |L₄(S)| ≤ |S| * (|S| - 1)`. -/
lemma twelve_mul_four_lines_le (S : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := by
  have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = (four_lines_finite S).toFinset.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  rw [hnc]
  have hsum : ∑ b ∈ S, 3 * ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ≤
      ∑ _b ∈ S, (S.card - 1) :=
    Finset.sum_le_sum fun b hb => star_packing_bound S hb
  rw [← Finset.mul_sum, incidence_double_count S, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- Exact V-triple hinge identity: the number of nondegenerate 2-paths of four-point lines equals
`9 * ∑ b ∈ S, deg₄(b) * (deg₄(b) - 1)`. -/
theorem vtriple_card_eq_hinge_sum (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])).card =
    9 * ∑ b ∈ S,
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1) := by
  let L4 := (four_lines_finite S).toFinset
  let V3 := (S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
    let (a, b, c') := t
    a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'])
  have hpart : V3 = S.biUnion (fun b => V3.filter (fun t => t.2.1 = b)) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ht
      have hbS : t.2.1 ∈ S := (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp ht).1).2).1
      exact ⟨t.2.1, hbS, ht, rfl⟩
    · rintro ⟨_, _, ht, _⟩
      exact ht
  have hdisj_b : Set.PairwiseDisjoint (S : Set ℝ²) (fun b => V3.filter (fun t => t.2.1 = b)) := by
    intro b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => hne ?_
    exact (Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2
  have hfiber : ∀ b ∈ S,
      (V3.filter (fun t => t.2.1 = b)).card =
        9 * ((L4.filter (fun L => b ∈ L)).card * ((L4.filter (fun L => b ∈ L)).card - 1)) := by
    intro b hb
    let Lb := L4.filter (fun L => b ∈ L)
    let F : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ² × ℝ²) :=
      fun LL =>
        (((S.filter (fun p => p ∈ LL.1)).erase b) ×ˢ ((S.filter (fun p => p ∈ LL.2)).erase b)).image
          (fun ac => (ac.1, b, ac.2))
    have hVeq : V3.filter (fun t => t.2.1 = b) = Lb.offDiag.biUnion F := by
      ext ⟨a, b', c'⟩
      simp only [Finset.mem_biUnion, Finset.mem_offDiag, F, Finset.mem_image, Finset.mem_product,
        Finset.mem_erase, Finset.mem_filter, V3, Lb, L4]
      constructor
      · rintro ⟨⟨⟨haS, hb'S, hc'S⟩, hab, hbc, hac, hLab, hLbc, hLne⟩, hb'eq⟩
        rw [hb'eq] at *
        refine ⟨(line[ℝ, a, b], line[ℝ, b, c']), ?_, (a, c'), ?_, rfl⟩
        · exact ⟨⟨(four_lines_finite S).mem_toFinset.mpr hLab, right_mem_affineSpan_pair ℝ a b⟩,
            ⟨(four_lines_finite S).mem_toFinset.mpr hLbc, left_mem_affineSpan_pair ℝ b c'⟩, hLne⟩
        · exact ⟨⟨hab, haS, left_mem_affineSpan_pair ℝ a b⟩,
            ⟨hbc.symm, hc'S, right_mem_affineSpan_pair ℝ b c'⟩⟩
      · rintro ⟨⟨L1, L2⟩, ⟨⟨hL1, hb1⟩, ⟨hL2, hb2⟩, hLne⟩, ⟨a', c''⟩,
          ⟨⟨ha'b, ha'S, ha'1⟩, ⟨hc''b, hc''S, hc''2⟩⟩, heq⟩
        have haeq : a' = a := congrArg (fun x : ℝ² × ℝ² × ℝ² => x.1) heq
        have hbeq : b = b' := congrArg (fun x : ℝ² × ℝ² × ℝ² => x.2.1) heq
        have hceq : c'' = c' := congrArg (fun x : ℝ² × ℝ² × ℝ² => x.2.2) heq
        rw [← haeq, ← hbeq, ← hceq]
        have hL1' : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
          (four_lines_finite S).mem_toFinset.mp hL1
        have hL2' : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
          (four_lines_finite S).mem_toFinset.mp hL2
        have e1 : line[ℝ, a', b] = L1 := line_eq_of_mem_of_mem hL1' ha'1 hb1 ha'b
        have e2 : line[ℝ, b, c''] = L2 := line_eq_of_mem_of_mem hL2' hb2 hc''2 hc''b.symm
        have hac : a' ≠ c'' := by
          intro hEq
          rw [hEq] at e1 ha'b
          have e2' : line[ℝ, c'', b] = L2 := line_eq_of_mem_of_mem hL2' hc''2 hb2 ha'b
          exact hLne (e1.symm.trans e2')
        exact ⟨⟨⟨ha'S, hb, hc''S⟩, ha'b, hc''b.symm, hac, e1 ▸ hL1', e2 ▸ hL2',
          by rw [e1, e2]; exact hLne⟩, rfl⟩
    have hFdisj : Set.PairwiseDisjoint (Lb.offDiag : Set _) F := by
      intro p1 hp1 p2 hp2 hne
      refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      obtain ⟨⟨a1, c1⟩, hac1, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨⟨a2, c2⟩, hac2, heq⟩ := Finset.mem_image.mp ht2
      have haeq : a2 = a1 := congrArg Prod.fst heq
      have hceq : c2 = c1 := congrArg (fun x => x.2.2) heq
      subst haeq; subst hceq
      obtain ⟨ha1, hc1⟩ := Finset.mem_product.mp hac1
      obtain ⟨ha2, hc2⟩ := Finset.mem_product.mp hac2
      obtain ⟨hp1a, hp1b, _⟩ := Finset.mem_offDiag.mp hp1
      obtain ⟨hp2a, hp2b, _⟩ := Finset.mem_offDiag.mp hp2
      have h1a : p1.1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hp1a).1
      have h1b : p1.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hp1b).1
      have h2a : p2.1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hp2a).1
      have h2b : p2.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hp2b).1
      have e1 : p1.1 = p2.1 :=
        (line_eq_of_mem_of_mem h1a (Finset.mem_filter.mp (Finset.mem_erase.mp ha1).2).2
          (Finset.mem_filter.mp hp1a).2 (Finset.mem_erase.mp ha1).1).symm.trans
        (line_eq_of_mem_of_mem h2a (Finset.mem_filter.mp (Finset.mem_erase.mp ha2).2).2
          (Finset.mem_filter.mp hp2a).2 (Finset.mem_erase.mp ha2).1)
      have e2 : p1.2 = p2.2 :=
        (line_eq_of_mem_of_mem h1b (Finset.mem_filter.mp (Finset.mem_erase.mp hc1).2).2
          (Finset.mem_filter.mp hp1b).2 (Finset.mem_erase.mp hc1).1).symm.trans
        (line_eq_of_mem_of_mem h2b (Finset.mem_filter.mp (Finset.mem_erase.mp hc2).2).2
          (Finset.mem_filter.mp hp2b).2 (Finset.mem_erase.mp hc2).1)
      exact hne (Prod.ext e1 e2)
    have hFcard : ∀ p ∈ Lb.offDiag, (F p).card = 9 := by
      intro p hp
      obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
      have hinj : Function.Injective (fun ac : ℝ² × ℝ² => (ac.1, b, ac.2)) := by
        intro x y hxy
        exact Prod.ext (congrArg (fun z : ℝ² × ℝ² × ℝ² => z.1) hxy)
          (congrArg (fun z : ℝ² × ℝ² × ℝ² => z.2.2) hxy)
      have hb1 : b ∈ S.filter (fun q => q ∈ p.1) :=
        Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hp1).2⟩
      have hb2 : b ∈ S.filter (fun q => q ∈ p.2) :=
        Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hp2).2⟩
      have hc1 : (S.filter (fun q => q ∈ p.1)).card = 4 :=
        line_card_eq_four ((four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hp1).1)
      have hc2 : (S.filter (fun q => q ∈ p.2)).card = 4 :=
        line_card_eq_four ((four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hp2).1)
      dsimp only [F]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
        Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem hb2, hc1, hc2]
    have hoff : Lb.offDiag.card = Lb.card * (Lb.card - 1) := by
      rw [Finset.offDiag_card]
      cases h : Lb.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    rw [hVeq, Finset.card_biUnion hFdisj, Finset.sum_congr rfl hFcard, Finset.sum_const,
      smul_eq_mul, hoff, mul_comm]
  change V3.card = _
  rw [hpart, Finset.card_biUnion hdisj_b, Finset.sum_congr rfl hfiber, ← Finset.mul_sum]

/-- Global V-triple cap: `|V₃(S)| ≤ |S| * ((|S| - 1) * (|S| - 4))`. -/
theorem vtriple_global_cap (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])).card ≤
    S.card * ((S.card - 1) * (S.card - 4)) := by
  rw [vtriple_card_eq_hinge_sum S, Finset.mul_sum]
  have hle : ∑ b ∈ S,
      9 * (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1)) ≤
      ∑ _b ∈ S, (S.card - 1) * (S.card - 4) := by
    refine Finset.sum_le_sum fun b hb => ?_
    set d := ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card
    have hstar : 3 * d ≤ S.card - 1 := star_packing_bound S hb
    cases hd : d with
    | zero => simp
    | succ m =>
      rw [hd] at hstar
      have h1 : 3 * (m + 1) ≤ S.card - 1 := hstar
      have h2 : 3 * m ≤ S.card - 4 := by omega
      have hmul : 3 * (m + 1) * (3 * m) ≤ (S.card - 1) * (S.card - 4) :=
        Nat.mul_le_mul h1 h2
      have heq : 9 * ((m + 1) * m) = 3 * (m + 1) * (3 * m) := by ring
      simpa [heq] using hmul
  rw [Finset.sum_const, smul_eq_mul] at hle
  exact hle

/-- Quadratic line-density bridge: `|V₃(S)| ≤ 12 * (|S| - 1) * |L₄(S)|`. -/
theorem vtriple_le_twelve_mul_lines (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])).card ≤
    12 * (S.card - 1) * (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = (four_lines_finite S).toFinset.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  rw [vtriple_card_eq_hinge_sum S, hnc, Finset.mul_sum]
  have hle : ∑ b ∈ S,
      9 * (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1)) ≤
      ∑ b ∈ S, (3 * (S.card - 1)) *
        ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card := by
    refine Finset.sum_le_sum fun b hb => ?_
    set d := ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card
    have hstar : 3 * (d - 1) ≤ S.card - 1 := by
      have := star_packing_bound S hb
      omega
    calc 9 * (d * (d - 1))
        = 3 * (3 * (d - 1)) * d := by ring
      _ ≤ 3 * (S.card - 1) * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 3 hstar)
  have hsum_rhs : ∑ b ∈ S, (3 * (S.card - 1)) *
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card =
      12 * (S.card - 1) * (four_lines_finite S).toFinset.card := by
    rw [← Finset.mul_sum, incidence_double_count S]
    ring
  exact hle.trans_eq hsum_rhs

/-- Unconditional heavy-center extraction: dense V-triples `c * |S|³ ≤ |V₃(S)|` force at least
`(c / 2) * |S|` vertices `b ∈ S` with `c * |S| ≤ 6 * deg₄(b)`. -/
theorem heavy_center_extraction (S : Finset ℝ²) {c : ℝ} (hc : 0 < c) (hS : 1 ≤ S.card)
    (hdense : c * (S.card : ℝ) ^ 3 ≤
      (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
        let (a, b, c') := t
        a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ)) :
    (c / 2) * (S.card : ℝ) ≤
      ((S.filter (fun b =>
        c * (S.card : ℝ) ≤
          6 * (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card : ℝ))).card : ℝ) := by
  let L4 := (four_lines_finite S).toFinset
  let deg (b : ℝ²) : ℕ := (L4.filter (fun L => b ∈ L)).card
  let H := S.filter (fun b => c * (S.card : ℝ) ≤ 6 * (deg b : ℝ))
  let R := S \ H
  have hid : ((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])).card =
      ∑ b ∈ S, 9 * (deg b * (deg b - 1)) := by
    rw [vtriple_card_eq_hinge_sum S, Finset.mul_sum]
  rw [hid] at hdense
  have hHsub : H ⊆ S := Finset.filter_subset _ S
  have hcast : ((∑ b ∈ S, 9 * (deg b * (deg b - 1)) : ℕ) : ℝ) =
      ∑ b ∈ H, ((9 * (deg b * (deg b - 1)) : ℕ) : ℝ) +
      ∑ b ∈ R, ((9 * (deg b * (deg b - 1)) : ℕ) : ℝ) := by
    rw [← Finset.sum_sdiff hHsub, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, add_comm]
  have hH_bound : ∑ b ∈ H, ((9 * (deg b * (deg b - 1)) : ℕ) : ℝ) ≤ (H.card : ℝ) * (S.card : ℝ) ^ 2 := by
    calc ∑ b ∈ H, ((9 * (deg b * (deg b - 1)) : ℕ) : ℝ)
        ≤ ∑ _b ∈ H, (S.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
          have h3 : (3 * deg b : ℝ) ≤ (S.card : ℝ) := by
            have := star_packing_bound S hbS
            have hle3 : 3 * deg b ≤ S.card := by dsimp only [deg, L4]; omega
            exact_mod_cast hle3
          have hsub_le : ((deg b - 1 : ℕ) : ℝ) ≤ (deg b : ℝ) := by
            exact_mod_cast Nat.sub_le (deg b) 1
          have hnonneg : (0 : ℝ) ≤ (deg b : ℝ) := Nat.cast_nonneg _
          push_cast
          nlinarith
      _ = (H.card : ℝ) * (S.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hR_bound : ∑ b ∈ R, ((9 * (deg b * (deg b - 1)) : ℕ) : ℝ) ≤
      (S.card : ℝ) * ((c / 2) * (S.card : ℝ) ^ 2) := by
    have hsum_le : ∑ b ∈ R, ((9 * (deg b * (deg b - 1)) : ℕ) : ℝ) ≤
        ∑ _b ∈ R, (c / 2) * (S.card : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
      have hnotH : ¬ c * (S.card : ℝ) ≤ 6 * (deg b : ℝ) := fun h =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbS, h⟩)
      have h6 : 6 * (deg b : ℝ) ≤ c * (S.card : ℝ) := le_of_not_ge hnotH
      have h3 : 3 * (deg b : ℝ) ≤ (S.card : ℝ) := by
        have := star_packing_bound S hbS
        have hle3 : 3 * deg b ≤ S.card := by dsimp only [deg, L4]; omega
        exact_mod_cast hle3
      have hsub_le : ((deg b - 1 : ℕ) : ℝ) ≤ (deg b : ℝ) := by
        exact_mod_cast Nat.sub_le (deg b) 1
      have hnonneg : (0 : ℝ) ≤ (deg b : ℝ) := Nat.cast_nonneg _
      have hsq : (9 : ℝ) * (deg b : ℝ) * (deg b : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 2 := by
        have hmul := mul_le_mul h6 h3 (by positivity) (by positivity)
        linarith
      push_cast
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hRle : (R.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hRle (by positivity))
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have htot : c * (S.card : ℝ) ^ 3 ≤
      (H.card : ℝ) * (S.card : ℝ) ^ 2 + (S.card : ℝ) * ((c / 2) * (S.card : ℝ) ^ 2) := by
    linarith [hdense, hcast, hH_bound, hR_bound]
  change (c / 2) * (S.card : ℝ) ≤ (H.card : ℝ)
  nlinarith [sq_pos_of_pos hSpos]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R15.H2 := by
  intro hextract hcore c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hcap := vtriple_global_cap S
    have hlt_nat : S.card * ((S.card - 1) * (S.card - 4)) < S.card ^ 3 := by
      have h1 : S.card - 1 < S.card := Nat.sub_lt hS Nat.one_pos
      have h2 : S.card - 4 ≤ S.card := Nat.sub_le S.card 4
      have hpow : S.card ^ 3 = S.card * (S.card * S.card) := by ring
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_lt_of_le h1 h2 hS) hS
    have hlt_real : (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
        let (a, b, c') := t
        a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) < (S.card : ℝ) ^ 3 := by
      exact_mod_cast lt_of_le_of_lt hcap hlt_nat
    have hS3 : (S.card : ℝ) ^ 3 ≤ c * (S.card : ℝ) ^ 3 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card) 3]
    linarith
  · push Not at hc1
    let η : ℝ := c / 12
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨ρ, hρ, N1, hH1⟩ := hextract η hη
    obtain ⟨N2, hH2⟩ := hcore η ρ hη hρ
    refine ⟨max (max N1 N2) 1, fun S hS hnc => ?_⟩
    by_contra hnot
    push Not at hnot
    have hS1 : 1 ≤ S.card := (le_max_right _ _).trans hS
    have hSN1 : N1 ≤ S.card := ((le_max_left N1 N2).trans (le_max_left _ _)).trans hS
    have hSN2 : N2 ≤ S.card := ((le_max_right N1 N2).trans (le_max_left _ _)).trans hS
    have hpack : 12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) :=
      twelve_mul_four_lines_le S
    have hbridge := vtriple_le_twelve_mul_lines S
    have hL4_dense : η * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
      have hbr_real : c * (S.card : ℝ) ^ 3 ≤
          12 * (S.card : ℝ) * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
        have h1 : (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
            let (a, b, c') := t
            a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) ≤
            (12 * (S.card - 1) * (linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℕ) := by
          exact_mod_cast hbridge
        have h2 : ((12 * (S.card - 1) * (linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℕ) : ℝ) ≤
            12 * (S.card : ℝ) * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
          have hsub : ((S.card - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.sub_le S.card 1
          have hnn : (0 : ℝ) ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := Nat.cast_nonneg _
          push_cast
          nlinarith
        linarith
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
      dsimp [η]
      nlinarith
    let H := S.filter (fun b =>
      c * (S.card : ℝ) ≤
        6 * (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card : ℝ))
    have hHcard_half : (c / 2) * (S.card : ℝ) ≤ (H.card : ℝ) :=
      heavy_center_extraction S hc hS1 hnot
    have hHcard : η * (S.card : ℝ) ≤ (H.card : ℝ) := by
      have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      dsimp [η]; nlinarith
    have hHdeg : ∀ b ∈ H, η * (S.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ) := by
      intro b hb
      rw [deg_ncard_eq_filter_card S b]
      have h6 : c * (S.card : ℝ) ≤
          6 * (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card : ℝ) :=
        (Finset.mem_filter.mp hb).2
      dsimp [η]; linarith
    obtain ⟨u, huH, v, hvH, huv, T, hTS, hTcard, hTprop⟩ :=
      hH1 S H hSN1 hnc (Finset.filter_subset _ S) hHcard hHdeg
    have hlt := hH2 S T u v hSN2 hnc hpack hL4_dense
      (Finset.mem_filter.mp huH).1 (Finset.mem_filter.mp hvH).1 huv
      (hHdeg u huH) (hHdeg v hvH) hTS hTprop
    linarith

end OMA.R_Erdos101_erdos_101_R15_H2_R1
