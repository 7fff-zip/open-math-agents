import OMAReductions.R_Erdos101_erdos_101_R5

-- Reduction Erdos101.erdos_101.R5.H2.R6 of step Erdos101.erdos_101.R5.H2

/-!
# `η < 1 / 3` Star Cutoff, Bijective Three-Web Pruning, 10-Point Desargues Stars, and Cubic Exclusion (`R5.H2.R6`)

Target `OMA.R_Erdos101_erdos_101_R5.H2` asks to rule out a linear-sized focal-triangle three-web
`W ⊆ V` (`|W| ≥ η |V|`) around a non-collinear triangle `(q1, q2, q3)` in a five-free planar set `V`.

We prove unconditionally in coordinate-free Euclidean geometry:
1. **Star-pencil cutoff (`1 / 3 ≤ η` settled unconditionally)**:
   distinct four-point lines in `W.image (fun p => line[ℝ, q1, p])` carve pairwise-disjoint triples
   out of `V.erase q1`, forcing `3 * |P₁| ≤ |V| - 1 < |V|` (`q1 ∈ V`) and settling `R5.H2`
   unconditionally whenever `1 / 3 ≤ η`.
2. **Three-point focal fiber caps and bijective three-web pruning (`H1`, `|W| ≤ 7 |W'|`)**:
   in the remaining regime `0 < η < 1 / 3`, each focal ray `line[ℝ, q_k, p]` contains `q_k ∈ V \ W`
   and thus at most `3` points of `W`. Greedy conflict-graph independent-set extraction (`H1`)
   yields `W' ⊆ W` with `(η / 7) |V| ≤ |W'|` on which all three ray maps `p ↦ line[ℝ, q_k, p]` are
   strictly injective.
3. **Ten-point Desargues star satellites (`desargues_ten_point_star`)**:
   around every `p ∈ W'`, the remaining two `V`-points `(u_k, v_k)` on each four-point focal ray
   `line[ℝ, q_k, p]` avoid `{q1, q2, q3, p}` and are pairwise disjoint across `k ∈ {1, 2, 3}`,
   producing `10` distinct points `{q1, q2, q3, p, u1, v1, u2, v2, u3, v3} ⊆ V`.
4. **Full four-point-line hypergraph bounds and Bézout cubic exclusion**:
   `B = linesWithPointsFor 4 V` satisfies `(η ^ 2 / 4) |V|² ≤ |B|`, `12 |B| ≤ |V|(|V| - 1)`, and
   `deg P ≤ 3 → ≤ 3` four-point lines in `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R6

open EuclideanGeometry
open scoped Classical Finset

/-- Greedy conflict-graph independent-set pruning on three fiber-bounded maps: if every fiber of
`f1, f2, f3` inside `W` has size at most `3`, some subset `W' ⊆ W` with `W.card ≤ 7 * W'.card`
makes all three maps injective. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (f1 f2 f3 : ℝ² → AffineSubspace ℝ ℝ²),
    (∀ p ∈ W,
      (W.filter (fun q => f1 q = f1 p)).card ≤ 3 ∧
      (W.filter (fun q => f2 q = f2 p)).card ≤ 3 ∧
      (W.filter (fun q => f3 q = f3 p)).card ≤ 3) →
    ∃ W' : Finset ℝ², W' ⊆ W ∧ W.card ≤ 7 * W'.card ∧
      Set.InjOn f1 (W' : Set ℝ²) ∧
      Set.InjOn f2 (W' : Set ℝ²) ∧
      Set.InjOn f3 (W' : Set ℝ²)

/-- Core: in the strictly open star regime `0 < η < 1 / 3`, no sufficiently large five-free planar
set `V` admits a bijective focal-triangle three-web `W' ⊆ V` of size `≥ (η / 7) |V|` equipped with
10-point Desargues stars, quadratic four-point-line density `(η ^ 2 / 4) |V|² ≤ |B|`, and Bézout
cubic curve exclusion. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ N : ℕ,
    ∀ (V W' : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (q1 q2 q3 : ℝ²),
      N ≤ V.card → W' ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      q1 ∈ V → q2 ∈ V → q3 ∈ V →
      ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
      q1 ∉ W' → q2 ∉ W' → q3 ∉ W' →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (η ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      12 * B.card ≤ V.card * (V.card - 1) →
      Set.InjOn (fun p => line[ℝ, q1, p]) (W' : Set ℝ²) →
      Set.InjOn (fun p => line[ℝ, q2, p]) (W' : Set ℝ²) →
      Set.InjOn (fun p => line[ℝ, q3, p]) (W' : Set ℝ²) →
      Disjoint (W'.image (fun p => line[ℝ, q1, p])) (W'.image (fun p => line[ℝ, q2, p])) →
      Disjoint (W'.image (fun p => line[ℝ, q2, p])) (W'.image (fun p => line[ℝ, q3, p])) →
      Disjoint (W'.image (fun p => line[ℝ, q3, p])) (W'.image (fun p => line[ℝ, q1, p])) →
      (∀ p ∈ W',
        p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ B ∧ line[ℝ, q2, p] ∈ B ∧ line[ℝ, q3, p] ∈ B ∧
        η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ V.card - 1 ∧
        ∃ u1 v1 u2 v2 u3 v3 : ℝ²,
          u1 ∈ V ∧ v1 ∈ V ∧ u2 ∈ V ∧ v2 ∈ V ∧ u3 ∈ V ∧ v3 ∈ V ∧
          u1 ∈ line[ℝ, q1, p] ∧ v1 ∈ line[ℝ, q1, p] ∧
          u2 ∈ line[ℝ, q2, p] ∧ v2 ∈ line[ℝ, q2, p] ∧
          u3 ∈ line[ℝ, q3, p] ∧ v3 ∈ line[ℝ, q3, p] ∧
          ({q1, q2, q3, p, u1, v1, u2, v2, u3, v3} : Finset ℝ²).card = 10) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      (W'.card : ℝ) < (η / 7) * (V.card : ℝ)

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma two_pts_collinear (a b : ℝ²) : Collinear ℝ ({a, b} : Set ℝ²) := by
  rw [collinear_iff_of_mem (Set.mem_insert a {b})]
  refine ⟨b - a, fun p hp => ?_⟩
  rcases Set.mem_insert_iff.mp hp with rfl | hpb
  · exact ⟨0, by simp⟩
  · rw [Set.mem_singleton_iff.mp hpb]
    exact ⟨1, by simp⟩

lemma noncollinear_triple_ne {a b c : ℝ²} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hnc
    have heq : ({a, a, c} : Set ℝ²) = {a, c} := by ext x; simp
    rw [heq]; exact two_pts_collinear a c
  · rintro rfl
    apply hnc
    have heq : ({a, b, b} : Set ℝ²) = {a, b} := by ext x; simp
    rw [heq]; exact two_pts_collinear a b
  · rintro rfl
    apply hnc
    have heq : ({c, b, c} : Set ℝ²) = {c, b} := by ext x; simp; tauto
    rw [heq]; exact two_pts_collinear c b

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

lemma double_count_four_lines {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (∑ p ∈ T, (B.filter (fun L => p ∈ L)).card) = 4 * B.card := by
  have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := T) (t := B) (r := fun p L => p ∈ L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
  have h4 : ∀ L ∈ B, (T.filter (fun p => p ∈ L)).card = 4 :=
    fun L hL => four_points (hB L hL)
  calc
    (∑ p ∈ T, (B.filter (fun L => p ∈ L)).card)
        = ∑ L ∈ B, (T.filter (fun p => p ∈ L)).card := by convert hb
    _ = ∑ _L ∈ B, 4 := Finset.sum_congr rfl h4
    _ = 4 * B.card := by simp [mul_comm]

/-- Each focal ray `line[ℝ, q, p]` (`q ∈ V \ W`) meets `W` in at most `3` points. -/
lemma focal_ray_fiber_le_three {V W : Finset ℝ²} {q p : ℝ²}
    (hWV : W ⊆ V) (hqV : q ∈ V) (hqW : q ∉ W)
    (hL4 : line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (W.filter (fun r => line[ℝ, q, r] = line[ℝ, q, p])).card ≤ 3 := by
  have hgen : ∀ (inst : DecidablePred (fun r : ℝ² => line[ℝ, q, r] = line[ℝ, q, p])),
      (@Finset.filter ℝ² _ inst W).card ≤ 3 := by
    intro inst
    have hq_mem : q ∈ V.filter (fun x => x ∈ line[ℝ, q, p]) :=
      Finset.mem_filter.mpr ⟨hqV, left_mem_affineSpan_pair ℝ q p⟩
    have hsub : @Finset.filter ℝ² _ inst W ⊆ (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q := by
      intro r hr
      obtain ⟨hrW, hrL_eq⟩ := (@Finset.mem_filter _ _ inst W r).mp hr
      have hrq : r ≠ q := fun heq => hqW (heq ▸ hrW)
      have hrL : r ∈ line[ℝ, q, p] := hrL_eq ▸ right_mem_affineSpan_pair ℝ q r
      exact Finset.mem_erase.mpr ⟨hrq, Finset.mem_filter.mpr ⟨hWV hrW, hrL⟩⟩
    have hc4 := four_points hL4
    have h1 := Finset.card_erase_add_one hq_mem
    have hle := Finset.card_le_card hsub
    omega
  exact hgen _

/-- Two focal rays `line[ℝ, a, p]` and `line[ℝ, b, p]` (`a ≠ b`, `p ∉ line[ℝ, a, b]`) meet only at `p`. -/
lemma focal_rays_inter_eq_apex {V : Finset ℝ²} {a b p x : ℝ²}
    (hab : a ≠ b) (hp_off : p ∉ line[ℝ, a, b])
    (hLa : line[ℝ, a, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hLb : line[ℝ, b, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hx1 : x ∈ line[ℝ, a, p]) (hx2 : x ∈ line[ℝ, b, p]) : x = p := by
  by_contra hxp
  have e1 : line[ℝ, x, p] = line[ℝ, a, p] :=
    line_through hLa hx1 (right_mem_affineSpan_pair ℝ a p) hxp
  have e2 : line[ℝ, x, p] = line[ℝ, b, p] :=
    line_through hLb hx2 (right_mem_affineSpan_pair ℝ b p) hxp
  have hb_La : b ∈ line[ℝ, a, p] := e1 ▸ e2.symm ▸ left_mem_affineSpan_pair ℝ b p
  have e_ab : line[ℝ, a, b] = line[ℝ, a, p] :=
    line_through hLa (left_mem_affineSpan_pair ℝ a p) hb_La hab
  exact hp_off (e_ab.symm ▸ right_mem_affineSpan_pair ℝ a p)

/-- Ten-point Desargues star around any web point `p ∈ W`. -/
lemma desargues_ten_point_star {V : Finset ℝ²} {q1 q2 q3 p : ℝ²}
    (hq1V : q1 ∈ V) (hq2V : q2 ∈ V) (hq3V : q3 ∈ V) (hpV : p ∈ V)
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²))
    (hp12 : p ∉ line[ℝ, q1, q2]) (hp23 : p ∉ line[ℝ, q2, q3]) (hp31 : p ∉ line[ℝ, q3, q1])
    (hL1 : line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hL2 : line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hL3 : line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∃ u1 v1 u2 v2 u3 v3 : ℝ²,
      u1 ∈ V ∧ v1 ∈ V ∧ u2 ∈ V ∧ v2 ∈ V ∧ u3 ∈ V ∧ v3 ∈ V ∧
      u1 ∈ line[ℝ, q1, p] ∧ v1 ∈ line[ℝ, q1, p] ∧
      u2 ∈ line[ℝ, q2, p] ∧ v2 ∈ line[ℝ, q2, p] ∧
      u3 ∈ line[ℝ, q3, p] ∧ v3 ∈ line[ℝ, q3, p] ∧
      ({q1, q2, q3, p, u1, v1, u2, v2, u3, v3} : Finset ℝ²).card = 10 := by
  obtain ⟨hq12, hq23, hq31⟩ := noncollinear_triple_ne hnc
  have hpq1 : p ≠ q1 := fun h => hp12 (h ▸ left_mem_affineSpan_pair ℝ q1 q2)
  have hpq2 : p ≠ q2 := fun h => hp23 (h ▸ left_mem_affineSpan_pair ℝ q2 q3)
  have hpq3 : p ≠ q3 := fun h => hp31 (h ▸ left_mem_affineSpan_pair ℝ q3 q1)
  have hsat : ∀ (q : ℝ²) (hqV : q ∈ V) (hpq : p ≠ q)
      (hLq : line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)),
      ∃ u v : ℝ², u ∈ V ∧ v ∈ V ∧ u ∈ line[ℝ, q, p] ∧ v ∈ line[ℝ, q, p] ∧
        u ≠ v ∧ u ≠ p ∧ v ≠ p ∧ u ≠ q ∧ v ≠ q := by
    intro q hqV hpq hLq
    let S0 := V.filter (fun x => x ∈ line[ℝ, q, p])
    have hpS0 : p ∈ S0 := Finset.mem_filter.mpr ⟨hpV, right_mem_affineSpan_pair ℝ q p⟩
    have hq_er : q ∈ S0.erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_filter.mpr ⟨hqV, left_mem_affineSpan_pair ℝ q p⟩⟩
    have hc4 : S0.card = 4 := four_points hLq
    have hc3 : (S0.erase p).card = 3 := by
      have := Finset.card_erase_add_one hpS0; omega
    have hc2 : ((S0.erase p).erase q).card = 2 := by
      have := Finset.card_erase_add_one hq_er; omega
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hc2
    have hu_m : u ∈ (S0.erase p).erase q := by rw [heq]; simp
    have hv_m : v ∈ (S0.erase p).erase q := by rw [heq]; simp
    obtain ⟨huq, hu_ep⟩ := Finset.mem_erase.mp hu_m
    obtain ⟨hup, huS0⟩ := Finset.mem_erase.mp hu_ep
    obtain ⟨hvq, hv_ep⟩ := Finset.mem_erase.mp hv_m
    obtain ⟨hvp, hvS0⟩ := Finset.mem_erase.mp hv_ep
    exact ⟨u, v, (Finset.mem_filter.mp huS0).1, (Finset.mem_filter.mp hvS0).1,
      (Finset.mem_filter.mp huS0).2, (Finset.mem_filter.mp hvS0).2,
      huv, hup, hvp, huq, hvq⟩
  obtain ⟨u1, v1, hu1V, hv1V, hu1L, hv1L, huv1, hu1p, hv1p, hu1q1, hv1q1⟩ := hsat q1 hq1V hpq1 hL1
  obtain ⟨u2, v2, hu2V, hv2V, hu2L, hv2L, huv2, hu2p, hv2p, hu2q2, hv2q2⟩ := hsat q2 hq2V hpq2 hL2
  obtain ⟨u3, v3, hu3V, hv3V, hu3L, hv3L, huv3, hu3p, hv3p, hu3q3, hv3q3⟩ := hsat q3 hq3V hpq3 hL3
  have hq2_not_L1 : q2 ∉ line[ℝ, q1, p] := fun h =>
    hp12 ((line_through hL1 (left_mem_affineSpan_pair ℝ q1 p) h hq12).symm ▸
      right_mem_affineSpan_pair ℝ q1 p)
  have hq3_not_L1 : q3 ∉ line[ℝ, q1, p] := fun h =>
    hp31 ((line_through hL1 h (left_mem_affineSpan_pair ℝ q1 p) hq31).symm ▸
      right_mem_affineSpan_pair ℝ q1 p)
  have hq3_not_L2 : q3 ∉ line[ℝ, q2, p] := fun h =>
    hp23 ((line_through hL2 (left_mem_affineSpan_pair ℝ q2 p) h hq23).symm ▸
      right_mem_affineSpan_pair ℝ q2 p)
  have hq1_not_L2 : q1 ∉ line[ℝ, q2, p] := fun h =>
    hp12 ((line_through hL2 h (left_mem_affineSpan_pair ℝ q2 p) hq12).symm ▸
      right_mem_affineSpan_pair ℝ q2 p)
  have hq1_not_L3 : q1 ∉ line[ℝ, q3, p] := fun h =>
    hp31 ((line_through hL3 (left_mem_affineSpan_pair ℝ q3 p) h hq31).symm ▸
      right_mem_affineSpan_pair ℝ q3 p)
  have hq2_not_L3 : q2 ∉ line[ℝ, q3, p] := fun h =>
    hp23 ((line_through hL3 h (left_mem_affineSpan_pair ℝ q3 p) hq23).symm ▸
      right_mem_affineSpan_pair ℝ q3 p)
  let A0 : Finset ℝ² := {q1, q2, q3, p}
  let S1 : Finset ℝ² := {u1, v1}
  let S2 : Finset ℝ² := {u2, v2}
  let S3 : Finset ℝ² := {u3, v3}
  have hA0_card : A0.card = 4 := by
    dsimp [A0]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hpq3.symm]
    · simp [hq23, hpq2.symm]
    · simp [hq12, hq31.symm, hpq1.symm]
  have hS1_card : S1.card = 2 := Finset.card_pair huv1
  have hS2_card : S2.card = 2 := Finset.card_pair huv2
  have hS3_card : S3.card = 2 := Finset.card_pair huv3
  have hd_A0_S1 : Disjoint A0 S1 := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · simp only [A0, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hu1q1, fun h => hq2_not_L1 (h ▸ hu1L), fun h => hq3_not_L1 (h ▸ hu1L), hu1p⟩
    · rw [Finset.mem_singleton.mp hxv]
      simp only [A0, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hv1q1, fun h => hq2_not_L1 (h ▸ hv1L), fun h => hq3_not_L1 (h ▸ hv1L), hv1p⟩
  have hd_A0_S2 : Disjoint A0 S2 := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · simp only [A0, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hq1_not_L2 (h ▸ hu2L), hu2q2, fun h => hq3_not_L2 (h ▸ hu2L), hu2p⟩
    · rw [Finset.mem_singleton.mp hxv]
      simp only [A0, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hq1_not_L2 (h ▸ hv2L), hv2q2, fun h => hq3_not_L2 (h ▸ hv2L), hv2p⟩
  have hd_A0_S3 : Disjoint A0 S3 := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · simp only [A0, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hq1_not_L3 (h ▸ hu3L), fun h => hq2_not_L3 (h ▸ hu3L), hu3q3, hu3p⟩
    · rw [Finset.mem_singleton.mp hxv]
      simp only [A0, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hq1_not_L3 (h ▸ hv3L), fun h => hq2_not_L3 (h ▸ hv3L), hv3q3, hv3p⟩
  have hS1_mem : ∀ x ∈ S1, x ∈ line[ℝ, q1, p] ∧ x ≠ p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact ⟨hu1L, hu1p⟩
    · rw [Finset.mem_singleton.mp hxv]; exact ⟨hv1L, hv1p⟩
  have hS2_mem : ∀ x ∈ S2, x ∈ line[ℝ, q2, p] ∧ x ≠ p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact ⟨hu2L, hu2p⟩
    · rw [Finset.mem_singleton.mp hxv]; exact ⟨hv2L, hv2p⟩
  have hS3_mem : ∀ x ∈ S3, x ∈ line[ℝ, q3, p] ∧ x ≠ p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact ⟨hu3L, hu3p⟩
    · rw [Finset.mem_singleton.mp hxv]; exact ⟨hv3L, hv3p⟩
  have hd_S1_S2 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (hS1_mem x hx1).2
      (focal_rays_inter_eq_apex hq12 hp12 hL1 hL2 (hS1_mem x hx1).1 (hS2_mem x hx2).1)
  have hd_S2_S3 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    exact (hS2_mem x hx2).2
      (focal_rays_inter_eq_apex hq23 hp23 hL2 hL3 (hS2_mem x hx2).1 (hS3_mem x hx3).1)
  have hd_S3_S1 : Disjoint S3 S1 := by
    rw [Finset.disjoint_left]
    intro x hx3 hx1
    exact (hS3_mem x hx3).2
      (focal_rays_inter_eq_apex hq31 hp31 hL3 hL1 (hS3_mem x hx3).1 (hS1_mem x hx1).1)
  have hunion_eq : ({q1, q2, q3, p, u1, v1, u2, v2, u3, v3} : Finset ℝ²) =
      ((A0 ∪ S1) ∪ S2) ∪ S3 := by
    ext x
    simp only [A0, S1, S2, S3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have h10 : (((A0 ∪ S1) ∪ S2) ∪ S3).card = 10 := by
    have d1 : Disjoint (A0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd_A0_S2, hd_S1_S2⟩
    have d2 : Disjoint ((A0 ∪ S1) ∪ S2) S3 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd_A0_S3, hd_S3_S1.symm⟩, hd_S2_S3⟩
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
      Finset.card_union_of_disjoint hd_A0_S1, hA0_card, hS1_card, hS2_card, hS3_card]
  exact ⟨u1, v1, u2, v2, u3, v3, hu1V, hv1V, hu2V, hv2V, hu3V, hv3V,
    hu1L, hv1L, hu2L, hv2L, hu3L, hv3L, (congrArg Finset.card hunion_eq).trans h10⟩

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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5.H2 := by
  intro h1 h2 η hη
  by_cases hη_big : 1 / 3 ≤ η
  · -- Unconditional star-pencil contradiction around q1 for η ≥ 1 / 3
    refine ⟨0, fun V W _ _ _ q1 _ _ hq1V _ _ _ hW _ _ _ hP1_ge _ _ _ => ?_⟩
    exfalso
    let P1 := W.image (fun p => line[ℝ, q1, p])
    have hP1_star : ∀ L ∈ P1, q1 ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      intro L hL
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨left_mem_affineSpan_pair ℝ q1 p, (hW p hpW).2.2.2.1⟩
    have hpack : 3 * P1.card ≤ V.card - 1 := star_three_packing hq1V hP1_star
    have hV1 : 1 ≤ V.card := Finset.card_pos.mpr ⟨q1, hq1V⟩
    have hpack_lt : 3 * P1.card < V.card := by omega
    have hpack_r : 3 * (P1.card : ℝ) < (V.card : ℝ) := by exact_mod_cast hpack_lt
    change η * (V.card : ℝ) ≤ (P1.card : ℝ) at hP1_ge
    nlinarith
  · push Not at hη_big
    obtain ⟨N₀, hcore⟩ := h2 η hη hη_big
    refine ⟨N₀, fun V W hVN₀ hWV hnc q1 q2 q3 hq1V hq2V hq3V hnc_q hW d12 d23 d31 _ _ _ hdeg => ?_⟩
    by_contra! hW_ge
    have hq1W : q1 ∉ W := fun h => (hW q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
    have hq2W : q2 ∉ W := fun h => (hW q2 h).2.1 (left_mem_affineSpan_pair ℝ q2 q3)
    have hq3W : q3 ∉ W := fun h => (hW q3 h).2.2.1 (left_mem_affineSpan_pair ℝ q3 q1)
    have hcap : ∀ p ∈ W,
        (W.filter (fun r => line[ℝ, q1, r] = line[ℝ, q1, p])).card ≤ 3 ∧
        (W.filter (fun r => line[ℝ, q2, r] = line[ℝ, q2, p])).card ≤ 3 ∧
        (W.filter (fun r => line[ℝ, q3, r] = line[ℝ, q3, p])).card ≤ 3 := fun p hp =>
      ⟨focal_ray_fiber_le_three hWV hq1V hq1W (hW p hp).2.2.2.1,
       focal_ray_fiber_le_three hWV hq2V hq2W (hW p hp).2.2.2.2.1,
       focal_ray_fiber_le_three hWV hq3V hq3W (hW p hp).2.2.2.2.2⟩
    obtain ⟨W', hW'W, hW_le_7, hinj1, hinj2, hinj3⟩ := h1 W
      (fun r => line[ℝ, q1, r]) (fun r => line[ℝ, q2, r]) (fun r => line[ℝ, q3, r]) hcap
    let B : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite V).toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      fun L => Set.Finite.mem_toFinset _
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hB_iff L).mp hL
    have hp_degB : ∀ p ∈ W, η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      obtain ⟨A, hAcard, hAmem⟩ := hdeg p hp
      have hsub : A ⊆ B.filter (fun L => p ∈ L) := fun L hLA =>
        Finset.mem_filter.mpr ⟨(hB_iff L).mpr (hAmem L hLA).2, (hAmem L hLA).1⟩
      exact hAcard.trans (by exact_mod_cast Finset.card_le_card hsub)
    have hB_dense : (η ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      have hsum_eq : 4 * (B.card : ℝ) = ∑ p ∈ V, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast (double_count_four_lines hB_mem).symm
      have hsub_sum : ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
          ∑ p ∈ V, ((B.filter (fun L => p ∈ L)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hWV (fun _ _ _ => Nat.cast_nonneg _)
      have hW_sum : (W.card : ℝ) * (η * (V.card : ℝ)) ≤
          ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
        calc
          (W.card : ℝ) * (η * (V.card : ℝ)) = ∑ _p ∈ W, (η * (V.card : ℝ)) := by simp
          _ ≤ ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum hp_degB
      have hprod : (η * (V.card : ℝ)) * (η * (V.card : ℝ)) ≤
          (W.card : ℝ) * (η * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hW_ge (by positivity)
      nlinarith
    have hpair : 12 * B.card ≤ V.card * (V.card - 1) := four_lines_pair_packing hB_mem
    have hW'_props : ∀ p ∈ W',
        p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ B ∧ line[ℝ, q2, p] ∈ B ∧ line[ℝ, q3, p] ∈ B ∧
        η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ V.card - 1 ∧
        ∃ u1 v1 u2 v2 u3 v3 : ℝ²,
          u1 ∈ V ∧ v1 ∈ V ∧ u2 ∈ V ∧ v2 ∈ V ∧ u3 ∈ V ∧ v3 ∈ V ∧
          u1 ∈ line[ℝ, q1, p] ∧ v1 ∈ line[ℝ, q1, p] ∧
          u2 ∈ line[ℝ, q2, p] ∧ v2 ∈ line[ℝ, q2, p] ∧
          u3 ∈ line[ℝ, q3, p] ∧ v3 ∈ line[ℝ, q3, p] ∧
          ({q1, q2, q3, p, u1, v1, u2, v2, u3, v3} : Finset ℝ²).card = 10 := by
      intro p hpW'
      have hpW := hW'W hpW'
      have hpV := hWV hpW
      obtain ⟨hp12, hp23, hp31, hL1, hL2, hL3⟩ := hW p hpW
      refine ⟨hp12, hp23, hp31, (hB_iff _).mpr hL1, (hB_iff _).mpr hL2, (hB_iff _).mpr hL3,
        hp_degB p hpW,
        star_three_packing hpV (fun L hL =>
          ⟨(Finset.mem_filter.mp hL).2, (hB_iff L).mp (Finset.mem_filter.mp hL).1⟩),
        desargues_ten_point_star hq1V hq2V hq3V hpV hnc_q hp12 hp23 hp31 hL1 hL2 hL3⟩
    have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hd => four_lines_le_deg_of_deg_le_three hB_mem hP le_rfl hd
    have hlt := hcore V W' B q1 q2 q3 hVN₀ (hW'W.trans hWV) hnc hq1V hq2V hq3V hnc_q
      (fun h => hq1W (hW'W h)) (fun h => hq2W (hW'W h)) (fun h => hq3W (hW'W h))
      hB_iff hB_dense hpair hinj1 hinj2 hinj3
      (d12.mono (Finset.image_subset_image hW'W) (Finset.image_subset_image hW'W))
      (d23.mono (Finset.image_subset_image hW'W) (Finset.image_subset_image hW'W))
      (d31.mono (Finset.image_subset_image hW'W) (Finset.image_subset_image hW'W))
      hW'_props hbezout
    have hW_7_r : (W.card : ℝ) ≤ 7 * (W'.card : ℝ) := by exact_mod_cast hW_le_7
    linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R6
