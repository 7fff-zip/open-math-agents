import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10

/-!
# Four-point lines meeting a matching between two pencils

The finite packing problem uses only a linear four-uniform incidence system.
The remaining planar estimate counts lines that meet exactly one matched
centre and avoid both pivots.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2

open EuclideanGeometry
open scoped Classical

/- In a linear four-uniform incidence system, a point on t blocks has
3t distinct neighbours. Counting ordered neighbours on different blocks
gives two fixed pivots with a positive fraction of common neighbours.
At each such centre the two blocks contain five points after deleting
the pivots. Each of those points occurs in at most six candidate pairs
of blocks, since a block through a pivot has only three other points.
Greedy selection gives disjoint five-point sets. Thinning this selection
gives the upper size bound as well. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K N : ℕ, ∀ (P D : Type) (join : P → P → D)
    (r : P → D → Prop) (V : Finset P) (A : Finset D) (n : ℕ), N ≤ n →
    V.Nonempty → V.card ≤ n →
    (∀ L ∈ A, (V.filter (fun p => r p L)).card = 4) →
    (∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, r p L → r q L → join p q = L) →
    (∀ p ∈ V, n ≤ d * (A.filter (r p)).card) →
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∃ W ⊆ V,
      n ≤ K * W.card ∧ 4 * d * W.card ≤ n ∧
      (∀ p ∈ W, p ≠ x ∧ p ≠ y ∧ join x p ≠ join y p ∧
        join x p ∈ A ∧ join y p ∈ A ∧
        r x (join x p) ∧ r p (join x p) ∧ r y (join y p) ∧ r p (join y p)) ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → ∀ z ∈ V, z ≠ x → z ≠ y →
        (r z (join x p) ∨ r z (join y p)) →
        ¬ r z (join x q) ∧ ¬ r z (join y q))

/- The geometric problem concerns a partial matching between two pencils.
Each matched pair gives a centre and four private support points. Count
only four-point lines away from both pivots with exactly one centre.
Only the centres need witnesses from the small anchor set. -/
def H2 : Prop :=
  ∀ k C : ℕ, ∃ N : ℕ, ∀ T B W : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → W ⊆ T \ B →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ W, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ e ∈ B,
      a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,e]) →
    ∀ x ∈ T \ B, ∀ y ∈ T \ B, x ≠ y →
    (∀ p ∈ W, p ≠ x ∧ p ≠ y ∧ line[ℝ,x,p] ≠ line[ℝ,y,p] ∧
      line[ℝ,x,p] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ,y,p] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ p ∈ W, ∀ q ∈ W, p ≠ q → ∀ z ∈ T, z ≠ x → z ≠ y →
      (z ∈ line[ℝ,x,p] ∨ z ∈ line[ℝ,y,p]) →
      z ∉ line[ℝ,x,q] ∧ z ∉ line[ℝ,y,q]) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ x ∉ L ∧ y ∉ L ∧
        (W.filter (fun p => p ∈ L)).card = 1) →
      k * F.card < T.card ^ 2

lemma line_eq {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : line[ℝ,p,q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

lemma trace_eq {T U : Finset ℝ²} (hUT : U ⊆ T) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (h4 : (U.filter (fun p => p ∈ L)).card = 4) :
    U.filter (fun p => p ∈ L) = T.filter (fun p => p ∈ L) := by
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hUT)
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [h4, ← Set.ncard_coe_finset, he, hL.2]

/- Each excluded line of the pencil at p passes through some other centre
or one of the two pivots, and is determined by that second point. -/
lemma isolate {T W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {p x y : ℝ²} (hp : p ∈ W) (hx : p ≠ x) (hy : p ≠ y) :
    (A.filter (fun L => p ∈ L)).card ≤
      (A.filter (fun L => p ∈ L ∧ x ∉ L ∧ y ∉ L ∧
        (W.filter (fun z => z ∈ L)).card = 1)).card + (W.card + 2) := by
  let good := A.filter (fun L => p ∈ L ∧ x ∉ L ∧ y ∉ L ∧
    (W.filter (fun z => z ∈ L)).card = 1)
  let bad := (insert x (insert y W)).image (fun z => line[ℝ,p,z])
  have cover : A.filter (fun L => p ∈ L) ⊆ good ∪ bad := by
    intro L hL
    obtain ⟨hLA,hpL⟩ := Finset.mem_filter.mp hL
    by_cases h : x ∉ L ∧ y ∉ L ∧ (W.filter (fun z => z ∈ L)).card = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLA,hpL,h⟩)
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    by_cases hxL : x ∈ L
    · exact ⟨x, by simp, line_eq (hA L hLA) hpL hxL hx⟩
    by_cases hyL : y ∈ L
    · exact ⟨y, by simp, line_eq (hA L hLA) hpL hyL hy⟩
    have hpm : p ∈ W.filter (fun z => z ∈ L) := Finset.mem_filter.mpr ⟨hp,hpL⟩
    have hne : W.filter (fun z => z ∈ L) ≠ {p} := by
      intro he
      exact h ⟨hxL,hyL,by simp [he]⟩
    have hnsub : ¬ W.filter (fun z => z ∈ L) ⊆ {p} :=
      fun hsub => hne (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hpm))
    obtain ⟨q,hq,hqp⟩ := Finset.not_subset.mp hnsub
    obtain ⟨hqW,hqL⟩ := Finset.mem_filter.mp hq
    exact ⟨q, by simp [hqW], line_eq (hA L hLA) hpL hqL (by simpa [eq_comm] using hqp)⟩
  have hbad : bad.card ≤ W.card + 2 := calc
    bad.card ≤ (insert x (insert y W)).card := Finset.card_image_le
    _ ≤ W.card + 2 := by
      have := Finset.card_insert_le x (insert y W)
      have := Finset.card_insert_le y W
      omega
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hbad _))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10.H2 := by
  intro packing sparse s C hs
  let d := 4 * s
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K,N,hpack⟩ := packing d hd
  obtain ⟨M,hsparse⟩ := sparse (2 * d * K) C
  refine ⟨max (max N M) (8*d), ?_⟩
  intro T B U hn hnc hBT hUB _ hbudget _ hgen A hA hdeg
  have hnN : N ≤ T.card := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have hnM : M ≤ T.card := (le_max_right ..).trans ((le_max_left ..).trans hn)
  have hn8 : 8*d ≤ T.card := (le_max_right ..).trans hn
  have hUT : U ⊆ T := hUB.trans Finset.sdiff_subset
  by_cases hU : U.Nonempty
  · obtain ⟨x,hx,y,hy,hxy,W,hWU,hsize,hthin,harms,hprivate⟩ :=
      hpack ℝ² (AffineSubspace ℝ ℝ²) (fun p q => line[ℝ,p,q]) (fun p L => p ∈ L)
        U A T.card hnN hU (Finset.card_le_card hUT) (fun L hL => (hA L hL).2)
        (fun _ _ _ _ hpq L hL hp hq => line_eq (hA L hL).1 hp hq hpq) hdeg
    let F := A.filter (fun L => x ∉ L ∧ y ∉ L ∧ (W.filter (fun p => p ∈ L)).card = 1)
    have hF (L) (hL : L ∈ F) := Finset.mem_filter.mp hL
    have bound := hsparse T B W hnM hnc hBT (hWU.trans hUB) hbudget
      (fun p hp => hgen p (hWU hp)) x (hUB hx) y (hUB hy) hxy
      (fun p hp => by
        obtain ⟨a,b,c,e,f,_⟩ := harms p hp
        exact ⟨a,b,c,(hA _ e).1,(hA _ f).1⟩)
      (fun p hp q hq hpq z hz hzx hzy hzL => by
        have memU (L) (hL : L ∈ A) (hzL' : z ∈ L) : z ∈ U := by
          have hm := Finset.mem_filter.mpr ⟨hz,hzL'⟩
          rw [← trace_eq hUT (hA L hL).1 (hA L hL).2] at hm
          exact (Finset.mem_filter.mp hm).1
        obtain ⟨_,_,_,ha,hb,_⟩ := harms p hp
        exact hprivate p hp q hq hpq z (hzL.elim (memU _ ha) (memU _ hb)) hzx hzy hzL)
      F (fun L hL => ⟨(hA L (hF L hL).1).1,(hF L hL).2⟩)
    have per (p) (hp : p ∈ W) :
        T.card ≤ 2*d*(F.filter (fun L => p ∈ L)).card := by
      have cut := isolate (fun L hL => (hA L hL).1) hp (harms p hp).1 (harms p hp).2.1
      have he : A.filter (fun L => p ∈ L ∧ x ∉ L ∧ y ∉ L ∧
          (W.filter (fun z => z ∈ L)).card = 1) = F.filter (fun L => p ∈ L) := by
        ext L
        simp [F, and_comm, and_left_comm, and_assoc]
      rw [he] at cut
      have hc := (hdeg p (hWU hp)).trans (Nat.mul_le_mul_left d cut)
      change T.card ≤ d * _ at hc
      nlinarith only [hc,hthin,hn8]
    have incid : ∑ p ∈ W, (F.filter (fun L => p ∈ L)).card = F.card := calc
      _ = ∑ L ∈ F, (W.filter (fun p => p ∈ L)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      _ = ∑ _L ∈ F, 1 := Finset.sum_congr rfl (fun L hL => (hF L hL).2.2.2)
      _ = _ := by simp
    have lower := Finset.sum_le_sum per
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, incid] at lower
    have impossible : T.card ^ 2 ≤ 2*d*K*F.card := calc
      _ = T.card * T.card := sq _
      _ ≤ (K * W.card) * T.card := Nat.mul_le_mul_right _ hsize
      _ = K * (W.card * T.card) := Nat.mul_assoc ..
      _ ≤ K * (2*d*F.card) := Nat.mul_le_mul_left K lower
      _ = _ := by ring
    omega
  · have hAe : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro L hL
      simpa [Finset.not_nonempty_iff_eq_empty.mp hU] using (hA L hL).2
    rw [hAe, Finset.card_empty, Nat.mul_zero]
    have ht : 0 < T.card := by omega
    positivity

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R2
