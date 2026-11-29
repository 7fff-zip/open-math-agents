import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2
import Mathlib

/-!
# Thinning doubly anchored point configurations

Mark the points independently with probability `1/q` and remove every marked point sharing an
anchor secant with another marked point. Four-point lines have no internal conflict. A conflict
destroying a marked line therefore requires a fifth mark. The finite counting argument gives
`q * |A| ≤ q^5 * |G| + 2 * |B|^2 * |V|`, where every anchor secant meets the retained points
at most once. The proof of `marking_proved` discharges `H1`. The only open input is the
incidence estimate `H2` for those point sets.
-/

-- Credit: @romius

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R2

open EuclideanGeometry Finset
open scoped Classical

private theorem mark_count {α : Type*} [Fintype α] [DecidableEq α] (F : Finset α)
    {q : ℕ} (z : Fin q) :
    (∑ c : α → Fin q, if F ⊆ (univ.filter (fun x => c x = z)) then 1 else 0 : ℕ) =
      q ^ (Fintype.card α-F.card) := by
  classical
  rw [← card_filter]
  have sets : (univ.filter (fun c : α → Fin q => F ⊆ univ.filter (fun x => c x = z))) =
      Fintype.piFinset (fun x : α => if x ∈ F then {z} else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x
      by_cases hx : x ∈ F
      · simpa [hx] using (mem_filter.mp (h hx)).2
      · simp [hx]
    · intro h x hx
      exact mem_filter.mpr ⟨mem_univ _, by simpa [hx] using h x⟩
  rw [sets, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_singleton, card_univ, Fintype.card_fin]
  rw [prod_ite]
  have comp : univ.filter (fun x : α => x ∉ F) = Fᶜ := by ext x; simp
  simp [comp, Finset.card_compl]

/-- An alteration on a finite family of independent four-sets. The error counts a directed
conflict leaving a set. Every such obstruction requires a fifth mark. -/
theorem four_mark_alteration {α ι : Type*} [Fintype α] [DecidableEq α]
    (A : Finset ι) (P : ι → Finset α) (D : α → Finset α)
    (four : ∀ i ∈ A, (P i).card = 4) (free : ∀ i ∈ A, ∀ x ∈ P i, Disjoint (P i) (D x))
    {q : ℕ} (hq : 0 < q) (hn : 5 ≤ Fintype.card α) :
    ∃ W : Finset α, (∀ x ∈ W, Disjoint W (D x)) ∧
      q * A.card ≤ q ^ 5 * (A.filter (fun i => P i ⊆ W)).card + ∑ i ∈ A, ∑ x ∈ P i, (D x).card := by
  classical
  let z : Fin q := ⟨0, hq⟩
  let M (c : α → Fin q) : Finset α := univ.filter (fun x => c x = z)
  let W (c : α → Fin q) := (M c).filter (fun x => Disjoint (M c) (D x))
  let g (c : α → Fin q) := (A.filter (fun i => P i ⊆ W c)).card
  let hit (F : Finset α) (c : α → Fin q) : ℕ := if F ⊆ M c then 1 else 0
  let keep (i : ι) (c : α → Fin q) : ℕ := if P i ⊆ W c then 1 else 0
  have count (F : Finset α) : ∑ c, hit F c = q ^ (Fintype.card α-F.card) := mark_count F z
  have pointwise (i : ι) (c : α → Fin q) : hit (P i) c ≤ keep i c +
      ∑ x ∈ P i, ∑ y ∈ D x, hit (insert y (P i)) c := by
    by_cases marked : P i ⊆ M c
    · by_cases retained : P i ⊆ W c
      · simp [hit, keep, marked, retained]
      · obtain ⟨x, hx, bad⟩ := Finset.not_subset.mp retained
        have hnd : ¬ Disjoint (M c) (D x) := fun h => bad (mem_filter.mpr ⟨marked hx, h⟩)
        obtain ⟨y, hy, hyD⟩ := Finset.not_disjoint_iff.mp hnd
        have yes : insert y (P i) ⊆ M c := insert_subset hy marked
        have b1 := single_le_sum (f:=fun y => hit (insert y (P i)) c) (by intros; omega) hyD
        have b2 := single_le_sum (f:=fun x => ∑ y ∈ D x, hit (insert y (P i)) c) (by intros; omega) hx
        simp only [hit, yes, if_true] at b1
        simpa only [hit, keep, marked, retained, if_true, if_false, zero_add] using b1.trans b2
    · simp [hit, marked]
  obtain ⟨best, _, maximal⟩ := exists_max_image univ g (show (univ : Finset (α → Fin q)).Nonempty from ⟨fun _ => z, mem_univ _⟩)
  refine ⟨W best, fun x hx => (mem_filter.mp hx).2.mono_left (filter_subset _ _), ?_⟩
  let n := Fintype.card α
  let e := ∑ i ∈ A, ∑ x ∈ P i, (D x).card
  have count4 (i : ι) (hi : i ∈ A) : ∑ c, hit (P i) c = q ^ (n-4) := by rw [count, four i hi]
  have count5 (i : ι) (hi : i ∈ A) (x : α) (hx : x ∈ P i) (y : α) (hy : y ∈ D x) :
      ∑ c, hit (insert y (P i)) c = q ^ (n-5) := by
    have outside : y ∉ P i := fun h => Finset.disjoint_left.mp (free i hi x hx) h hy
    rw [count, card_insert_of_notMem outside, four i hi]
  have kept : ∑ i ∈ A, ∑ c, keep i c ≤ q ^ n * g best := calc
    _ = ∑ c, g c := by
      rw [sum_comm]; apply sum_congr rfl; intro c _; exact (Finset.card_filter _ _).symm
    _ ≤ ∑ _c : α → Fin q, g best := sum_le_sum (fun c hc => maximal c hc)
    _ = _ := by simp [n]
  have errs : ∑ i ∈ A, ∑ c, ∑ x ∈ P i, ∑ y ∈ D x, hit (insert y (P i)) c = e * q ^ (n-5) := by
    unfold e
    rw [sum_mul]
    apply sum_congr rfl; intro i hi
    rw [sum_comm, sum_mul]
    apply sum_congr rfl; intro x hx
    rw [sum_comm]
    simp only [sum_congr rfl (fun y hy => count5 i hi x hx y hy), sum_const, nsmul_eq_mul, Nat.cast_id]
  have total : A.card * q ^ (n-4) ≤ q ^ n * g best + e * q ^ (n-5) := calc
    _ = ∑ i ∈ A, ∑ c, hit (P i) c := by simp only [sum_congr rfl count4, sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ i ∈ A, ∑ c, (keep i c + ∑ x ∈ P i, ∑ y ∈ D x, hit (insert y (P i)) c) :=
      sum_le_sum (fun i _ => sum_le_sum (fun c _ => pointwise i c))
    _ = (∑ i ∈ A, ∑ c, keep i c) + e * q ^ (n-5) := by simp only [sum_add_distrib, errs]
    _ ≤ _ := Nat.add_le_add_right kept _
  have n5 : 5 ≤ n := hn
  have h4 : q ^ (n-4) = q * q ^ (n-5) := by rw [←pow_succ', show n-5 + 1 = n-4 by omega]
  have h0 : q ^ n = q ^ 5 * q ^ (n-5) := by rw [←pow_add, show 5 + (n-5) = n by omega]
  have factor : (q * A.card) * q ^ (n-5) ≤ (q ^ 5 * g best + e) * q ^ (n-5) := by
    rw [h4, h0] at total
    rw [Nat.add_mul]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using total
  exact (Nat.mul_le_mul_right_iff (pow_pos hq (n-5))).mp factor

/-- Marking a finite ground set sparsely preserves four-sets while removing all conflicts. -/
def H1 : Prop := ∀ (α ι : Type) [Fintype α] [DecidableEq α]
    (A : Finset ι) (P : ι → Finset α) (D : α → Finset α),
    (∀ i ∈ A, (P i).card = 4) → (∀ i ∈ A, ∀ x ∈ P i, Disjoint (P i) (D x)) →
    ∀ q : ℕ, 0 < q → 5 ≤ Fintype.card α → ∃ W : Finset α, (∀ x ∈ W, Disjoint W (D x)) ∧
      q * A.card ≤ q ^ 5 * (A.filter (fun i => P i ⊆ W)).card + ∑ i ∈ A, ∑ x ∈ P i, (D x).card

theorem marking_proved : H1 := fun _ _ _ _ A P D four free _ hq hn =>
  four_mark_alteration A P D four free hq hn

/-- The remaining incidence estimate for point sets meeting each anchor secant at most once.
The ambient size bounds the number of points and the square of the number of anchors. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ W B : Finset ℝ²,
    W.card ≤ n → B.card ^ 2 ≤ n → Disjoint W B →
    NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (W.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 1) →
    (∀ p ∈ W, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      (G.card : ℝ) < δ * (n : ℝ) ^ 2

theorem footprint_card {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (rich : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) : (V.filter (fun x => x ∈ L)).card = 4 := by
  have eqset : ((V.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L:Set ℝ²) ∩ V := by
    ext x; simp [and_comm]
  rw [←Set.ncard_coe_finset, eqset]; exact rich.2

private theorem line_from_two {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {x y : ℝ²}
    (rich : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) :
    line[ℝ, x, y] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := rich
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy ne

private theorem star_cap {V : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (x : ℝ²) :
    (A.filter (fun L => x ∈ L)).card ≤ V.card := by
  classical
  have sub : A.filter (fun L => x ∈ L) ⊆ V.image (fun y => line[ℝ, x, y]) := by
    intro L hL
    obtain ⟨mem, xL⟩ := mem_filter.mp hL
    have hfour := footprint_card (rich L mem)
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < (V.filter (fun x => x ∈ L)).card) x
    exact mem_image.mpr ⟨y, (mem_filter.mp hy).1, line_from_two (rich L mem) xL (mem_filter.mp hy).2 hyx.symm⟩
  exact (card_le_card sub).trans card_image_le

/-- Extract one globally independent point set, still supporting quantitatively many original
four-point lines. Every line through two different anchors now meets it at most once. -/
theorem thin_secants (marking : H1) {V B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (cap : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 2)
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) {q : ℕ} (hq : 0 < q) (hn : 5 ≤ V.card) :
    ∃ W : Finset ℝ², W ⊆ V ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (W.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 1) ∧
      ∃ G ⊆ A, (∀ L ∈ G, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) ∧
        q * A.card ≤ q ^ 5 * G.card + 2 * B.card ^ 2 * V.card := by
  classical
  let P (L : AffineSubspace ℝ ℝ²) : Finset V := (V.filter (fun x => x ∈ L)).subtype (· ∈ V)
  have memP (L : AffineSubspace ℝ ℝ²) (x : V) : x ∈ P L ↔ x.val ∈ L := by simp [P, x.property]
  have cardP (L : AffineSubspace ℝ ℝ²) : (P L).card = (V.filter (fun x => x ∈ L)).card := by
    have e := subtype_map_of_mem (p:=(· ∈ V)) (s:=V.filter (fun x => x ∈ L)) (fun _ h => (mem_filter.mp h).1)
    simpa [P] using congrArg Finset.card e
  let M (e : ℝ² × ℝ²) := P (line[ℝ, e.1, e.2])
  let D (x : V) := (B.offDiag.filter (fun e => x ∈ M e)).biUnion (fun e => (M e).erase x)
  have two (e : ℝ² × ℝ²) (he : e ∈ B.offDiag) : (M e).card ≤ 2 := by
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp he
    exact (cardP _).le.trans (cap e.1 ha e.2 hb hab)
  have four (L : AffineSubspace ℝ ℝ²) (h : L ∈ A) : (P L).card = 4 := (cardP L).trans (footprint_card (rich L h))
  have free (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (x : V) (hx : x ∈ P L) : Disjoint (P L) (D x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hyd
    obtain ⟨e, he, hy'⟩ := mem_biUnion.mp hyd
    obtain ⟨he', xe⟩ := mem_filter.mp he
    obtain ⟨ne, ye⟩ := mem_erase.mp hy'
    have ne' : x.val ≠ y.val := fun h => ne (Subtype.ext h.symm)
    have eqn := line_from_two (rich L hL) ((memP _ _).mp hx) ((memP _ _).mp hy) ne'
    have eqm := affineSpan_pair_eq_of_mem_of_mem_of_ne ((memP _ _).mp xe) ((memP _ _).mp ye) ne'
    have same : P L = M e := congrArg P (eqn.symm.trans eqm)
    have h4 := four L hL; rw [same] at h4; have := two e he'; omega
  have deg (x : V) : (D x).card ≤ (B.offDiag.filter (fun e => x ∈ M e)).card := calc
    _ ≤ ∑ e ∈ B.offDiag.filter (fun e => x ∈ M e), ((M e).erase x).card := card_biUnion_le
    _ ≤ ∑ _e ∈ B.offDiag.filter (fun e => x ∈ M e), 1 := by
      apply sum_le_sum; intro e he
      obtain ⟨he', hx⟩ := mem_filter.mp he
      rw [card_erase_of_mem hx]; have := two e he'; omega
    _ = _ := by simp
  -- An ordered anchor pair accounts for at most two directed conflicts.
  have costs : (∑ x : V, (D x).card) ≤ 2 * B.card ^ 2 := calc
    _ ≤ ∑ x : V, (B.offDiag.filter (fun e => x ∈ M e)).card := sum_le_sum (fun x _ => deg x)
    _ = ∑ e ∈ B.offDiag, (M e).card := by
      have inter (e : ℝ² × ℝ²) : V.attach ∩ M e = M e := inter_eq_right.mpr (fun x _ => mem_attach V x)
      simp_rw [card_filter]; rw [sum_comm]; simp [inter]
    _ ≤ ∑ _e ∈ B.offDiag, 2 := sum_le_sum two
    _ ≤ 2 * B.card ^ 2 := by simp [offDiag_card, pow_two]; omega
  -- A conflict can spoil at most one line for each possible second point on the line.
  have weighted : (∑ L ∈ A, ∑ x ∈ P L, (D x).card) ≤ 2 * B.card ^ 2 * V.card := calc
    _ = ∑ x : V, (A.filter (fun L => x.val ∈ L)).card * (D x).card := by
      have row (L : AffineSubspace ℝ ℝ²) : ∑ x ∈ P L, (D x).card =
          ∑ x : V, if x.val ∈ L then (D x).card else 0 := by
        rw [←sum_filter]; congr 1; ext x; simp [memP]
      simp_rw [row]; rw [sum_comm]
      apply sum_congr rfl; intro x _; rw [←sum_filter]; simp
    _ ≤ ∑ x : V, V.card * (D x).card := sum_le_sum (fun x _ => Nat.mul_le_mul_right _ (star_cap rich x))
    _ = (∑ x : V, (D x).card) * V.card := by rw [←mul_sum, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ costs
  obtain ⟨S, isolated, numerical⟩ := marking V (AffineSubspace ℝ ℝ²) A P D four free q hq (by simpa using hn)
  let W := S.map (Function.Embedding.subtype (· ∈ V))
  have mp (x : V) : x.val ∈ W ↔ x ∈ S := by simp [W]
  have sub : W ⊆ V := by
    intro x hx; obtain ⟨z, _, rfl⟩ := mem_map.mp hx; exact z.property
  refine ⟨W, sub, ?_, A.filter (fun L => P L ⊆ S), filter_subset _ _, ?_, numerical.trans (Nat.add_le_add_left weighted _)⟩
  · intro a ha b hb hab
    by_contra! many
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp many
    obtain ⟨xW, xL⟩ := mem_filter.mp hx; obtain ⟨yW, yL⟩ := mem_filter.mp hy
    let xx : V := ⟨x, sub xW⟩; let yy : V := ⟨y, sub yW⟩
    have hit : yy ∈ D xx := mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, hb, hab⟩,
      (memP _ xx).mpr xL⟩, mem_erase.mpr ⟨fun e => ne (congrArg Subtype.val e.symm), (memP _ yy).mpr yL⟩⟩
    exact disjoint_left.mp (isolated xx ((mp xx).mp xW)) ((mp yy).mp yW) hit
  · intro L hL
    obtain ⟨mem, all⟩ := mem_filter.mp hL
    have members {x : ℝ²} (hx : x ∈ V) (h : x ∈ L) : x ∈ W :=
      (mp ⟨x, hx⟩).mpr (all ((memP _ _).mpr h))
    obtain ⟨⟨a, ha, b, hb, hab, he⟩, hc⟩ := rich L mem
    have aL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
    have bL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
    refine ⟨⟨a, members ha aL, b, members hb bL, hab, he⟩, ?_⟩
    have eqset : (L : Set ℝ²) ∩ (W : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext x; exact ⟨fun h => ⟨h.1, sub h.2⟩, fun h => ⟨h.1, members h.2 h.1⟩⟩
    rw [eqset]; exact hc

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2.H2 := by
  intro marking incidence K η hη
  obtain ⟨q, hq⟩ := exists_nat_gt ((2 * (K:ℝ) + 1)/η)
  have coeff : 2 * (K:ℝ) + 1 < (q:ℝ) * η := (div_lt_iff₀ hη).mp hq
  have qp : (0:ℝ) < q := lt_trans (div_pos (by positivity) hη) hq
  have qp5 : (0:ℝ) < (q:ℝ) ^ 5 := pow_pos qp _
  have kp : (0:ℝ) < (K:ℝ) + 1 := by positivity
  let δ : ℝ := 1/((q:ℝ) ^ 5 * ((K:ℝ) + 1) ^ 2)
  obtain ⟨N, small⟩ := incidence δ (by dsimp [δ]; positivity)
  refine ⟨max N 5, ?_⟩
  intro V B hV disj nc _ budget cap witnesses V0 V1 V2 V3 _ _ _ _ _ _ A size rich _ _
  have five : 5 ≤ V.card := (le_max_right _ _).trans hV
  obtain ⟨W, sub, one, G, _, kept, number⟩ := thin_secants marking cap (fun L h => (rich L h).1)
    (show 0 < q by exact_mod_cast qp) five
  have vn : V.card ≤ (K + 1) * V.card := by rw [Nat.add_mul, one_mul]; omega
  have bn : B.card ^ 2 ≤ (K + 1) * V.card := by rw [Nat.add_mul, one_mul]; omega
  have ncW : NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) :=
    NonCollinearFor.subset (show ((W ∪ B : Finset ℝ²) : Set ℝ²) ⊆ (V ∪ B : Finset ℝ²) from
      Finset.coe_subset.mpr (union_subset_union_left sub)) nc
  have sparse := small ((K + 1) * V.card) (((le_max_left _ _).trans hV).trans vn) W B
    ((card_le_card sub).trans vn) bn (disj.mono_left sub) ncW one (fun p h => witnesses p (sub h)) G kept
  have sg : (G.card : ℝ) < (V.card : ℝ) ^ 2/(q:ℝ) ^ 5 := calc
    _ < δ * (((K:ℝ) + 1) * V.card) ^ 2 := by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using sparse
    _ = _ := by dsimp [δ]; field_simp
  have eg := (lt_div_iff₀ qp5).mp sg
  have upper : (q:ℝ) * A.card ≤ (q:ℝ) ^ 5 * G.card + 2 * (B.card:ℝ) ^ 2 * V.card := by exact_mod_cast number
  have budget' : (B.card:ℝ) ^ 2 ≤ (K:ℝ) * V.card := by exact_mod_cast budget
  have v0 : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have lo := mul_le_mul_of_nonneg_left size qp.le
  have cost := mul_le_mul_of_nonneg_right budget' v0.le
  have gap := mul_lt_mul_of_pos_right coeff (sq_pos_of_pos v0)
  nlinarith

theorem only_incidence_remains (incidence : H2) : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2.H2 :=
  main marking_proved incidence

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R2
