import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3
import Mathlib

/-!
# Restoring a dense geometric Pasch family from Menelaus rows

Formal endpoint contributed by @CodeWhale44 with Codex. The new bridge is in
`OMA.CollinearRows` below. Each eligible base has at least ηn/2 eligible witnesses.
Their disjoint fibers supply at least η²n³/2 triples. The signed area of the three
side points factors as the Menelaus expression times the original triangle's signed
area, so a zero expression gives the geometric transversal incidence.

The curve conclusion for the resulting geometric triples is prior work:
@proxical's reduction (PR #54931), @mijuny's selector proof (PR #60671), and
@sarrazola's Pasch obstruction (PR #63823). The row setup and the determinant
nonvanishing lemma come from @tsik2011-dev's PR #56614.
The organizer accepts only the target reduction and Mathlib imports. The three
registered components are therefore included below with their original source and
license notices, plus distinct theorem names for the two closed sibling proofs.
This dependency has no reliance on the row reduction being proved here.
-/


/- Source: Left to Solve PR #54931, by @proxical. Commit 1e1f9668bb2161581ccdfd73041f0a8fdc6267ed. Modified only to use the shared imports and (where applicable) a distinct local result name. -/

/-!
# Transversal triangles and intercalates

The three sides and the transversal support four triples, one point of each
color per triple. At most two such triples have any given supporting line.
Selecting one triple per line gives a partial Latin square. A configuration
survives when its four entries survive, and they have distinct supporting lines.
The surviving entries form an intercalate: a two-by-two subsquare in which the
two symbols alternate.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- A choice from fibers of size at most two retains at least a sixteenth of
any family of requests prescribing one entry in each of four distinct fibers. -/
def H1 : Prop :=
  ∀ {α β ι : Type} (T : Finset α) (key : α → β) (C : Finset ι)
    (w : C → Fin 4 → α),
    (∀ k, (T.filter (fun t => key t = k)).card ≤ 2) →
    (∀ e j, w e j ∈ T) → (∀ e, Function.Injective (fun j => key (w e j))) →
    ∃ M ⊆ T, Set.InjOn key (M : Set α) ∧ ∃ D ⊆ C,
      C.card ≤ 16 * D.card ∧ ∀ e : C, (e : ι) ∈ D → ∀ j, w e j ∈ M

/-- Curve capture from a cubic number of intercalates in a partial Latin
square whose entries are collinear triples of points of three disjoint colors. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    N ≤ (W1 ∪ W2 ∪ W3).card → NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
    ∀ M D : Finset (W1 × W2 × W3), ExplicitDisjoint M →
    (∀ t ∈ M, (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    η * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ D.card →
    (∀ e ∈ D, e ∉ M ∧ ∃ x : W1, ∃ y : W2, ∃ z : W3,
      (e.1, e.2.1, z) ∈ M ∧ (x, e.2.1, e.2.2) ∈ M ∧
      (e.1, y, e.2.2) ∈ M ∧ (x, y, z) ∈ M) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
        ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

lemma line_cap {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

lemma product_le_two {a b c : ℕ} (h : a + b + c ≤ 4) : a * (b * c) ≤ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  have pairs : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) := by omega
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all <;> omega

lemma rainbow_fiber {W1 W2 W3 : Finset ℝ²} (d12 : Disjoint W1 W2)
    (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (cap : NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²))
    (T : Finset (W1 × W2 × W3))
    (onLine : ∀ t ∈ T, (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)])
    (L : AffineSubspace ℝ ℝ²) :
    (T.filter (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = L)).card ≤ 2 := by
  classical
  let E := T.filter (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = L)
  change E.card ≤ 2
  obtain h | ⟨t, ht⟩ := E.eq_empty_or_nonempty
  · simp [h]
  let A := W1.filter (fun p => p ∈ L)
  let B := W2.filter (fun p => p ∈ L)
  let C := W3.filter (fun p => p ∈ L)
  have ab : Disjoint A B := d12.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have ac : Disjoint A C := d13.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have bc : Disjoint B C := d23.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have bound := line_cap cap (t.1 : ℝ²) (t.2.1 : ℝ²)
  rw [(Finset.mem_filter.mp ht).2, Finset.filter_union, Finset.filter_union] at bound
  change (A ∪ B ∪ C).card ≤ 4 at bound
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac, bc⟩),
    Finset.card_union_of_disjoint ab] at bound
  let coords := fun v : W1 × W2 × W3 => ((v.1 : ℝ²), (v.2.1 : ℝ²), (v.2.2 : ℝ²))
  have incl : Set.MapsTo coords (E : Set _) (↑(A ×ˢ (B ×ˢ C)) : Set _) := by
    intro v hv
    obtain ⟨hvT, hL⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨v.1.property, hL ▸ left_mem_affineSpan_pair ..⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨v.2.1.property, hL ▸ right_mem_affineSpan_pair ..⟩,
        Finset.mem_filter.mpr ⟨v.2.2.property, hL ▸ onLine v hvT⟩⟩⟩
  have inj : Function.Injective coords := by
    intro u v huv
    exact Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (Prod.ext
      (Subtype.ext (congrArg (fun t => t.2.1) huv)) (Subtype.ext (congrArg (fun t => t.2.2) huv)))
  have count := Finset.card_le_card_of_injOn coords incl inj.injOn
  rw [Finset.card_product, Finset.card_product] at count
  exact count.trans (product_le_two bound)

lemma four_keys {β : Type} {k : Fin 4 → β}
    (h01 : k 0 ≠ k 1) (h02 : k 0 ≠ k 2) (h03 : k 0 ≠ k 3)
    (h12 : k 1 ≠ k 2) (h13 : k 1 ≠ k 3) (h23 : k 2 ≠ k 3) : Function.Injective k := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | solve_by_elim [False.elim, Ne.symm]

lemma pasch_sides {a b c x y : ℝ²} (hxb : x ≠ b) (hay : a ≠ y) (hab : a ≠ b)
    (hxc : x ≠ c) (hyc : y ≠ c) (hn : c ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, b, c]) (hy : y ∈ line[ℝ, a, c]) :
    c ∈ line[ℝ, x, b] ∧ c ∈ line[ℝ, a, y] ∧
    Function.Injective (![line[ℝ, a, b], line[ℝ, x, b], line[ℝ, a, y], line[ℝ, x, y]] :
      Fin 4 → AffineSubspace ℝ ℝ²) := by
  have xb : line[ℝ, x, b] = line[ℝ, b, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hx (left_mem_affineSpan_pair ..) hxb
  have ay : line[ℝ, a, y] = line[ℝ, a, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hy hay
  have ab_bc : line[ℝ, a, b] ≠ line[ℝ, b, c] := fun h => hn (h ▸ right_mem_affineSpan_pair ..)
  have ab_ac : line[ℝ, a, b] ≠ line[ℝ, a, c] := fun h => hn (h ▸ right_mem_affineSpan_pair ..)
  have bc_ac : line[ℝ, b, c] ≠ line[ℝ, a, c] := by
    intro h
    exact ab_ac (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..)
      (h ▸ left_mem_affineSpan_pair ℝ b c) hab)
  have xy_ab : line[ℝ, x, y] ≠ line[ℝ, a, b] := by
    intro h
    exact ab_bc (xb.symm.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (h ▸ left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hxb)).symm
  have xy_bc : line[ℝ, x, y] ≠ line[ℝ, b, c] := by
    intro h
    have yc : line[ℝ, y, c] = line[ℝ, a, c] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hy (right_mem_affineSpan_pair ..) hyc
    exact bc_ac ((affineSpan_pair_eq_of_mem_of_mem_of_ne
      (h ▸ right_mem_affineSpan_pair ℝ x y) (right_mem_affineSpan_pair ℝ b c) hyc).symm.trans yc)
  have xy_ac : line[ℝ, x, y] ≠ line[ℝ, a, c] := by
    intro h
    have xc : line[ℝ, x, c] = line[ℝ, b, c] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx (right_mem_affineSpan_pair ..) hxc
    exact bc_ac (xc.symm.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (h ▸ left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hxc))
  refine ⟨xb ▸ right_mem_affineSpan_pair .., ay ▸ right_mem_affineSpan_pair .., ?_⟩
  simpa only [xb, ay] using (four_keys
    (k := ![line[ℝ, a, b], line[ℝ, b, c], line[ℝ, a, c], line[ℝ, x, y]])
    ab_bc ab_ac xy_ab.symm bc_ac xy_bc.symm xy_ac.symm)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro prune capture δ hδ
  obtain ⟨d, c, hc, N, hN⟩ := capture (δ / 16) (by positivity)
  refine ⟨d, c, hc, N, ?_⟩
  intro W1 W2 W3 d12 d13 d23 hsize hcap C hdense hC
  let key := fun t : W1 × W2 × W3 => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]
  let T := Finset.univ.filter (fun t : W1 × W2 × W3 => (t.2.2 : ℝ²) ∈ key t)
  have onLine : ∀ t ∈ T, (t.2.2 : ℝ²) ∈ key t := fun _ ht => (Finset.mem_filter.mp ht).2
  choose x y z hx hy hz ht using fun e : C => (hC e.val e.property).2
  let w := fun e : C => ![(e.val.1, e.val.2.1, z e), (x e, e.val.2.1, e.val.2.2),
    (e.val.1, y e, e.val.2.2), (x e, y e, z e)]
  have sides (e : C) := pasch_sides
    (a := (e.val.1 : ℝ²)) (b := (e.val.2.1 : ℝ²)) (c := (e.val.2.2 : ℝ²))
    (x := (x e : ℝ²)) (y := (y e : ℝ²))
    (fun eq => Finset.disjoint_left.mp d12 (x e).property (eq ▸ e.val.2.1.property))
    (fun eq => Finset.disjoint_left.mp d12 e.val.1.property (eq ▸ (y e).property))
    (fun eq => Finset.disjoint_left.mp d12 e.val.1.property (eq ▸ e.val.2.1.property))
    (fun eq => Finset.disjoint_left.mp d13 (x e).property (eq ▸ e.val.2.2.property))
    (fun eq => Finset.disjoint_left.mp d23 (y e).property (eq ▸ e.val.2.2.property))
    (hC e.val e.property).1 (hx e) (hy e)
  have entries (e : C) (j : Fin 4) : w e j ∈ T := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    fin_cases j
    · exact hz e
    · exact (sides e).1
    · exact (sides e).2.1
    · exact ht e
  have distinct (e : C) : Function.Injective (fun j => key (w e j)) := by
    intro i j hij
    apply @(sides e).2.2 i j
    fin_cases i <;> fin_cases j <;> exact hij
  obtain ⟨M, hMT, hkey, D, hDC, hcount, keep⟩ :=
    prune T key C w (rainbow_fiber d12 d13 d23 hcap T onLine) entries distinct
  have hM : ∀ t ∈ M, (t.2.2 : ℝ²) ∈ key t := fun t ht => onLine t (hMT ht)
  apply hN W1 W2 W3 d12 d13 d23 hsize hcap M D
    (OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.pair_uniqueness d13 d23 hM hkey) hM
  · have hcountR : (C.card : ℝ) ≤ 16 * D.card := by exact_mod_cast hcount
    linarith
  · intro e he
    let i : C := ⟨e, hDC he⟩
    refine ⟨fun h => (hC e i.property).1 (hM e h), x i, y i, z i,
      keep i he 0, keep i he 1, keep i he 2, keep i he 3⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2


/- Source: Left to Solve PR #60671, by @mijuny. Commit ece4eff8381b8ea141afe3e389b4d91efa013c7d. Modified only to use the shared imports and (where applicable) a distinct local result name. -/

namespace E101P54931H1

open scoped BigOperators Classical

theorem h1_sol : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H1 := by
  intro α β ι T key C w hcap hw hdist
  classical
  let K : Finset β := T.image key
  let F : β → Finset α := fun k => T.filter (fun t => key t = k)
  let A₀ : β → Finset α := fun k => if h : (F k).Nonempty then {h.choose} else ∅
  let A₁ : β → Finset α := fun k => if h : (F k).Nonempty then (F k).erase h.choose else ∅
  have hA₀_sub (k : β) : A₀ k ⊆ F k := by
    by_cases h : (F k).Nonempty
    · simp only [A₀, dif_pos h, Finset.singleton_subset_iff]
      exact h.choose_spec
    · simp [A₀, dif_neg h]
  have hA₁_sub (k : β) : A₁ k ⊆ F k := by
    by_cases h : (F k).Nonempty
    · simp only [A₁, dif_pos h]
      exact Finset.erase_subset _ _
    · simp [A₁, dif_neg h]
  have hA₀_card (k : β) : (A₀ k).card ≤ 1 := by
    by_cases h : (F k).Nonempty <;> simp [A₀, h]
  have hA₁_card (k : β) : (A₁ k).card ≤ 1 := by
    by_cases h : (F k).Nonempty
    · simp only [A₁, dif_pos h, Finset.card_erase_of_mem h.choose_spec]
      have hk : (F k).card ≤ 2 := by simpa [F, Finset.filter_congr_decidable] using hcap k
      omega
    · simp [A₁, dif_neg h]
  have hF_cov (k : β) {t : α} (ht : t ∈ F k) (ht1 : t ∉ A₁ k) : t ∈ A₀ k := by
    have hne : (F k).Nonempty := ⟨t, ht⟩
    simp only [A₁, dif_pos hne, Finset.mem_erase, not_and_or, not_ne_iff] at ht1
    simp only [A₀, dif_pos hne, Finset.mem_singleton]
    rcases ht1 with hteq | hnot
    · exact hteq
    · exact (hnot ht).elim
  let sel : Finset β → β → Finset α := fun B k => if k ∈ B then A₁ k else A₀ k
  let M : Finset β → Finset α := fun B => K.biUnion (sel B)
  have hsel_sub (B : Finset β) (k : β) : sel B k ⊆ F k := by
    by_cases hk : k ∈ B <;> simp only [sel, hk, ↓reduceIte]
    · exact hA₁_sub k
    · exact hA₀_sub k
  have hsel_card (B : Finset β) (k : β) : (sel B k).card ≤ 1 := by
    by_cases hk : k ∈ B <;> simp only [sel, hk, ↓reduceIte]
    · exact hA₁_card k
    · exact hA₀_card k
  have hM_sub (B : Finset β) : M B ⊆ T := by
    intro t ht
    obtain ⟨k, _, htk⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp (hsel_sub B k htk)).1
  have hM_inj (B : Finset β) : Set.InjOn key (M B : Set α) := by
    intro t₁ ht₁ t₂ ht₂ hkeq
    obtain ⟨k₁, _, htk₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨k₂, _, htk₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂)
    have hk₁ : key t₁ = k₁ := (Finset.mem_filter.mp (hsel_sub B k₁ htk₁)).2
    have hk₂ : key t₂ = k₂ := (Finset.mem_filter.mp (hsel_sub B k₂ htk₂)).2
    have hk12 : k₁ = k₂ := hk₁.symm.trans (hkeq.trans hk₂)
    subst hk12
    exact Finset.card_le_one.mp (hsel_card B k₁) t₁ htk₁ t₂ htk₂
  let good : Finset β → C → Prop := fun B e => ∀ j : Fin 4, w e j ∈ M B
  let D : Finset β → Finset ι := fun B =>
    (C.attach.filter (fun e => good B e)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hD_sub (B : Finset β) : D B ⊆ C := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
    exact e.property
  have hD_keep (B : Finset β) (e : C) (he : (e : ι) ∈ D B) (j : Fin 4) : w e j ∈ M B := by
    obtain ⟨e', he', hval⟩ := Finset.mem_map.mp he
    have heeq : e' = e := Subtype.ext hval
    subst heeq
    exact (Finset.mem_filter.mp he').2 j
  have hD_card (B : Finset β) : (D B).card = (C.attach.filter (fun e => good B e)).card :=
    Finset.card_map _
  have hfiber (e : C) :
      K.powerset.card ≤ 16 * (K.powerset.filter (fun B => good B e)).card := by
    let S_e : Finset β := Finset.univ.image (fun j : Fin 4 => key (w e j))
    let B_pos : Finset β :=
      (Finset.univ.filter (fun j : Fin 4 => w e j ∈ A₁ (key (w e j)))).image (fun j => key (w e j))
    have hSe_sub : S_e ⊆ K := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image_of_mem key (hw e j)
    have hSe_card : S_e.card = 4 := by
      rw [Finset.card_image_of_injective _ (hdist e), Finset.card_fin]
    have hBpos_sub : B_pos ⊆ S_e := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let f : Finset β → Finset β := fun R => R ∪ B_pos
    have hf_maps : Set.MapsTo f ((K \ S_e).powerset : Set (Finset β))
        ((K.powerset.filter (fun B => good B e)) : Set (Finset β)) := by
      intro R hR
      have hRsub : R ⊆ K \ S_e := Finset.mem_powerset.mp (Finset.mem_coe.mp hR)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset (hRsub.trans Finset.sdiff_subset) (hBpos_sub.trans hSe_sub), ?_⟩
      intro j
      let k := key (w e j)
      have hkK : k ∈ K := Finset.mem_image_of_mem key (hw e j)
      have hkSe : k ∈ S_e := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hknotR : k ∉ R := fun hmem => (Finset.mem_sdiff.mp (hRsub hmem)).2 hkSe
      have hwF : w e j ∈ F k := Finset.mem_filter.mpr ⟨hw e j, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨k, hkK, ?_⟩
      by_cases hw1 : w e j ∈ A₁ k
      · have hkB : k ∈ B_pos :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw1⟩, rfl⟩
        have hkf : k ∈ f R := Finset.mem_union_right R hkB
        simpa [sel, hkf] using hw1
      · have hkf : k ∉ f R := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hknotR h1
          · obtain ⟨j', hj', hkeq⟩ := Finset.mem_image.mp h2
            have hjeq : j' = j := hdist e hkeq
            subst hjeq
            exact hw1 (Finset.mem_filter.mp hj').2
        simpa [sel, hkf] using hF_cov k hwF hw1
    have hf_inj : Set.InjOn f ((K \ S_e).powerset : Set (Finset β)) := by
      intro R₁ hR₁ R₂ hR₂ heq
      dsimp only [f] at heq
      have hR₁sub : R₁ ⊆ K \ S_e := Finset.mem_powerset.mp (Finset.mem_coe.mp hR₁)
      have hR₂sub : R₂ ⊆ K \ S_e := Finset.mem_powerset.mp (Finset.mem_coe.mp hR₂)
      ext x
      constructor
      · intro hx
        have hxnotB : x ∉ B_pos := fun hB => (Finset.mem_sdiff.mp (hR₁sub hx)).2 (hBpos_sub hB)
        have hxu : x ∈ R₂ ∪ B_pos := heq ▸ Finset.mem_union_left B_pos hx
        exact (Finset.mem_union.mp hxu).resolve_right hxnotB
      · intro hx
        have hxnotB : x ∉ B_pos := fun hB => (Finset.mem_sdiff.mp (hR₂sub hx)).2 (hBpos_sub hB)
        have hxu : x ∈ R₁ ∪ B_pos := heq.symm ▸ Finset.mem_union_left B_pos hx
        exact (Finset.mem_union.mp hxu).resolve_right hxnotB
    have hcard_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Finset.card_powerset] at hcard_le
    rw [Finset.card_powerset]
    have hsdiff : (K \ S_e).card + S_e.card = K.card := Finset.card_sdiff_add_card_eq_card hSe_sub
    rw [hSe_card] at hsdiff
    rw [← hsdiff, pow_add]
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    omega
  have hsum_swap :
      ∑ e ∈ C.attach, (K.powerset.filter (fun B => good B e)).card =
        ∑ B ∈ K.powerset, (D B).card := by
    simp_rw [hD_card, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_bound :
      C.card * K.powerset.card ≤ 16 * ∑ B ∈ K.powerset, (D B).card := by
    calc
      C.card * K.powerset.card
        = C.attach.card * K.powerset.card := by rw [Finset.card_attach]
      _ = ∑ _e ∈ C.attach, K.powerset.card := by simp
      _ ≤ ∑ e ∈ C.attach, 16 * (K.powerset.filter (fun B => good B e)).card :=
          Finset.sum_le_sum (fun e _ => hfiber e)
      _ = 16 * ∑ e ∈ C.attach, (K.powerset.filter (fun B => good B e)).card := by
          rw [Finset.mul_sum]
      _ = 16 * ∑ B ∈ K.powerset, (D B).card := by rw [hsum_swap]
  have hex : ∃ B ∈ K.powerset, C.card ≤ 16 * (D B).card := by
    by_contra! hbad
    have hlt : ∑ B ∈ K.powerset, (16 * (D B).card + 1) ≤ ∑ _B ∈ K.powerset, C.card :=
      Finset.sum_le_sum (fun B hB => hbad B hB)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlt
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    rw [Nat.mul_comm K.powerset.card C.card] at hlt
    have hpos : 0 < K.powerset.card := by
      rw [Finset.card_powerset]
      exact pow_pos (by decide) _
    omega
  obtain ⟨B, _, hB⟩ := hex
  exact ⟨M B, hM_sub B, hM_inj B, D B, hD_sub B, hB, hD_keep B⟩

end E101P54931H1

theorem OMA.priorPaschSelector :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H1 :=
  E101P54931H1.h1_sol


/- Source: Left to Solve PR #63823, by @sarrazola. Commit e7375e40e6d1f6df2f511a1355d7edbec6c1bca5. Modified only to use the shared imports and (where applicable) a distinct local result name. -/

/-!
# Sparse geometric Pasch configurations

A present entry in the partial Latin square with h opposite Pasch corners
supplies h choices for each of two independently chosen anchors. Squaring
and averaging puts a quadratic number of present entries in both pencils.
In homogeneous coordinates the two pencil relations calibrate the entries
as incidences of rich homotheties between two fixed point clouds. The
no-five-collinear assumption bounds line intersections in each lifted cloud.

Double counting a pair of source points bounds the number of rich homotheties
linearly. Applying this bound to both orders of a quotient of rich maps,
and using the conjugation identity, produces many rich maps of one slope.
The additive-energy and progression argument then contradicts the line cap.

Related work by @ubuwaits on Erdos101.erdos_101.R2.H1.R1.H2 treats rich
homotheties when compatible representatives are already given. Here the
representatives and homotheties are constructed directly from Pasch configurations.
Related additive estimates appear in Erdos101.erdos_101.R2.H2
(@ubuwaits and @yves-pires). The argument here uses an integer model.

The integer Balog–Szemerédi–Gowers, Ruzsa-modeling and finite Szemerédi
components below retain their source attributions and original license.
-/

/-
The integer Balog–Szemerédi–Gowers and Ruzsa modeling proofs are from
@gdyan2022's merged Erdos787 Sanders proof (commit 7b055793b1).
The finite Szemerédi theorem is from @LDJAI's merged Green32 proof
(commit 6b9974be6a), based on Gabriel Dahia's DensityHalesJewett.
Its attribution and Apache-2.0 license follow below.
-/

/-
Credit: @LDJAI for the application to Green's Problem 32.
The finite Szemerédi proof below is adapted from Gabriel Dahia's DensityHalesJewett,
commit 27e0e647664afe404fd3fef9425920819ca48b3e, Apache-2.0.
Copyright (c) 2026 Gabriel Dahia. See https://github.com/gdahia/DensityHalesJewett .
Adaptations combine the required modules into this file for the registry checker.
-/
/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

section

/- From DensityHalesJewett.Word by Gabriel Dahia. -/

open Finset
open scoped BigOperators

namespace DensityHalesJewett

/-- The fiber of a word family above a fixed prefix.  Words on a sum of coordinate types are
concatenations `Sum.elim x y` of their two parts. -/
def fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) (x : ι → α) : Finset (κ → α) :=
  Finset.univ.filter fun y ↦ Sum.elim x y ∈ A

@[simp]
lemma mem_fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {A : Finset (ι ⊕ κ → α)} {x : ι → α} {y : κ → α} :
    y ∈ fiber A x ↔ Sum.elim x y ∈ A := by
  simp [fiber]

/-- Uniform density is the average of the uniform densities of the fibers. -/
lemma average_density_fiber {α ι κ : Type*} [Fintype (ι → α)] [Fintype (κ → α)]
    [Fintype (ι ⊕ κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) :
    (𝔼 x : ι → α, ((fiber A x).dens : ℝ)) = (A.dens : ℝ) := by
  classical
  simp_rw [← Finset.expect_indicator_one]
  rw [← Finset.expect_product']
  apply Finset.expect_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
  · simp
  · rintro ⟨x, y⟩ -
    simp [Set.indicator_apply, Equiv.sumArrowEquivProdArrow]

/-- A bounded function with large average exceeds a lower threshold on a quantitatively large
set. -/
lemma density_ge_threshold {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (a b : ℝ) (hf₁ : ∀ x, f x ≤ 1)
    (hba : b < a) (havg : a ≤ 𝔼 x : X, f x) :
    (a - b) / (1 - b) ≤
      ((Finset.univ.filter fun x ↦ b ≤ f x).dens : ℝ) := by
  classical
  let H := Finset.univ.filter fun x ↦ b ≤ f x
  change (a - b) / (1 - b) ≤ (H.dens : ℝ)
  have h1b : 0 < 1 - b := by
    rw [sub_pos]
    exact hba.trans_le <| havg.trans <|
      Finset.expect_le Finset.univ_nonempty fun x _ ↦ hf₁ x
  rw [div_le_iff₀ h1b, sub_le_iff_le_add]
  apply havg.trans
  convert Finset.expect_le_expect (s := Finset.univ) (f := f)
    (g := fun x ↦ b + (1 - b) * Set.indicator (H : Set X) 1 x) ?_ using 1
  · symm
    rw [Finset.expect_add_distrib]
    simp only [Fintype.expect_const, ← Finset.mul_expect, Finset.expect_indicator_one]
    ring
  · intro x _
    by_cases hx : b ≤ f x <;> simp [H, hx] <;> linarith [hf₁ x]

end DensityHalesJewett

end

section

/- From DensityHalesJewett.Subspace by Gabriel Dahia. -/

open Finset Function
open Combinatorics

namespace DensityHalesJewett
namespace Subspace

variable {η α ι : Type*}

/-- Evaluation by a fixed combinatorial subspace is injective. -/
lemma injective (V : Combinatorics.Subspace η α ι) :
    Function.Injective V := by
  intro x y hxy
  funext e
  obtain ⟨i, hi⟩ := V.proper e
  simpa only [V.apply_inr hi] using congrFun hxy i

/-- The finite range of a combinatorial subspace. -/
def range [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) : Finset (ι → α) :=
  Finset.univ.image V

@[simp]
lemma mem_range [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} {w : ι → α} :
    w ∈ range V ↔ ∃ x, V x = w := by
  simp [range]

/-- A subspace is contained in a finite word family when all its evaluations belong to it. -/
def IsContained (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : Prop :=
  ∀ x, V x ∈ A

/-- Compose a parameter subspace with an ambient subspace. -/
def compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η) :
    Combinatorics.Subspace θ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, hj]

@[simp]
lemma compose_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → α) : compose V W x = V (W x) := by
  funext i
  cases hi : V.idxFun i <;> simp [compose, Combinatorics.Subspace.coe_apply, hi]

/-- Repeat the first `m` parameter directions to fill a larger `M`-coordinate cube. -/
def repeatInitial {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Combinatorics.Subspace (Fin m) α (Fin M) where
  idxFun i := Sum.inr <|
    if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, Nat.zero_lt_of_lt hm⟩
  proper e := by
    refine ⟨Fin.castLE hmM e, ?_⟩
    simp only [Fin.castLE, e.isLt, ↓reduceDIte]

@[simp]
lemma repeatInitial_map {β : Type*} {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M)
    (f : β → α) (x : Fin m → β) :
    repeatInitial α hm hmM (f ∘ x) = f ∘ repeatInitial β hm hmM x := by
  funext i
  simp only [Function.comp_apply, (repeatInitial α hm hmM).apply_inr rfl,
    (repeatInitial β hm hmM).apply_inr rfl]

/-- Concatenate subspaces on disjoint coordinate blocks. -/
def concat (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ) :
    Combinatorics.Subspace (η ⊕ θ) α (ι ⊕ κ) where
  idxFun := Sum.elim
    (fun i ↦ (V.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inl e))
    (fun i ↦ (W.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inr e))
  proper e := by
    cases e with
    | inl e =>
      obtain ⟨i, hi⟩ := V.proper e
      refine ⟨Sum.inl i, ?_⟩
      simp only [hi, Sum.elim_inl, Sum.elim_inr]
    | inr e =>
      obtain ⟨i, hi⟩ := W.proper e
      refine ⟨Sum.inr i, ?_⟩
      simp only [hi, Sum.elim_inr]

@[simp]
lemma concat_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ)
    (x : η → α) (y : θ → α) : concat V W (Sum.elim x y) =
      Sum.elim (V x) (W y) := by
  funext i
  cases i with
  | inl i => cases hi : V.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]
  | inr i => cases hi : W.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]

/-- Regard a line as a one-dimensional subspace parameterized by `Fin 1`. -/
def lineToSubspaceFinOne (l : Combinatorics.Line α ι) :
    Combinatorics.Subspace (Fin 1) α ι :=
  l.toSubspaceUnit.reindex finOneEquiv.symm (Equiv.refl _) (Equiv.refl _)

@[simp]
lemma lineToSubspaceFinOne_apply (l : Combinatorics.Line α ι) (x : Fin 1 → α) :
    lineToSubspaceFinOne l x = l (x 0) := by
  funext i
  simp [lineToSubspaceFinOne, Fin.eq_zero]

/-- Relative density on a subspace, defined on its parameter cube. -/
def relativeDensity [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : ℚ≥0 :=
  (Finset.univ.filter fun x ↦ V x ∈ A).dens

/-- Ambient line structures whose evaluations are contained in a subspace. -/
def Lines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) :=
  {l : Combinatorics.Line α ι // ∀ a, l a ∈ range V}

/-- Compose a parameter-cube line with a combinatorial subspace. -/
def composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := by
    obtain ⟨e, he⟩ := l.proper
    obtain ⟨i, hi⟩ := V.proper e
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, he]

@[simp]
lemma composeLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : composeLine V l a = V (l a) := by
  funext i
  cases hi : V.idxFun i <;>
    simp [composeLine, Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, hi]

/-- Regard the composite of a parameter line with a subspace as a line in that subspace. -/
def composeLineToLines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) : Lines V :=
  ⟨composeLine V l, fun a ↦ mem_range.mpr ⟨l a, (composeLine_apply V l a).symm⟩⟩

/-- The canonical parameter word representing a point of a line contained in a subspace. -/
noncomputable def parameterWord [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) : η → α :=
  Classical.choose <| mem_range.mp (q.2 a)

lemma parameterWord_apply [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) :
    V (parameterWord V q a) = q.1 a :=
  Classical.choose_spec <| mem_range.mp (q.2 a)

/-- A chosen coordinate on which a subspace realizes a given parameter direction. -/
noncomputable def properCoordinate (V : Combinatorics.Subspace η α ι) (e : η) : ι :=
  Classical.choose <| V.proper e

lemma properCoordinate_spec (V : Combinatorics.Subspace η α ι) (e : η) :
    V.idxFun (properCoordinate V e) = Sum.inr e :=
  Classical.choose_spec <| V.proper e

/-- Recover the parameter-cube line underlying an ambient line contained in a subspace. -/
noncomputable def uncomposeLine [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) : Combinatorics.Line α η where
  idxFun e := q.1.idxFun (properCoordinate V e)
  proper := by
    obtain ⟨j, hj⟩ := q.1.proper
    cases hVj : V.idxFun j with
    | inl b =>
      obtain ⟨a, hab⟩ := exists_ne b
      refine absurd ?_ hab
      rw [← q.1.apply_none a j hj, ← parameterWord_apply V q a]
      exact V.apply_inl hVj
    | inr e =>
      cases hq : q.1.idxFun (properCoordinate V e) with
      | none => exact ⟨e, hq⟩
      | some c =>
        obtain ⟨a, hac⟩ := exists_ne c
        exact absurd (by rw [← q.1.apply_none a j hj, ← q.1.apply_some hq,
          ← parameterWord_apply V q a, V.apply_inr (properCoordinate_spec V e),
          V.apply_inr hVj]) hac

lemma uncomposeLine_apply [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) :
    V (uncomposeLine V q a) = q.1 a := by
  funext i
  cases hi : V.idxFun i with
  | inl b => rw [V.apply_inl hi, ← parameterWord_apply V q a, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi]
    change q.1 a (properCoordinate V e) = q.1 a i
    rw [← parameterWord_apply V q a, V.apply_inr (properCoordinate_spec V e), V.apply_inr hi]

/-- Composition with a subspace identifies parameter-cube lines with ambient lines contained in
the subspace. -/
noncomputable def linesEquiv [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Line α η ≃ Lines V where
  toFun := composeLineToLines V
  invFun := uncomposeLine V
  left_inv := by
    intro l
    apply Combinatorics.Line.coe_injective
    funext a
    apply injective V
    rw [uncomposeLine_apply]
    exact composeLine_apply V l a
  right_inv := by
    intro q
    apply Subtype.ext
    change composeLine V (uncomposeLine V q) = q.1
    apply Combinatorics.Line.coe_injective
    funext a
    rw [composeLine_apply]
    exact uncomposeLine_apply V q a

/-- Map a parameter-cube line to the corresponding ambient line in a subspace. -/
noncomputable def mapLine [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι :=
  (linesEquiv V l).1

lemma mapLine_eq_composeLine [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l :=
  rfl

@[simp]
lemma mapLine_apply [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : mapLine V l a = V (l a) :=
  composeLine_apply V l a

/-- Restrict the variable letters of a subspace along an alphabet embedding. -/
def restrictAlphabet {β : Type*} [Fintype (η → β)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (e : β ↪ α) : Finset (ι → α) :=
  Finset.univ.image fun x ↦ V (e ∘ x)

end Subspace
end DensityHalesJewett

end

section

/- From DensityHalesJewett.Canonization by Gabriel Dahia. -/

open Finset
open Combinatorics

namespace DensityHalesJewett

/-- Two words over `Option α` have the same support when their variable positions agree. -/
def SameSupport {α ι : Type*} (x y : ι → Option α) : Prop := ∀ i, x i = none ↔ y i = none

namespace Line

variable {α ι : Type*}

/-- The word obtained from a line by substituting a letter, or the variable itself, at its
variable positions. -/
def fillOption (l : Combinatorics.Line α ι) (v : Option α) : ι → Option α :=
  fun i ↦ (l.idxFun i).elim v some

@[simp]
lemma fillOption_some (l : Combinatorics.Line α ι) (a : α) :
    fillOption l (some a) = some ∘ l a := by
  funext i
  cases h : l.idxFun i <;> simp [fillOption, Combinatorics.Line.coe_apply, h]

end Line

namespace Subspace

variable {α η θ ι : Type*}

/-- Substitute a word over `Option α` into a combinatorial subspace, marking variable positions
of the parameter word by `none`. -/
def wordMap (V : Combinatorics.Subspace η α ι) (x : η → Option α) : ι → Option α :=
  fun i ↦ Sum.elim some x (V.idxFun i)

lemma wordMap_compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → Option α) : wordMap (compose V W) x = wordMap V (wordMap W x) := by
  funext i
  cases h : V.idxFun i <;> simp [wordMap, compose, h]

lemma composeLine_idxFun (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun :=
  rfl

/-- Prepend a new variable direction, realized by a line on a fresh block of coordinates, to the
directions of a subspace. -/
def consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') : Combinatorics.Subspace (Fin (ℓ + 1)) α (B ⊕ B') where
  idxFun := Sum.elim (fun b ↦ (V.idxFun b).map id Fin.succ)
    fun i ↦ (l.idxFun i).elim (Sum.inr 0) Sum.inl
  proper e := by
    induction e using Fin.cases with
    | zero =>
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨Sum.inr i, by simp [hi]⟩
    | succ j =>
      obtain ⟨b, hb⟩ := V.proper j
      exact ⟨Sum.inl b, by simp [hb]⟩

lemma wordMap_consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') (x : Fin (ℓ + 1) → Option α) :
    wordMap (consLine V l) x
      = Sum.elim (wordMap V fun i ↦ x i.succ) (Line.fillOption l (x 0)) := by
  funext i
  cases i with
  | inl b => cases h : V.idxFun b <;> simp [wordMap, consLine, h]
  | inr i => cases h : l.idxFun i <;> simp [wordMap, consLine, Line.fillOption, h]

/-- Embed the first `N` coordinates of a cube into a larger one, filling the remaining
coordinates with a fixed letter. -/
noncomputable def padInitial (α : Type*) [Nonempty α] {N n : ℕ} (h : N ≤ n) :
    Combinatorics.Subspace (Fin N) α (Fin n) where
  idxFun i := if hi : i.val < N then Sum.inr ⟨i.val, hi⟩ else Sum.inl (Classical.arbitrary α)
  proper e := ⟨Fin.castLE h e, by simp [Fin.castLE, e.isLt]⟩

end Subspace

namespace Canonization

variable {α : Type*}

open Subspace

/-- The inductive form of support canonization: for any block of positions preceding the
variables and any block of variable slots following them, there is a block of positions carrying
`ℓ` variables on which every colouring becomes a function of the support alone. -/
private lemma exists_canonical_aux (α : Type*) [Finite α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∀ (P S : Type) [Finite P] [Finite S], ∃ (B : Type) (_ : Finite B),
      ∀ χ : (P → Option α) → (B → Option α) → (S → Option α) → C,
        ∃ V : Combinatorics.Subspace (Fin ℓ) α B,
          ∀ (p : P → Option α) (s : S → Option α) (x y : Fin ℓ → Option α),
            SameSupport x y → χ p (wordMap V x) s = χ p (wordMap V y) s := by
  induction ℓ with
  | zero =>
    intro P S _ _
    refine ⟨PEmpty, inferInstance, ?_⟩
    intro χ
    refine ⟨⟨PEmpty.elim, ?_⟩, ?_⟩
    · intro e
      exact e.elim0
    · intro p s _ _ _
      exact congrArg (fun w ↦ χ p w s) (funext fun i ↦ i.elim)
  | succ ℓ ih =>
    intro P S _ _
    obtain ⟨B, _, hB⟩ := ih P (Unit ⊕ S)
    obtain ⟨B', _, hB'⟩ := Combinatorics.Line.exists_mono_in_high_dimension α
      ((P → Option α) → (B → Option α) → (S → Option α) → C)
    refine ⟨B ⊕ B', inferInstance, ?_⟩
    intro χ
    obtain ⟨l, prof, hprof⟩ := hB' fun u p b s ↦ χ p (Sum.elim b (some ∘ u)) s
    have hprof' : ∀ (a : α) (p : P → Option α) (b : B → Option α) (s : S → Option α),
        χ p (Sum.elim b (some ∘ l a)) s = prof p b s :=
      fun a p b s ↦ congrFun (congrFun (congrFun (hprof a) p) b) s
    obtain ⟨V, hV⟩ := hB fun p b q ↦
      χ p (Sum.elim b (Line.fillOption l (q (Sum.inl ())))) fun s ↦ q (Sum.inr s)
    refine ⟨consLine V l, ?_⟩
    intro p s x y hxy
    rw [wordMap_consLine, wordMap_consLine]
    apply Eq.trans (hV p (Sum.elim (fun _ ↦ x 0) s) (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      fun i ↦ hxy i.succ)
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases hx : x 0 with
    | none => rw [(hxy 0).1 hx]
    | some a =>
      cases hy : y 0 with
      | none => simp [(hxy 0).2 hy] at hx
      | some b =>
        rw [Line.fillOption_some, Line.fillOption_some, hprof' a, hprof' b]

/-- **Support canonization**: in a large enough cube every colouring of words over `Option α`
admits an `ℓ`-dimensional subspace on which the colour of a substituted word depends only on its
support. -/
lemma exists_canonical (α : Type*) [Finite α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∃ N : ℕ, ∀ χ : (Fin N → Option α) → C,
      ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin N),
        ∀ x y : Fin ℓ → Option α, SameSupport x y → χ (wordMap V x) = χ (wordMap V y) := by
  obtain ⟨B, _, hB⟩ := exists_canonical_aux α C ℓ PEmpty PEmpty
  have := Fintype.ofFinite B
  refine ⟨Fintype.card B, ?_⟩
  intro χ
  obtain ⟨V, hV⟩ := hB fun _ w _ ↦ χ (w ∘ (Fintype.equivFin B).symm)
  have hw (z : Fin ℓ → Option α) :
      wordMap (V.reindex (Equiv.refl _) (Equiv.refl _) (Fintype.equivFin B)) z
        = wordMap V z ∘ (Fintype.equivFin B).symm := by
    funext i
    cases h : V.idxFun ((Fintype.equivFin B).symm i) <;>
      simp [wordMap, Combinatorics.Subspace.reindex, h]
  refine ⟨V.reindex (Equiv.refl _) (Equiv.refl _) (Fintype.equivFin B), ?_⟩
  intro x y hxy
  rw [hw x, hw y]
  exact hV PEmpty.elim PEmpty.elim x y hxy

/-- Support canonization holds in every ambient dimension beyond the one it produces. -/
lemma exists_canonical_of_le (α : Type*) [Finite α] [Nonempty α] (C : Type*) [Finite C] (ℓ : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ χ : (Fin n → Option α) → C,
      ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin n),
        ∀ x y : Fin ℓ → Option α, SameSupport x y → χ (wordMap V x) = χ (wordMap V y) := by
  obtain ⟨N, hN⟩ := exists_canonical α C ℓ
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨V, hV⟩ := hN fun w ↦ χ (wordMap (padInitial α hn) w)
  refine ⟨compose (padInitial α hn) V, ?_⟩
  intro x y hxy
  rw [wordMap_compose, wordMap_compose]
  exact hV x y hxy

end Canonization
end DensityHalesJewett

end

section

/- From DensityHalesJewett.FiniteUnions by Gabriel Dahia. -/

open Finset
open Combinatorics

namespace DensityHalesJewett
namespace FiniteUnions

/-- A translated combinatorial cube of sets: a base block `E` and wildcard blocks `G` such that
every union of `E` with a subfamily of the `G` has the same colour. -/
lemma exists_translatedCube (C : Type*) [Finite C] (n : ℕ) :
    ∃ M : ℕ, ∀ d : Finset (Fin M) → C,
      ∃ (E : Finset (Fin M)) (G : Fin n → Finset (Fin M)),
        E.Nonempty ∧ (∀ i, (G i).Nonempty) ∧ (∀ i, Disjoint E (G i)) ∧
          (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
          ∃ c, ∀ I : Finset (Fin n), d (E ∪ I.biUnion G) = c := by
  classical
  obtain ⟨M, hM⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin Bool C (Fin (n + 1))
  refine ⟨M, ?_⟩
  intro d
  obtain ⟨W, c, hc⟩ := hM fun x ↦ d {i | x i}
  set S : Finset (Fin M) := {i | W.idxFun i = Sum.inl true} with hS
  set X : Fin (n + 1) → Finset (Fin M) := fun j ↦ {i | W.idxFun i = Sum.inr j} with hX
  have hXne : ∀ j, (X j).Nonempty := by
    intro j
    obtain ⟨i, hi⟩ := W.proper j
    exact ⟨i, by simp [hX, hi]⟩
  have hXX : ∀ j j', j ≠ j' → Disjoint (X j) (X j') := by
    simp only [Finset.disjoint_left, hX, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have hSX : ∀ j, Disjoint S (X j) := by
    simp only [Finset.disjoint_left, hS, hX, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have key : ∀ J : Finset (Fin (n + 1)), d (S ∪ J.biUnion X) = c := by
    intro J
    rw [← hc fun j ↦ decide (j ∈ J)]
    congr 1
    ext i
    simp only [hS, hX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion]
    rw [Combinatorics.Subspace.coe_apply]
    cases h : W.idxFun i with
    | inl b => cases b <;> simp
    | inr j => simp
  refine ⟨S ∪ X 0, fun i ↦ X i.succ, (hXne 0).mono Finset.subset_union_right,
    fun i ↦ hXne _, ?_, fun i j hij ↦ hXX _ _ fun h ↦ hij (Fin.succ_injective _ h),
    c, ?_⟩
  · intro i
    exact Finset.disjoint_union_left.2 ⟨hSX _, hXX _ _ (Fin.succ_ne_zero i).symm⟩
  · intro I
    convert key (insert 0 (I.image Fin.succ)) using 2
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image]
    grind

/-- Iterating the translated cube canonizes the colour of a union of blocks in terms of the least
block that it contains. -/
lemma exists_minCanonical (C : Type*) [Finite C] (t : ℕ) :
    ∃ D : ℕ, ∀ d : Finset (Fin D) → C, ∃ E : Fin t → Finset (Fin D),
      (∀ i, (E i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        ∃ f : Fin t → C, ∀ (J : Finset (Fin t)) (hJ : J.Nonempty),
          d (J.biUnion E) = f (J.min' hJ) := by
  classical
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    intro d
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Fin.elim0, ?_⟩
    intro J hJ
    simp [Finset.eq_empty_of_isEmpty J] at hJ
  | succ t ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨M, hM⟩ := exists_translatedCube C D
    refine ⟨M, ?_⟩
    intro d
    obtain ⟨E₀, G, hE₀, hG, hE₀G, hGG, c, hc⟩ := hM d
    obtain ⟨I, hI, hII, f, hf⟩ := hD fun K ↦ d (K.biUnion G)
    refine ⟨Fin.cons E₀ fun j ↦ (I j).biUnion G, ?_, ?_, Fin.cons c f, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hE₀
      | succ j => simpa using (hI j).biUnion fun g _ ↦ hG g
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simpa using (Finset.disjoint_biUnion_right _ _ _).2 fun g _ ↦ hE₀G g
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simpa using
            (Finset.disjoint_biUnion_left _ _ _).2 fun g _ ↦ (hE₀G g).symm
        | succ j =>
          simp only [Fin.cons_succ, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
          intro g hg g' hg'
          apply hGG g' g
          intro hgg'
          refine (hII i j ?_).notMem_of_mem_left_finset hg' (hgg' ▸ hg)
          intro h
          exact hij (congrArg Fin.succ h)
    · intro J hJ
      set K : Finset (Fin t) := {j | j.succ ∈ J} with hK
      have himage : J.erase 0 = K.image Fin.succ := by
        ext i
        induction i using Fin.cases with
        | zero => simp
        | succ j => simp [hK, Fin.succ_ne_zero]
      have hbiUnion : (J.erase 0).biUnion (Fin.cons E₀ fun j ↦ (I j).biUnion G)
          = (K.biUnion I).biUnion G := by
        simp [himage, Finset.image_biUnion, Finset.biUnion_biUnion]
      by_cases h0 : (0 : Fin (t + 1)) ∈ J
      · have hmin : J.min' hJ = 0 := le_antisymm (Finset.min'_le _ _ h0) (Fin.zero_le _)
        rw [hmin, ← Finset.insert_erase h0, Finset.biUnion_insert, hbiUnion]
        simpa using hc _
      · have hKne : K.Nonempty := by
          obtain ⟨i, hi⟩ := hJ
          induction i using Fin.cases with
          | zero => exact absurd hi h0
          | succ j => exact ⟨j, by simpa [hK] using hi⟩
        have hJK : J = K.image Fin.succ := by rw [← himage, Finset.erase_eq_of_notMem h0]
        have hmin : J.min' hJ = (K.min' hKne).succ := by
          simp_rw [hJK]
          exact Finset.min'_image (fun _ _ h ↦ Fin.succ_le_succ_iff.2 h) K _
        rw [hmin, ← Finset.erase_eq_of_notMem h0, hbiUnion]
        simpa using hf K hKne

/-- The finite disjoint unions theorem: for every colouring of the subsets of a large enough
finite index set there are `m` pairwise disjoint nonempty blocks all of whose nonempty unions
receive the same colour. -/
lemma exists_monochromaticUnions (C : Type*) [Finite C] (m : ℕ) :
    ∃ D : ℕ, ∀ d : Finset (Fin D) → C, ∃ E : Fin m → Finset (Fin D),
      (∀ i, (E i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        ∃ c, ∀ J : Finset (Fin m), J.Nonempty → d (J.biUnion E) = c := by
  classical
  let _ := Fintype.ofFinite C
  obtain ⟨D, hD⟩ := exists_minCanonical C ((m - 1) * Fintype.card C + 1)
  refine ⟨D, ?_⟩
  intro d
  obtain ⟨E, hE, hEE, f, hf⟩ := hD d
  obtain ⟨c, -, hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset C)) (f := f) (n := m - 1) (fun a _ ↦ Finset.mem_univ _) (by
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [Nat.mul_comm]
        omega)
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := {i | f i = c}) (n := m) (by omega)
  refine ⟨fun j ↦ E (T.orderEmbOfFin hTcard j), fun j ↦ hE _,
    fun i j hij ↦ hEE _ _ fun h ↦ hij ((T.orderEmbOfFin hTcard).injective h), c, ?_⟩
  intro J hJ
  rw [← Finset.image_biUnion, hf _ (hJ.image _)]
  obtain ⟨j, -, hj⟩ :=
    Finset.mem_image.1 (Finset.min'_mem _ (hJ.image (T.orderEmbOfFin hTcard)))
  rw [← hj]
  simpa using hTsub (T.orderEmbOfFin_mem hTcard j)

end FiniteUnions
end DensityHalesJewett

end

section

/- From DensityHalesJewett.GrahamRothschild by Gabriel Dahia. -/

open Finset
open Combinatorics

namespace DensityHalesJewett

namespace GrahamRothschild

open Subspace

variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}

/-- The subspace whose variable directions are pairwise disjoint nonempty blocks of coordinates,
all remaining coordinates carrying a fixed letter. -/
noncomputable def ofBlocks (a₀ : α) (E : Fin m → Finset ι) (hE : ∀ j, (E j).Nonempty)
    (hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)) : Combinatorics.Subspace (Fin m) α ι where
  idxFun i := if h : ∃ j, i ∈ E j then Sum.inr h.choose else Sum.inl a₀
  proper e := by
    obtain ⟨i, hi⟩ := hE e
    refine ⟨i, ?_⟩
    rw [dif_pos ⟨e, hi⟩]
    apply congrArg Sum.inr
    by_contra hne
    exact Finset.disjoint_left.1 (hEE _ _ hne) (Exists.choose_spec (⟨e, hi⟩ : ∃ j, i ∈ E j)) hi

variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}

lemma ofBlocks_idxFun_of_mem {i : ι} {j : Fin m} (hij : i ∈ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inr j := by
  simp only [ofBlocks]
  rw [dif_pos ⟨j, hij⟩]
  apply congrArg Sum.inr
  by_contra hne
  exact Finset.disjoint_left.1 (hEE _ _ hne) (Exists.choose_spec (⟨j, hij⟩ : ∃ j, i ∈ E j)) hij

lemma ofBlocks_idxFun_of_notMem {i : ι} (hi : ∀ j, i ∉ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inl a₀ := by
  simp only [ofBlocks]
  rw [dif_neg (by simpa using hi)]

/-- The support of a word substituted into `ofBlocks` is the union of the blocks indexed by the
support of that word. -/
lemma sameSupport_wordMap_ofBlocks (x : Fin m → Option α) (J : Finset (Fin m))
    (hJ : ∀ j, j ∈ J ↔ x j = none) :
    SameSupport (wordMap (ofBlocks a₀ E hE hEE) x)
      fun i ↦ if i ∈ J.biUnion E then none else some a₀ := by
  have hite : ∀ i : ι, ((if i ∈ J.biUnion E then none else some a₀ : Option α) = none)
      ↔ i ∈ J.biUnion E := by
    intro i
    split <;> simp [*]
  intro i
  rw [wordMap]
  by_cases h : ∃ j, i ∈ E j
  · obtain ⟨j, hj⟩ := h
    rw [ofBlocks_idxFun_of_mem hj, Sum.elim_inr, ← hJ j, hite i, Finset.mem_biUnion]
    constructor
    · intro hjJ
      exact ⟨j, hjJ, hj⟩
    · rintro ⟨j', hj'J, hij'⟩
      by_contra hne
      refine Finset.disjoint_left.1 (hEE j j' ?_) hj hij'
      intro hjj'
      apply hne
      rw [hjj']
      exact hj'J
  · rw [not_exists] at h
    rw [ofBlocks_idxFun_of_notMem h, Sum.elim_inl, hite i]
    simp [Finset.mem_biUnion, h]

/-- Extend a colouring of the lines of a cube to a colouring of all words over `Option α`. -/
private noncomputable def extend [Nonempty C] (χ : Combinatorics.Line α (Fin n) → C)
    (w : Fin n → Option α) : C :=
  if h : ∃ i, w i = none then χ ⟨w, h⟩ else Classical.arbitrary C

private lemma extend_idxFun [Nonempty C] (χ : Combinatorics.Line α (Fin n) → C)
    (l : Combinatorics.Line α (Fin n)) : extend χ l.idxFun = χ l :=
  dif_pos l.proper

/-- **Graham--Rothschild for lines**: beyond a dimension depending only on the alphabet, the
number of colours and `m`, every colouring of the lines of a cube is constant on the lines of some
`m`-dimensional combinatorial subspace. -/
lemma exists_lines (α : Type*) [Finite α] [Nonempty α] (C : Type*) [Finite C] [Nonempty C]
    (m : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ χ : Combinatorics.Line α (Fin n) → C,
      ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
        ∃ c, ∀ l : Combinatorics.Line α (Fin m), χ (composeLine V l) = c := by
  classical
  obtain ⟨L, hL⟩ := FiniteUnions.exists_monochromaticUnions C m
  obtain ⟨N, hN⟩ := Canonization.exists_canonical_of_le α C L
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨V, hV⟩ := hN n hn (extend χ)
  obtain ⟨E, hE, hEE, c, hc⟩ := hL fun I ↦
    extend χ (wordMap V fun i ↦ if i ∈ I then none else some (Classical.arbitrary α))
  refine ⟨compose V (ofBlocks (Classical.arbitrary α) E hE hEE), c, ?_⟩
  intro l
  rw [← extend_idxFun χ, composeLine_idxFun, wordMap_compose,
    hV _ _ (sameSupport_wordMap_ofBlocks l.idxFun {j | l.idxFun j = none} fun j ↦ by simp)]
  apply hc
  obtain ⟨j, hj⟩ := l.proper
  exact ⟨j, by simpa using hj⟩

/-- The Graham--Rothschild property for `k` letters, `r` colours and dimension `m`, in a cube of
dimension `N`. -/
def IsLineBound (k r m N : ℕ) : Prop :=
  ∀ χ : Combinatorics.Line (Fin k) (Fin N) → Fin r,
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin N),
      ∃ c, ∀ l : Combinatorics.Line (Fin k) (Fin m), χ (composeLine V l) = c

/-- A Graham--Rothschild dimension for colorings of combinatorial lines. -/
noncomputable def bound (alphabet colors dimension : ℕ) : ℕ :=
  sInf {N | ∀ n, N ≤ n → IsLineBound alphabet colors dimension n}

private lemma isLineBound_of_bound_le {k r m : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (n : ℕ)
    (hn : bound k r m ≤ n) : IsLineBound k r m n := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Nat.sInf_mem (exists_lines (Fin k) (Fin r) m) n hn

/-- Transporting a subspace along an alphabet equivalence transports the lines it carries. -/
private lemma composeLine_reindex {β : Type*} (e : α ≃ β)
    (V : Combinatorics.Subspace (Fin m) β (Fin n)) (l : Combinatorics.Line α (Fin m)) :
    composeLine (V.reindex (Equiv.refl _) e.symm (Equiv.refl _)) l
      = Combinatorics.Line.map e.symm (composeLine V (l.map e)) := by
  apply Combinatorics.Line.ext
  funext i
  cases h : V.idxFun i <;>
    simp [composeLine, Combinatorics.Subspace.reindex, Combinatorics.Line.map, h]

/-- The line case of the Graham--Rothschild theorem. -/
lemma lines (α C : Type*) [Fintype α] [Nontrivial α] [Fintype C] [Nonempty C]
    [DecidableEq α] (m n : ℕ)
    (hn : bound (Fintype.card α) (Fintype.card C) m ≤ n)
    (χ : Combinatorics.Line α (Fin n) → C) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      ∃ c, ∀ l : Combinatorics.Line α (Fin m), χ (Subspace.mapLine V l) = c := by
  obtain ⟨V, c, hc⟩ :=
    isLineBound_of_bound_le (k := Fintype.card α) (r := Fintype.card C) (m := m)
      (le_trans one_le_two Fintype.one_lt_card) Fintype.card_pos n hn
      fun l ↦ Fintype.equivFin C (χ (l.map (Fintype.equivFin α).symm))
  refine ⟨V.reindex (Equiv.refl _) (Fintype.equivFin α).symm (Equiv.refl _),
    (Fintype.equivFin C).symm c, ?_⟩
  intro l
  rw [Subspace.mapLine_eq_composeLine, composeLine_reindex, ← hc (l.map (Fintype.equivFin α)),
    Equiv.symm_apply_apply]

/-- The two-color form of Graham--Rothschild used by the density argument. -/
lemma lines_twoColor (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α]
    (m n : ℕ)
    (hn : bound (Fintype.card α) 2 m ≤ n)
    (L : Finset (Combinatorics.Line α (Fin n))) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      (∀ l : Combinatorics.Line α (Fin m), Subspace.mapLine V l ∈ L) ∨
        (∀ l : Combinatorics.Line α (Fin m), Subspace.mapLine V l ∉ L) := by
  classical
  obtain ⟨V, c, hc⟩ :=
    lines α (Fin 2) m n hn fun l ↦ if l ∈ L then 0 else 1
  obtain rfl | ⟨c, rfl⟩ := c.eq_zero_or_eq_succ
  · refine ⟨V, ?_⟩
    left
    intro l
    by_contra h
    simpa [h] using hc l
  · refine ⟨V, ?_⟩
    right
    rw [Fin.eq_zero c] at hc
    intro l h
    simpa [h] using hc l

end GrahamRothschild
end DensityHalesJewett

end

section

/- From DensityHalesJewett.UniformFibers by Gabriel Dahia. -/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- The density Hales--Jewett assertion for the alphabet `Fin k`. -/
def HasDensityHJ (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n, N ≤ n → ∀ A : Finset (Fin n → Fin k),
    δ * (k : ℝ) ^ n ≤ #A → ∃ l : Combinatorics.Line (Fin k) (Fin n), ∀ a, l a ∈ A

namespace Subspace

/-- A one-dimensional density Hales--Jewett threshold selected from `HasDensityHJ`. -/
noncomputable def densityOneBound (k : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 0 < δ ∧ HasDensityHJ k then
    Nat.find (h.2 δ h.1)
  else 0

lemma densityOneBound_spec {k : ℕ} (hDHJ : HasDensityHJ k) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityOneBound k δ ≤ n) (A : Finset (Fin n → Fin k))
    (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ l : Combinatorics.Line (Fin k) (Fin n), ∀ a, l a ∈ A := by
  classical
  rw [densityOneBound, dif_pos ⟨hδ, hDHJ⟩] at hn
  exact Nat.find_spec (hDHJ δ hδ) n hn A hA

/-- The one-dimensional case of multidimensional density Hales--Jewett. -/
lemma exists_one_of_density {k : ℕ} (hDHJ : HasDensityHJ k)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : densityOneBound k δ ≤ n)
    (A : Finset (Fin n → Fin k)) (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin 1) (Fin k) (Fin n), IsContained V A := by
  obtain ⟨l, hl⟩ := densityOneBound_spec hDHJ δ hδ n hn A hA
  refine ⟨lineToSubspaceFinOne l, ?_⟩
  intro x
  rw [lineToSubspaceFinOne_apply]
  exact hl _

/-- A line is equivalently an `Option`-valued index word with at least one variable
coordinate. -/
private noncomputable def lineIndexEquiv (α ι : Type*) :
    Combinatorics.Line α ι ≃
      {f : ι → Option α // ¬ ∀ i, f i ≠ none} where
  toFun l := by
    refine ⟨l.idxFun, ?_⟩
    intro h
    apply l.proper.elim
    intro i hi
    exact h i hi
  invFun f := ⟨f, by simpa using f.property⟩
  left_inv l := by cases l; rfl
  right_inv _ := Subtype.ext rfl

/-- An index word with no variable coordinate is equivalently an ordinary alphabet word. -/
private noncomputable def fixedIndexWordEquiv (α ι : Type*) [Nonempty α] :
    {f : ι → Option α // ∀ i, f i ≠ none} ≃ (ι → α) where
  toFun f i := (f.1 i).getD (Classical.arbitrary α)
  invFun x := by
    refine ⟨some ∘ x, ?_⟩
    intro i
    exact Option.some_ne_none (x i)
  left_inv f := by
    refine Subtype.ext (funext ?_)
    intro i
    cases hi : f.1 i with
    | none => exact (f.2 i hi).elim
    | some b => simp [hi]
  right_inv x := by simp

/-- The exact number of combinatorial line structures in a nonempty finite-alphabet word cube. -/
lemma card_line (k m : ℕ) (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] :
    Fintype.card (Combinatorics.Line (Fin k) (Fin m)) = (k + 1) ^ m - k ^ m := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Fintype.card_congr (lineIndexEquiv (Fin k) (Fin m)),
    Fintype.card_subtype_compl (fun f : Fin m → Option (Fin k) ↦ ∀ i, f i ≠ none),
    Fintype.card_pi_const, Fintype.card_option, Fintype.card_fin,
    Fintype.card_congr (fixedIndexWordEquiv (Fin k) (Fin m)),
    Fintype.card_pi_const, Fintype.card_fin]

/-- The finite enumeration of line structures induced by their index words. -/
noncomputable abbrev lineFintype (k m : ℕ) : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
  Fintype.ofInjective (fun l ↦ l.idxFun) fun l₁ l₂ h ↦ by
    cases l₁
    cases l₂
    cases h
    rfl

/-- A subspace over the empty alphabet, obtained by repeating parameter coordinates. -/
def emptyAlphabetSubspace {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Combinatorics.Subspace (Fin m) (Fin 0) (Fin n) where
  idxFun i := Sum.inr ⟨i.val % m, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩
  proper e := ⟨Fin.castLE hmn e, by simp [Nat.mod_eq_of_lt e.isLt]⟩

/-- Every empty-alphabet subspace is contained in every word family. -/
lemma emptyAlphabetSubspace_isContained {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : Finset (Fin n → Fin 0)) : IsContained (emptyAlphabetSubspace hm hmn) A := by
  intro x
  exact Fin.elim0 (x ⟨0, Nat.zero_lt_of_lt hm⟩)

/-- Convert the cardinal density hypothesis to the normalized finite-set density inequality. -/
lemma density_le_of_card_le {k n : ℕ} (hk : 0 < k) (δ : ℝ)
    (A : Finset (Fin n → Fin k)) (hA : δ * (k : ℝ) ^ n ≤ #A) :
    δ ≤ (A.dens : ℝ) := by
  rw [Finset.nnratCast_dens]
  refine (le_div_iff₀ ?_).mpr ?_
  · simp only [Fintype.card_pi_const, Fintype.card_fin]
    exact_mod_cast pow_pos hk n
  · simpa only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow] using hA

/-- Convert a normalized density lower bound back to the cardinal form used by the
density Hales--Jewett assertion. -/
lemma card_le_of_density_le {k n : ℕ} (hk : 0 < k) (δ : ℝ)
    (A : Finset (Fin n → Fin k)) (hA : δ ≤ (A.dens : ℝ)) :
    δ * (k : ℝ) ^ n ≤ #A := by
  rw [Finset.nnratCast_dens] at hA
  have hpos : 0 < (Fintype.card (Fin n → Fin k) : ℝ) := by
    rw [Fintype.card_pi_const, Fintype.card_fin]
    exact_mod_cast pow_pos hk n
  simpa only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow] using
    (le_div_iff₀ hpos).mp hA

/-- One fiber of a map to a finite nonempty type has at least the average relative density. -/
lemma exists_fiber_density {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset X) (f : X → Y) :
    ∃ y, (s.filter fun x ↦ f x = y).dens ≥ (s.dens : ℝ) / Fintype.card Y := by
  classical
  let b : ℝ := #s / Fintype.card Y
  have hb : (#(Finset.univ : Finset Y) : ℕ) • b ≤ ∑ _x ∈ s, (1 : ℝ) := by
    simp only [Finset.card_univ, nsmul_eq_mul, b]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_div_cancel₀]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨y, _, hy⟩ :=
    Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (s := s) (t := Finset.univ)
      (f := f) (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ Finset.mem_univ _)
      Finset.univ_nonempty hb
  refine ⟨y, ?_⟩
  rw [Finset.nnratCast_dens, Finset.nnratCast_dens]
  change (#s : ℝ) / Fintype.card Y ≤ ∑ x ∈ s with f x = y, (1 : ℝ) at hy
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hy
  rw [ge_iff_le]
  simpa only [div_div, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc, mul_one] using
    div_le_div_of_nonneg_right hy (by positivity : 0 ≤ (Fintype.card X : ℝ))

/-- At least half the ambient density lies on prefixes with fiber density at least half as large. -/
lemma half_density_prefixes {k p q : ℕ} (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ)
    (A : Finset (Fin p ⊕ Fin q → Fin k)) (hA : δ ≤ (A.dens : ℝ)) :
    δ / 2 ≤
      ((Finset.univ.filter fun x : Fin p → Fin k ↦ δ / 2 ≤ ((fiber A x).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let : Nonempty (Fin p → Fin k) := Pi.instNonempty
  have hδ₁ : δ ≤ 1 := hA.trans (by exact_mod_cast Finset.dens_le_one (s := A))
  have hthreshold := density_ge_threshold (fun x : Fin p → Fin k ↦ ((fiber A x).dens : ℝ))
    δ (δ / 2)
    (fun x ↦ by exact_mod_cast Finset.dens_le_one (s := fiber A x))
    (by linarith) (by simpa only [average_density_fiber] using hA)
  refine le_trans ?_ hthreshold
  refine (le_div_iff₀ ?_).mpr ?_
  · linarith
  · nlinarith

/-- A dense suffix fiber contains a line whose points remain in the ambient family. -/
lemma exists_line_of_fiber_density {k p q : ℕ} (hk : 0 < k) (hDHJ : HasDensityHJ k)
    (δ : ℝ) (hδ : 0 < δ) (hq : densityOneBound k δ ≤ q)
    (A : Finset (Fin p ⊕ Fin q → Fin k)) (x : Fin p → Fin k)
    (hx : δ ≤ ((fiber A x).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q), ∀ a, Sum.elim x (l a) ∈ A := by
  obtain ⟨l, hl⟩ :=
    densityOneBound_spec hDHJ δ hδ q hq (fiber A x)
      (card_le_of_density_le hk δ (fiber A x) hx)
  refine ⟨l, ?_⟩
  intro a
  exact mem_fiber.mp (hl a)

/-- One suffix line is complete above a positive-density family of prefixes. -/
lemma exists_common_dense_line {k p q : ℕ} (hk : 0 < k) (hDHJ : HasDensityHJ k)
    (δ : ℝ) (hδ : 0 < δ) (hq : densityOneBound k (δ / 2) ≤ q)
    (A : Finset (Fin p ⊕ Fin q → Fin k)) (hA : δ ≤ (A.dens : ℝ)) :
    letI := lineFintype k q
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      δ / (2 * Fintype.card (Combinatorics.Line (Fin k) (Fin q))) ≤
        ((Finset.univ.filter fun x : Fin p → Fin k ↦
          ∀ a, Sum.elim x (l a) ∈ A).dens : ℝ) := by
  classical
  let := lineFintype k q
  let B := Finset.univ.filter fun x : Fin p → Fin k ↦
    δ / 2 ≤ ((fiber A x).dens : ℝ)
  have hB : δ / 2 ≤ (B.dens : ℝ) := half_density_prefixes hk δ hδ A hA
  have hBne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.dens_empty] at hB
    simp only [NNRat.cast_zero] at hB
    linarith
  have existsLine (x : {x // x ∈ B}) : ∃ l : Combinatorics.Line (Fin k) (Fin q),
      ∀ a, Sum.elim x (l a) ∈ A :=
    exists_line_of_fiber_density hk hDHJ (δ / 2) (by linarith) hq A x
      (by simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using x.2)
  choose lineAt hlineAt using existsLine
  let l₀ := lineAt ⟨hBne.choose, hBne.choose_spec⟩
  let : Nonempty (Combinatorics.Line (Fin k) (Fin q)) := ⟨l₀⟩
  let f : (Fin p → Fin k) → Combinatorics.Line (Fin k) (Fin q) := fun x ↦
    if hx : x ∈ B then lineAt ⟨x, hx⟩ else l₀
  obtain ⟨l, hl⟩ := exists_fiber_density B f
  refine ⟨l, le_trans ?_ (le_trans hl ?_)⟩
  · simpa only [div_div] using
      div_le_div_of_nonneg_right hB
        (by positivity : 0 ≤ (Fintype.card (Combinatorics.Line (Fin k) (Fin q)) : ℝ))
  · exact_mod_cast Finset.dens_le_dens <| by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hfl : lineAt ⟨x, hx.1⟩ = l := by
        simpa only [f, dif_pos hx.1] using hx.2
      intro a
      rw [← hfl]
      exact hlineAt ⟨x, hx.1⟩ a

/-- Every positive target density eventually forces a subspace of any fixed positive
dimension. -/
lemma exists_eventually_of_density {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → ∀ A : Finset (Fin n → Fin k),
      δ * (k : ℝ) ^ n ≤ #A →
        ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), IsContained V A := by
  classical
  by_cases hk₀ : k = 0
  · subst k
    refine ⟨m, ?_⟩
    intro n hmn A _
    exact ⟨emptyAlphabetSubspace hm hmn, emptyAlphabetSubspace_isContained hm hmn A⟩
  have hk : 0 < k := Nat.pos_of_ne_zero hk₀
  induction m, hm using Nat.le_induction generalizing δ with
  | base =>
      exact ⟨densityOneBound k δ, fun n hn A hA ↦
        exists_one_of_density hDHJ δ hδ n hn A hA⟩
  | succ m hm ih =>
      let q := max 1 (densityOneBound k (δ / 2))
      have hqpos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hq : densityOneBound k (δ / 2) ≤ q := le_max_right _ _
      let : Nonempty (Fin q) := ⟨⟨0, hqpos⟩⟩
      let := lineFintype k q
      let ε := δ / (2 * Fintype.card (Combinatorics.Line (Fin k) (Fin q)))
      have hε : 0 < ε := by
        have hlinecard : 0 < Fintype.card (Combinatorics.Line (Fin k) (Fin q)) :=
          Fintype.card_pos
        dsimp only [ε]
        exact div_pos hδ (by exact_mod_cast mul_pos (by norm_num : 0 < (2 : ℕ)) hlinecard)
      obtain ⟨P, hP⟩ := ih ε hε
      refine ⟨P + q, ?_⟩
      intro n hn A hA
      let p := n - q
      have hqn : q ≤ n := by omega
      have hpq : p + q = n := Nat.sub_add_cancel hqn
      have hPp : P ≤ p := by omega
      let e : Fin p ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr hpq)
      let wordEquiv : (Fin p ⊕ Fin q → Fin k) ≃ (Fin n → Fin k) :=
        e.arrowCongr (Equiv.refl _)
      let A' := A.map wordEquiv.symm.toEmbedding
      have hA' : δ ≤ (A'.dens : ℝ) := by
        simpa only [A', Finset.dens_map_equiv] using density_le_of_card_le hk δ A hA
      obtain ⟨l, hl⟩ := exists_common_dense_line hk hDHJ δ hδ hq A' hA'
      let C := Finset.univ.filter fun x : Fin p → Fin k ↦
        ∀ a, Sum.elim x (l a) ∈ A'
      have hC : ε ≤ (C.dens : ℝ) := by
        simpa only [ε, C] using hl
      obtain ⟨V, hV⟩ := hP p hPp C (card_le_of_density_le hk ε C hC)
      let W₀ : Combinatorics.Subspace (Fin (m + 1)) (Fin k) (Fin p ⊕ Fin q) :=
        (Subspace.concat V (lineToSubspaceFinOne l)).reindex finSumFinEquiv
          (Equiv.refl _) (Equiv.refl _)
      let W : Combinatorics.Subspace (Fin (m + 1)) (Fin k) (Fin n) :=
        W₀.reindex (Equiv.refl _) (Equiv.refl _) e
      refine ⟨W, ?_⟩
      intro z
      let x : Fin m → Fin k := fun i ↦ z (finSumFinEquiv (Sum.inl i))
      let a : Fin k := z (finSumFinEquiv (Sum.inr 0))
      have hx : Sum.elim (V x) (l a) ∈ A' := by
        have hxC : ∀ b, Sum.elim (V x) (l b) ∈ A' := by
          simpa only [C, Finset.mem_filter, Finset.mem_univ, true_and] using hV x
        exact hxC a
      rw [Finset.mem_map_equiv] at hx
      simp only [Equiv.symm_symm] at hx
      convert hx using 1
      funext i
      simp only [W, W₀, Combinatorics.Subspace.reindex_apply, Equiv.refl_apply,
        Equiv.refl_symm]
      change (Subspace.concat V (lineToSubspaceFinOne l)) (z ∘ finSumFinEquiv) (e.symm i) =
        wordEquiv (Sum.elim (V x) (l a)) i
      have hz : z ∘ finSumFinEquiv =
          Sum.elim x (fun _ : Fin 1 ↦ a) := by
        funext j
        cases j with
        | inl j => rfl
        | inr j => exact congrArg z (congrArg finSumFinEquiv (congrArg Sum.inr (Fin.eq_zero j)))
      rw [hz, Subspace.concat_apply, lineToSubspaceFinOne_apply]
      rfl

/-- A bound for multidimensional density Hales--Jewett. -/
noncomputable def densityBound (k m : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 1 ≤ m ∧ 0 < δ ∧ HasDensityHJ k then
    Nat.find (exists_eventually_of_density h.2.2 m h.1 δ h.2.1)
  else 0

lemma densityBound_spec {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityBound k m δ ≤ n) (A : Finset (Fin n → Fin k))
    (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), IsContained V A := by
  classical
  rw [densityBound, dif_pos ⟨hm, hδ, hDHJ⟩] at hn
  exact Nat.find_spec (exists_eventually_of_density hDHJ m hm δ hδ) n hn A hA

/-- Multidimensional density Hales--Jewett follows from the one-dimensional assertion. -/
lemma exists_of_density {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityBound k m δ ≤ n) (A : Finset (Fin n → Fin k))
    (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), IsContained V A :=
  densityBound_spec hDHJ m hm δ hδ n hn A hA

/-- Split the coordinates of a word family into a prefix and a suffix along a cut equivalence. -/
def splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : Finset (Fin p ⊕ Fin q → Fin alphabet) :=
  A.map (e.arrowCongr (Equiv.refl (Fin alphabet))).symm.toEmbedding

@[simp]
lemma mem_splitWords {alphabet p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin alphabet)} {w : Fin p ⊕ Fin q → Fin alphabet} :
    w ∈ splitWords e A ↔ w ∘ e.symm ∈ A := by
  rw [splitWords, Finset.mem_map_equiv, Equiv.symm_symm]
  rfl

@[simp]
lemma dens_splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : (splitWords e A).dens = A.dens := by
  rw [splitWords, Finset.dens_map_equiv]

/-- The canonical cut equivalence associated with a decomposition of the ambient dimension. -/
def cutEquiv {p q n : ℕ} (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- The subspace of a coordinate block whose parameter directions are all of its coordinates. -/
def blockSubspace (α : Type*) (m : ℕ) : Combinatorics.Subspace (Fin m) α (Fin m) where
  idxFun i := Sum.inr i
  proper e := ⟨e, rfl⟩

@[simp]
lemma blockSubspace_apply {α : Type*} {m : ℕ} (x : Fin m → α) : blockSubspace α m x = x := by
  funext i
  exact (blockSubspace α m).apply_inr rfl

/-- Prepend a fixed block of letters to the coordinates of a subspace. -/
def prependFixed {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) : Combinatorics.Subspace η α (Fin (m + p)) where
  idxFun i :=
    match finSumFinEquiv.symm i with
    | Sum.inl j => Sum.inl (u j)
    | Sum.inr j => V.idxFun j
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨finSumFinEquiv (Sum.inr i), by simp only [Equiv.symm_apply_apply, hi]⟩

@[simp]
lemma prependFixed_apply {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) (x : η → α) :
    prependFixed u V x = Sum.elim u (V x) ∘ finSumFinEquiv.symm := by
  funext i
  simp only [Function.comp_apply, Combinatorics.Subspace.coe_apply, prependFixed]
  cases hi : finSumFinEquiv.symm i <;> simp [Combinatorics.Subspace.coe_apply]

/-- Regroup a cut of the coordinates following a fixed block. -/
def prependCoords {m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin m ⊕ Fin r :=
  ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin q))).trans
      (Equiv.sumAssoc (Fin m) (Fin p) (Fin q))).trans ((Equiv.refl (Fin m)).sumCongr e)

/-- Prepend a fixed coordinate block to a cut of the remaining coordinates. -/
def prependCut {m p q r n : ℕ} (h : m + r = n) (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin n :=
  (prependCoords e).trans (cutEquiv h)

/-- Regrouping the coordinates identifies a prepended word with the concatenation of the fixed
block and the cut word. -/
lemma concat_prependFixed {alphabet η m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r)
    (u : Fin m → Fin alphabet) (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCoords e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) := by
  funext s
  cases s with
  | inl a => simp [prependCoords]
  | inr b =>
      cases hb : e.symm b <;> simp [prependCoords, hb]

/-- The same identification stated for the cut of the ambient coordinates. -/
lemma concat_prependFixed_cut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCut h e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) ∘
        (cutEquiv h).symm := by
  rw [← concat_prependFixed e u V x y]
  rfl

/-- The suffix fibers of a prepended cut are the suffix fibers of the family already restricted
to the fixed prefix block. -/
lemma fiber_splitWords_prependCut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (A : Finset (Fin n → Fin alphabet)) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p)) (x : Fin η → Fin alphabet) :
    fiber (splitWords (prependCut h e) A) (prependFixed u V x) =
      fiber (splitWords e (fiber (splitWords (cutEquiv h) A) u)) (V x) := by
  ext y
  simp only [mem_fiber, mem_splitWords]
  rw [concat_prependFixed_cut]

/-- A prefix fiber sparser than the ambient density by `ε` forces another prefix fiber denser
than the ambient density by a fixed amount. -/
lemma exists_denser_fiber {alphabet m q : ℕ} (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε)
    (A : Finset (Fin m ⊕ Fin q → Fin alphabet)) (u₀ : Fin m → Fin alphabet)
    (hu₀ : ((fiber A u₀).dens : ℝ) < (A.dens : ℝ) - ε) :
    ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ m ≤ ((fiber A u).dens : ℝ) := by
  classical
  by_contra! hcon
  have halphabetR : (0 : ℝ) < (alphabet : ℝ) := by exact_mod_cast halphabet
  have hpow : (0 : ℝ) < (alphabet : ℝ) ^ m := pow_pos halphabetR m
  have hcard : (Fintype.card (Fin m → Fin alphabet) : ℝ) = (alphabet : ℝ) ^ m := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
  have hsum : ∑ u : Fin m → Fin alphabet, ((fiber A u).dens : ℝ) =
      (alphabet : ℝ) ^ m * (A.dens : ℝ) := by
    rw [← average_density_fiber A, ← hcard, ← Finset.card_univ, Finset.card_mul_expect]
  have hle : ∑ u : Fin m → Fin alphabet, ((fiber A u).dens : ℝ) ≤
      ∑ u : Fin m → Fin alphabet, (((A.dens : ℝ) + ε / (alphabet : ℝ) ^ m) +
        if u = u₀ then -(ε + ε / (alphabet : ℝ) ^ m) else 0) := by
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : u = u₀
    · rw [hu, if_pos rfl]
      linarith
    · rw [if_neg hu, add_zero]
      linarith [hcon u]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ u₀,
    if_pos (Finset.mem_univ u₀), Finset.card_univ, nsmul_eq_mul, hcard, hsum, mul_add,
    mul_div_cancel₀ ε hpow.ne'] at hle
  linarith [div_pos hε hpow]

/-- Every ambient dimension admits a cut into a prefix carrying a subspace and a nonempty suffix
above which all fibers are almost as dense as the whole family. -/
def VariableCutFibersSufficient (alphabet dimension : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin alphabet),
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ)

/-- The block density-increment argument: one coordinate block either uniformizes all suffix
fibers or increases the working density by a fixed amount, and the density upper bound bounds the
number of increments. -/
private lemma exists_variableCut_of_fuel (alphabet dimension : ℕ) (halphabet : 0 < alphabet)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ t n : ℕ, dimension * (t + 1) < n → ∀ A : Finset (Fin n → Fin alphabet),
      1 ≤ (A.dens : ℝ) + t * (ε / (alphabet : ℝ) ^ dimension) →
      ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
        ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
          ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      intro n hn A hfuel
      have hblock : dimension ≤ dimension * (t + 1) :=
        Nat.le_mul_of_pos_right dimension (Nat.succ_pos t)
      have hd : dimension + (n - dimension) = n := by omega
      have hεpos : 0 < ε / (alphabet : ℝ) ^ dimension :=
        div_pos hε (pow_pos (by exact_mod_cast halphabet) dimension)
      by_cases hsucc :
          ∀ u, (A.dens : ℝ) - ε ≤ ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ)
      · exact ⟨dimension, n - dimension, cutEquiv hd, by omega,
          blockSubspace (Fin alphabet) dimension, by simpa only [blockSubspace_apply] using hsucc⟩
      push Not at hsucc
      obtain ⟨u₀, hu₀⟩ := hsucc
      obtain ⟨u, hu⟩ := exists_denser_fiber halphabet hε (splitWords (cutEquiv hd) A) u₀
        (by rwa [dens_splitWords])
      rw [dens_splitWords] at hu
      have hu₁ : ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ) ≤ 1 := by
        exact_mod_cast Finset.dens_le_one (s := fiber (splitWords (cutEquiv hd) A) u)
      have htR : (1 : ℝ) ≤ (t : ℝ) := by
        nlinarith [mul_pos hεpos hεpos]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by
        have : 1 ≤ t := by exact_mod_cast htR
        omega⟩
      have hstep : dimension * (s + 1 + 1) = dimension * (s + 1) + dimension := by ring
      obtain ⟨p, q, e, hq, V, hV⟩ := ih s (by omega) (n - dimension) (by omega)
        (fiber (splitWords (cutEquiv hd) A) u)
        (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hfuel; linarith)
      refine ⟨dimension + p, q, prependCut hd e, hq, prependFixed u V, ?_⟩
      intro x
      rw [fiber_splitWords_prependCut]
      linarith [hV x]

/-- Every sufficiently large ambient dimension is sufficient for variable-cut uniform fibers. -/
lemma exists_eventually_variableCutFibersSufficient (alphabet dimension : ℕ)
    (hdimension : 1 ≤ dimension) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, VariableCutFibersSufficient alphabet dimension ε n := by
  classical
  by_cases halphabet : alphabet = 0
  · subst alphabet
    refine ⟨dimension + 1, ?_⟩
    intro n hn A
    refine ⟨dimension, n - dimension, cutEquiv (by omega), by omega,
      emptyAlphabetSubspace hdimension le_rfl, ?_⟩
    intro x
    exact Fin.elim0 (x ⟨0, hdimension⟩)
  have halphabet₀ : 0 < alphabet := Nat.pos_of_ne_zero halphabet
  have hεpos : 0 < ε / (alphabet : ℝ) ^ dimension :=
    div_pos hε (pow_pos (by exact_mod_cast halphabet₀) dimension)
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / (ε / (alphabet : ℝ) ^ dimension))
  refine ⟨dimension * (t + 1) + 1, ?_⟩
  intro n hn A
  apply exists_variableCut_of_fuel alphabet dimension halphabet₀ hε t n (by omega) A
  rw [div_lt_iff₀ hεpos] at ht
  linarith [NNRat.cast_nonneg (α := ℝ) A.dens]

/-- A sufficient ambient dimension for the variable-cut uniform-fibers lemma. -/
noncomputable def variableCutFibersBound (alphabet dimension : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact if h : 1 ≤ dimension ∧ 0 < ε then
    Nat.find (exists_eventually_variableCutFibersSufficient alphabet dimension h.1 h.2)
  else 0

/-- The selected variable-cut bound is sufficient in every larger ambient dimension. -/
lemma variableCutFibersBound_spec (alphabet dimension n : ℕ) (hdimension : 1 ≤ dimension)
    {ε : ℝ} (hε : 0 < ε) (hn : variableCutFibersBound alphabet dimension ε ≤ n) :
    VariableCutFibersSufficient alphabet dimension ε n := by
  classical
  rw [variableCutFibersBound, dif_pos ⟨hdimension, hε⟩] at hn
  exact Nat.find_spec
    (exists_eventually_variableCutFibersSufficient alphabet dimension hdimension hε) n hn

/-- Averaging restricted-parameter slice densities over suffixes equals averaging their ambient
fiber densities over restricted parameter words. -/
lemma average_restrictedParameterSlice {k M : ℕ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι) :
    Finset.expect Finset.univ (fun y : κ → Fin (k + 1) ↦
      ((Finset.univ.filter fun x : Fin M → Fin k ↦
        Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)) =
      Finset.expect Finset.univ (fun x : Fin M → Fin k ↦
        ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) := by
  simp_rw [← Finset.expect_indicator_one]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  by_cases h : Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A <;> simp [h]

/-- Averaging a pointwise-dense family of suffix fibers produces one suffix above which the
restricted parameter family is dense. -/
lemma exists_dense_suffix_of_restricted_fibers {k M : ℕ} (hk : 0 < k) (δ : ℝ)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι)
    (hW : ∀ x : Fin M → Fin k,
      δ / 2 ≤ ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :
    ∃ y : κ → Fin (k + 1),
      δ / 2 ≤
        ((Finset.univ.filter fun x : Fin M → Fin k ↦
          Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have havg : δ / 2 ≤
      Finset.expect Finset.univ (fun y : κ → Fin (k + 1) ↦
        ((Finset.univ.filter fun x : Fin M → Fin k ↦
          Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)) := by
    rw [average_restrictedParameterSlice]
    exact Finset.le_expect Finset.univ_nonempty fun x _ ↦ hW x
  by_contra! h
  apply (not_lt_of_ge havg)
  apply Finset.expect_lt
  · intro y _
    exact (h y).le
  · exact ⟨fun _ ↦ 0, Finset.mem_univ _, h (fun _ ↦ 0)⟩

/-- Extend a restricted parameter subspace to the full alphabet, attach a fixed suffix, and
transport the resulting subspace along an equivalence of ambient coordinates. -/
lemma extend_restricted_subspace {k m M : ℕ} {ι κ ζ : Type*}
    [DecidableEq (ζ → Fin (k + 1))] (e : ι ⊕ κ ≃ ζ)
    (A : Finset (ζ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι) (y : κ → Fin (k + 1))
    (S : Combinatorics.Subspace (Fin m) (Fin k) (Fin M))
    (hS : ∀ x, (Sum.elim (W (Fin.castSucc ∘ S x)) y) ∘ e.symm ∈ A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ζ,
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  let lift_S : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M) :=
    { idxFun := fun i ↦ (S.idxFun i).map (Fin.castSuccEmb : Fin k → Fin (k + 1)) id
      proper := fun e ↦ by
        obtain ⟨i, hi⟩ := S.proper e
        refine ⟨i, ?_⟩
        simp [hi] }
  have h_lift_eval (x : Fin m → Fin k) : lift_S (Fin.castSuccEmb ∘ x) = Fin.castSucc ∘ S x := by
    ext i
    cases hi : S.idxFun i <;> simp [lift_S, Combinatorics.Subspace.coe_apply, hi]
  let concat_suffix : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ζ :=
    { idxFun := fun c ↦
        match e.symm c with
        | Sum.inl i => W.idxFun i
        | Sum.inr j => Sum.inl (y j)
      proper := fun e' ↦ by
        obtain ⟨i, hi⟩ := W.proper e'
        refine ⟨e (Sum.inl i), ?_⟩
        simp [hi] }
  have h_concat_suffix_eval (z : Fin M → Fin (k + 1)) :
      concat_suffix z = (Sum.elim (W z) y) ∘ e.symm := by
    ext c
    simp only [Subspace.coe_apply, Function.comp_apply, concat_suffix]
    cases e.symm c <;> simp [Combinatorics.Subspace.coe_apply]
  let V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ζ :=
    compose concat_suffix lift_S
  refine ⟨V, ?_⟩
  intro w hw
  rw [restrictAlphabet, Finset.mem_image] at hw
  rcases hw with ⟨x, _, rfl⟩
  rw [compose_apply, h_lift_eval x, h_concat_suffix_eval (Fin.castSucc ∘ S x)]
  exact hS x

/-- For the empty restricted alphabet, the restricted range is empty as soon as the parameter
dimension is positive. -/
lemma exists_empty_restrictAlphabet_subset {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : Finset (Fin n → Fin 1)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin 1) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  let V : Combinatorics.Subspace (Fin m) (Fin 1) (Fin n) :=
    { idxFun := fun i ↦ if hi : i.val < m then Sum.inr ⟨i.val, hi⟩ else Sum.inl 0
      proper := fun e ↦ by
        refine ⟨Fin.castLE hmn e, ?_⟩
        simp only [Fin.castLE, e.isLt, ↓reduceDIte] }
  refine ⟨V, ?_⟩
  intro w hw
  simp only [restrictAlphabet, Finset.mem_image, Finset.mem_univ, true_and] at hw
  obtain ⟨x, _⟩ := hw
  exact Fin.elim0 (x ⟨0, Nat.zero_lt_of_lt hm⟩)

/-- The restricted-alphabet conclusion holds in every sufficiently large dimension. -/
lemma exists_eventually_restrictAlphabet_subset {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → ∀ A : Finset (Fin n → Fin (k + 1)),
      δ * (k + 1 : ℝ) ^ n ≤ #A →
        ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
          restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  classical
  by_cases hk₀ : k = 0
  · subst k
    refine ⟨m, ?_⟩
    intro n hmn A _
    exact exists_empty_restrictAlphabet_subset hm hmn A
  have hk : 0 < k := Nat.pos_of_ne_zero hk₀
  let M := max 1 (densityBound k m (δ / 2))
  refine ⟨variableCutFibersBound (k + 1) M (δ / 2), ?_⟩
  intro n hn A hA
  have hM : 1 ≤ M := le_max_left _ _
  have hA' : δ ≤ (A.dens : ℝ) := by
    apply density_le_of_card_le (Nat.zero_lt_succ k) δ A
    convert hA using 1
    norm_num
  obtain ⟨p, q, e, _hq, W, hW⟩ :=
    variableCutFibersBound_spec (k + 1) M n hM (by linarith) hn A
  obtain ⟨y, hy⟩ :=
    exists_dense_suffix_of_restricted_fibers hk δ (splitWords e A) W fun x ↦ by
      linarith [hW (Fin.castSucc ∘ x)]
  let B := Finset.univ.filter fun x : Fin M → Fin k ↦
    Sum.elim (W (Fin.castSucc ∘ x)) y ∈ splitWords e A
  obtain ⟨S, hS⟩ :=
    exists_of_density hDHJ m hm (δ / 2) (by linarith) M (le_max_right _ _) B
      (card_le_of_density_le hk (δ / 2) B (by simpa only [B] using hy))
  apply extend_restricted_subspace e A W y S
  intro x
  rw [← mem_splitWords]
  simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hS x

/-- A bound for the restricted-alphabet subspace lemma. -/
noncomputable def restrictAlphabetBound (k m : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 1 ≤ m ∧ 0 < δ ∧ HasDensityHJ k then
    Nat.find (exists_eventually_restrictAlphabet_subset h.2.2 m h.1 δ h.2.1)
  else 0

lemma restrictAlphabetBound_spec {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : restrictAlphabetBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  classical
  rw [restrictAlphabetBound, dif_pos ⟨hm, hδ, hDHJ⟩] at hn
  exact Nat.find_spec (exists_eventually_restrictAlphabet_subset hDHJ m hm δ hδ) n hn A hA

/-- A dense family over `Fin (k+1)` contains the `Fin k` restriction of a subspace. -/
lemma exists_restrictAlphabet_subset {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : restrictAlphabetBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1)))
    (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A :=
  restrictAlphabetBound_spec hDHJ m hm δ hδ n hn A hA

end Subspace
end DensityHalesJewett

end

section

/- From DensityHalesJewett.DensityIncrement.Parameters by Gabriel Dahia. -/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

namespace Parameters

/-- A positive dimension selected from the density Hales--Jewett assertion when available. -/
noncomputable def m₀ (k : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 0 < δ ∧ HasDensityHJ k then
    Nat.succ <| Nat.find <| h.2 (δ / 4) (by linarith)
  else 1

lemma m₀_pos (k : ℕ) (δ : ℝ) : 0 < m₀ k δ := by
  classical
  unfold m₀
  split <;> simp

/-- The selected dimension is antitone in the density threshold. -/
lemma m₀_antitone {k : ℕ} (hDHJ : HasDensityHJ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : m₀ k ρ ≤ m₀ k δ := by
  classical
  rw [m₀, dif_pos ⟨hδ.trans_le hδρ, hDHJ⟩, m₀, dif_pos ⟨hδ, hDHJ⟩]
  apply Nat.succ_le_succ
  apply Nat.find_min'
  intro n hn A hA
  exact Nat.find_spec (hDHJ (δ / 4) (by linarith)) n hn A (le_trans (by gcongr) hA)

/-- The denominator in the parameter definition grows with the selected dimension. -/
lemma power_difference_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m ≤
      ((k + 1 : ℕ) : ℝ) ^ n - (k : ℝ) ^ n := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    apply ih.trans
    rw [Nat.cast_add, Nat.cast_one]
    suffices 0 ≤ (k : ℝ) * (((k + 1 : ℕ) : ℝ) ^ n - (k : ℝ) ^ n) by
      rw [Nat.cast_add, Nat.cast_one] at this
      nlinarith [pow_nonneg (by positivity : 0 ≤ (k : ℝ)) n]
    apply mul_nonneg
    · positivity
    · apply sub_nonneg.mpr
      apply pow_le_pow_left₀
      · positivity
      · exact_mod_cast Nat.le_succ k

/-- The denominator defining `θ` is positive for every admissible alphabet and density. -/
lemma θ_denominator_pos {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) :
    0 < ((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ := by
  apply sub_pos.mpr
  apply pow_lt_pow_left₀
  · exact_mod_cast Nat.lt_succ_self k
  · positivity
  · exact Nat.ne_of_gt <| m₀_pos k δ

/-- The correlated-fibers threshold attached to an alphabet size and density. -/
noncomputable def θ (k : ℕ) (δ : ℝ) : ℝ :=
  (δ / 4) /
    (((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ)

/-- The threshold is monotone in the density parameter. -/
lemma θ_mono_of_dhj {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : θ k δ ≤ θ k ρ := by
  unfold θ
  refine div_le_div₀ ?_ (by linarith) (θ_denominator_pos hk ρ) ?_
  · exact div_nonneg (hδ.trans_le hδρ).le (by norm_num)
  · exact power_difference_mono k <| m₀_antitone hDHJ hδ hδρ

/-- The threshold is monotone even when the density Hales--Jewett assertion is unavailable. -/
lemma θ_mono {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : θ k δ ≤ θ k ρ := by
  classical
  by_cases hDHJ : HasDensityHJ k
  · exact θ_mono_of_dhj hk hDHJ hδ hδρ
  · unfold θ
    rw [m₀, dif_neg (fun h ↦ hDHJ h.2), m₀, dif_neg (fun h ↦ hDHJ h.2)]
    apply div_le_div_of_nonneg_right
    · linarith
    · rw [pow_one, pow_one, Nat.cast_add, Nat.cast_one]
      linarith

lemma θ_pos {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < θ k δ := by
  unfold θ
  exact div_pos (by positivity) (θ_denominator_pos hk δ)

/-- The error tolerance attached to an alphabet size and density. -/
noncomputable def η (k : ℕ) (δ : ℝ) : ℝ :=
  min (δ * θ k δ / 48) (min (θ k δ / 4) (δ / 6))

/-- The error tolerance is monotone in the density parameter. -/
lemma η_mono {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : η k δ ≤ η k ρ := by
  unfold η
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ (θ_mono hk hδ hδρ) (θ_pos hk hδ).le
        (hδ.trans_le hδρ).le
    · norm_num
  · exact div_le_div_of_nonneg_right (θ_mono hk hδ hδρ) (by norm_num)
  · exact div_le_div_of_nonneg_right hδρ (by norm_num)

lemma η_pos {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < η k δ := by
  unfold η
  apply lt_min
  · positivity [θ_pos hk hδ]
  · apply lt_min
    · positivity [θ_pos hk hδ]
    · positivity

/-- The density increment attached to an alphabet size and density. -/
noncomputable def γ (k : ℕ) (δ : ℝ) : ℝ :=
  min (δ * η k δ ^ 2 / k) (min (η k δ ^ 2 / 2) (3 * η k δ))

/-- The increment is monotone in the density parameter. -/
lemma γ_mono {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : γ k δ ≤ γ k ρ := by
  unfold γ
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · apply mul_le_mul hδρ
      · exact (sq_le_sq₀ (η_pos hk hδ).le
          (η_pos hk (hδ.trans_le hδρ)).le).mpr (η_mono hk hδ hδρ)
      · positivity
      · exact (hδ.trans_le hδρ).le
    · positivity
  · apply div_le_div_of_nonneg_right
    · exact (sq_le_sq₀ (η_pos hk hδ).le
        (η_pos hk (hδ.trans_le hδρ)).le).mpr (η_mono hk hδ hδρ)
    · norm_num
  · exact mul_le_mul_of_nonneg_left (η_mono hk hδ hδρ) (by norm_num)

lemma γ_pos {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < γ k δ := by
  unfold γ
  positivity [η_pos hk hδ]

lemma η_lt_θ_div_two {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    η k δ < θ k δ / 2 := by
  unfold η
  apply lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
  linarith [θ_pos hk hδ]

lemma η_le_δ_div_six (k : ℕ) (δ : ℝ) : η k δ ≤ δ / 6 := by
  unfold η
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma γ_le_η_sq_div_two (k : ℕ) (δ : ℝ) : γ k δ ≤ η k δ ^ 2 / 2 := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_left _ _)

lemma γ_le_three_mul_η (k : ℕ) (δ : ℝ) : γ k δ ≤ 3 * η k δ := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The increment parameters can be chosen uniformly above a fixed positive density floor. -/
lemma γ_mono_lowerBound {k : ℕ} (hk : 2 ≤ k) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    0 < γ k δ₀ ∧ ∀ ρ, δ₀ ≤ ρ → γ k δ₀ ≤ γ k ρ := by
  constructor
  · exact γ_pos hk hδ₀
  · intro ρ hδρ
    exact γ_mono hk hδ₀ hδρ

/-- The correlated-fiber threshold is at most one in the admissible parameter range. -/
lemma θ_le_one {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ₁ : δ ≤ 1) :
    θ k δ ≤ 1 := by
  unfold θ
  have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ :=
    θ_denominator_pos hk δ
  have h_one_le_diff : 1 ≤ ((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ := by
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 1 - (k : ℝ) ^ 1 = (1 : ℝ) := by norm_num
    simpa [h1] using power_difference_mono k (Nat.succ_le_of_lt (m₀_pos k δ))
  apply (div_le_one hden_pos).mpr
  linarith [hδ₁, h_one_le_diff]

/-- The numerical parameters turn the absolute density left outside a large intersection into
the required relative density gain. -/
lemma large_intersection_complement_gain {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    (δ + 6 * η k δ) * (1 - θ k δ / 4) ≤ δ - 3 * η k δ := by
  have hη : η k δ ≤ δ * θ k δ / 48 :=
    min_le_left (δ * θ k δ / 48) (min (θ k δ / 4) (δ / 6))
  nlinarith [hη, θ_pos hk hδ₀, η_pos hk hδ₀,
    mul_nonneg hδ₀.le (θ_pos hk hδ₀).le,
    mul_nonneg (η_pos hk hδ₀).le (θ_pos hk hδ₀).le]

end Parameters

end DensityHalesJewett

end

section

/- From DensityHalesJewett.Insensitive by Gabriel Dahia. -/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- Two words are equivalent after freely interchanging the letters `i` and `j`. -/
def InsensitiveEquiv {α ι : Type*} (i j : α) (x y : ι → α) : Prop :=
  ∀ a, a ≠ i → a ≠ j → ∀ c, (x c = a ↔ y c = a)

/-- Membership in an `(i,j)`-insensitive family is constant on insensitive-equivalence classes. -/
def IsInsensitive {α ι : Type*} (i j : α) (D : Finset (ι → α)) : Prop :=
  ∀ ⦃x y⦄, InsensitiveEquiv i j x y → (x ∈ D ↔ y ∈ D)

/-- Transport a word family along an equivalence of coordinate types. -/
def transportWords {α ι ι' : Type*}
    (e : ι ≃ ι') (D : Finset (ι → α)) : Finset (ι' → α) :=
  D.map ((e.arrowCongr (Equiv.refl α)).toEmbedding)

@[simp]
lemma mem_transportWords {α ι ι' : Type*}
    {e : ι ≃ ι'} {D : Finset (ι → α)} {w : ι' → α} :
    w ∈ transportWords e D ↔ w ∘ e ∈ D := by
  rw [transportWords, Finset.mem_map_equiv]
  rfl

@[simp]
lemma dens_transportWords {α ι ι' : Type*} [Fintype (ι → α)] [Fintype (ι' → α)]
    (e : ι ≃ ι') (D : Finset (ι → α)) : (transportWords e D).dens = D.dens := by
  rw [transportWords, Finset.dens_map_equiv]

/-- Fix the coordinates outside a designated block, keeping a subspace on the block. -/
def transportSubspace {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) : Combinatorics.Subspace η α ι where
  idxFun c := Sum.elim (fun a ↦ Sum.inl (z a)) V.idxFun (e c)
  proper x := by
    obtain ⟨c, hc⟩ := V.proper x
    exact ⟨e.symm (Sum.inr c), by simp only [Equiv.apply_symm_apply, Sum.elim_inr, hc]⟩

@[simp]
lemma transportSubspace_apply {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) (x : η → α) :
    transportSubspace e z V x = Sum.elim z (V x) ∘ e := by
  funext c
  simp only [Combinatorics.Subspace.coe_apply, transportSubspace, Function.comp_apply]
  cases e c <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Combinatorics.Subspace.coe_apply]

namespace IsInsensitive

/-- Reindexing coordinates preserves insensitivity. -/
lemma reindex {α ι ι' : Type*}
    {i j : α} {D : Finset (ι → α)} (e : ι ≃ ι') (hD : IsInsensitive i j D) :
    IsInsensitive i j (DensityHalesJewett.transportWords e D) := by
  intro x y hxy
  simp only [mem_transportWords]
  apply hD
  intro a hai haj c
  exact hxy a hai haj (e c)

/-- Fixing a prefix of coordinates preserves insensitivity of the remaining section. -/
lemma fiberSection {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) (v : ι → α) :
    IsInsensitive i j (DensityHalesJewett.fiber D v) := by
  intro x y hxy
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => simp only [Sum.elim_inl]
  | inr c => exact hxy a hai haj c

/-- Complements preserve insensitivity. -/
lemma compl {α ι : Type*} [Fintype (ι → α)] [DecidableEq (ι → α)]
    {i j : α} {D : Finset (ι → α)} (hD : IsInsensitive i j D) :
    IsInsensitive i j Dᶜ := by
  intro x y hxy
  simp only [mem_compl, hD hxy]

/-- The part of `D` left uncovered by a set of subspaces. -/
noncomputable def uncovered {η α ι : Type*} [Fintype (η → α)]
    [DecidableEq (ι → α)] (D : Finset (ι → α))
    (𝒱 : Set (Combinatorics.Subspace η α ι)) : Finset (ι → α) := by
  classical
  exact D.filter fun w ↦ ∀ V ∈ 𝒱, w ∉ Subspace.range V

/-- The intersection of a finite indexed family of finite sets. -/
noncomputable def intersection {r : ℕ} {X : Type*} [Fintype X]
    (D : Fin r → Finset X) : Finset X := by
  classical
  exact Finset.univ.inf D

@[simp]
lemma mem_intersection {r : ℕ} {X : Type*} [Fintype X]
    {D : Fin r → Finset X} {x : X} :
    x ∈ intersection D ↔ ∀ i, x ∈ D i := by
  simp [intersection, ← Finset.singleton_subset_iff, Finset.le_inf_iff]

/-- An ambient dimension is sufficient for tiling every dense one-pair insensitive family. -/
def TilingSufficient (k m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ i : Fin k, ∀ D : Finset (Fin n → Fin (k + 1)),
    IsInsensitive i.castSucc (Fin.last k) D →
    2 * β ≤ (D.dens : ℝ) →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      𝒱.Finite ∧
      (∀ V ∈ 𝒱, Subspace.IsContained V D) ∧
      (𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (Fin n → Fin (k + 1)))) ∧
      ((uncovered D 𝒱).dens : ℝ) < 2 * β

/-- Differences preserve insensitivity. -/
lemma sdiff {α ι : Type*} [DecidableEq (ι → α)]
    {i j : α} {D E : Finset (ι → α)} (hD : IsInsensitive i j D)
    (hE : IsInsensitive i j E) : IsInsensitive i j (D \ E) := by
  intro x y hxy
  simp [hD hxy, hE hxy]

/-- Insensitive-equivalent prefixes have the same section. -/
lemma fiber_congr {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) {v w : ι → α}
    (hvw : InsensitiveEquiv i j v w) :
    DensityHalesJewett.fiber D v = DensityHalesJewett.fiber D w := by
  ext y
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => exact hvw a hai haj c
  | inr c => simp only [Sum.elim_inr]

end IsInsensitive

/-- Regrouping the coordinates of a word with a fixed prefix and a split tail. -/
private lemma concat_comp_regroup {α ω ν ν₁ ν₂ : Type*} (s : ν ≃ ν₁ ⊕ ν₂)
    (u : ω → α) (r : ν₁ → α) (x : ν₂ → α) :
    Sum.elim (Sum.elim u r) x ∘
        (((Equiv.refl ω).sumCongr s).trans (Equiv.sumAssoc ω ν₁ ν₂).symm) =
      Sum.elim u (Sum.elim r x ∘ s) := by
  funext c
  cases c with
  | inl a => simp [Equiv.sumAssoc]
  | inr n => cases hn : s n <;> simp [Equiv.sumAssoc, hn]

/-- The same regrouping stated after a coordinate splitting of the ambient type. -/
private lemma concat_comp_regroup_trans {α ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν)
    (s : ν ≃ ν₁ ⊕ ν₂) (u : ω → α) (r : ν₁ → α) (x : ν₂ → α) :
    Sum.elim (Sum.elim u r) x ∘
        (e.trans (((Equiv.refl ω).sumCongr s).trans (Equiv.sumAssoc ω ν₁ ν₂).symm)) =
      Sum.elim u (Sum.elim r x ∘ s) ∘ e := by
  rw [← concat_comp_regroup s u r x]
  rfl

/-- Sections over the last block of a split tail are sections of sections. -/
private lemma fiber_transportWords_regroup {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (U : Finset (ι → α)) (u : ω → α) (r : ν₁ → α) :
    DensityHalesJewett.fiber
        (transportWords (e.trans (((Equiv.refl ω).sumCongr s).trans
          (Equiv.sumAssoc ω ν₁ ν₂).symm)) U) (Sum.elim u r) =
      DensityHalesJewett.fiber
        (transportWords s (DensityHalesJewett.fiber (transportWords e U) u)) r := by
  ext x
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup_trans]

/-- A word is the concatenation of its parts along a coordinate splitting. -/
private lemma eq_concat_parts {α ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (w : ι → α) :
    Sum.elim (fun a ↦ w (e.symm (Sum.inl a)))
        (fun n ↦ w (e.symm (Sum.inr n))) ∘ e = w := by
  simpa [Function.comp_def] using congrArg (· ∘ e) (Sum.elim_comp_inl_inr (w ∘ e.symm))

/-- Sections commute with set difference. -/
private lemma fiber_transportWords_sdiff {α ι ω ν : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ω]
    [Fintype ν] [DecidableEq ν]
    (e : ι ≃ ω ⊕ ν) (A B : Finset (ι → α)) (v : ω → α) :
    DensityHalesJewett.fiber (transportWords e (A \ B)) v =
      DensityHalesJewett.fiber (transportWords e A) v \
        DensityHalesJewett.fiber (transportWords e B) v := by
  ext y
  simp only [Finset.mem_sdiff, mem_fiber, mem_transportWords]

/-- Removing a subset from a family subtracts its density. -/
private lemma dens_sdiff_of_subset {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X}
    (h : B ⊆ A) : (((A \ B).dens : ℝ)) = (A.dens : ℝ) - (B.dens : ℝ) := by
  push_cast [← Finset.dens_sdiff_add_dens_eq_dens h]
  ring

/-- A nonempty family occupies at least one point of the ambient cube. -/
private lemma one_div_card_le_dens {X : Type*} [Fintype X] {A : Finset X} (h : A.Nonempty) :
    1 / (Fintype.card X : ℝ) ≤ (A.dens : ℝ) := by
  rw [Finset.nnratCast_dens]
  gcongr
  exact_mod_cast h.card_pos

/-- An insensitive family that is dense in a large enough block contains a full subspace: the
restricted-alphabet subspace lemma supplies the `Fin k`-restricted range, and insensitivity
upgrades containment to the whole parameter cube. -/
lemma exists_isContained_of_insensitive {k m b : ℕ} (hDHJ : HasDensityHJ k) (hm : 1 ≤ m)
    (i : Fin k) {β : ℝ} (hβ : 0 < β) (hb : Subspace.restrictAlphabetBound k m β ≤ b)
    (E : Finset (Fin b → Fin (k + 1)))
    (hE : IsInsensitive i.castSucc (Fin.last k) E) (hdens : β ≤ (E.dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E := by
  obtain ⟨V, hV⟩ :=
    Subspace.exists_restrictAlphabet_subset hDHJ m hm β hβ b hb E
      (by exact_mod_cast Subspace.card_le_of_density_le (k := k + 1) (Nat.succ_pos k) β E hdens)
  refine ⟨V, ?_⟩
  intro x
  refine (hE ?_).mpr
    (hV (Finset.mem_image.mpr ⟨fun e ↦ if h : x e = Fin.last k then i else (x e).castPred h,
      Finset.mem_univ _, rfl⟩))
  intro a hai hal c
  cases hc : V.idxFun c with
  | inl t => simp only [V.apply_inl hc]
  | inr e =>
      simp only [V.apply_inr hc, Function.comp_apply]
      by_cases hx : x e = Fin.last k
      · rw [dif_pos hx, hx, Fin.castSuccEmb_apply]
        apply iff_of_false
        · intro h
          exact hal h.symm
        · intro h
          exact hai h.symm
      · rw [dif_neg hx, Fin.castSuccEmb_apply, Fin.castSucc_castPred]

/-- The two block orders describe the same ambient word. -/
private lemma concat_comp_swap {α ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂)
    (u : ω → α) (y : ν₁ → α) (x : ν₂ → α) :
    Sum.elim (Sum.elim u y) x ∘
        (e.trans (((Equiv.refl ω).sumCongr s).trans (Equiv.sumAssoc ω ν₁ ν₂).symm)) =
      Sum.elim (Sum.elim u x) y ∘
        (e.trans (((Equiv.refl ω).sumCongr (s.trans (Equiv.sumComm ν₁ ν₂))).trans
          (Equiv.sumAssoc ω ν₂ ν₁).symm)) := by
  rw [concat_comp_regroup_trans, concat_comp_regroup_trans]
  refine congrArg (· ∘ e) (congrArg (Sum.elim u) ?_)
  funext n
  cases hn : s n <;> simp [hn]

/-- A canonical subspace contained in a family, depending on nothing but the family. -/
noncomputable def pickSubspace {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    (E : Finset (Fin b → Fin (k + 1))) :
    Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b) := by
  classical
  exact if h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E then Classical.choose h
    else Subspace.repeatInitial (Fin (k + 1)) hm hmb

lemma pickSubspace_isContained {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E) :
    Subspace.IsContained (pickSubspace hm hmb E) E := by
  classical
  rw [pickSubspace, dif_pos h]
  exact Classical.choose_spec h

namespace IsInsensitive

/-- Nothing is covered by an empty family of subspaces. -/
@[simp]
private lemma uncovered_empty {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) :
    uncovered D (∅ : Set (Combinatorics.Subspace η α ι)) = D := by
  simp only [uncovered, Set.mem_empty_iff_false, false_implies, implies_true,
    Finset.filter_true_of_mem]

/-- Fix an initial coordinate block and place a subspace on the remaining coordinates. -/
private def padExtraSubspace {α η : Type*} {r N n : ℕ}
    (e : Fin r ⊕ Fin N ≃ Fin n) (z : Fin r → α)
    (V : Combinatorics.Subspace η α (Fin N)) :
    Combinatorics.Subspace η α (Fin n) where
  idxFun i :=
    match e.symm i with
    | Sum.inl j => Sum.inl (z j)
    | Sum.inr j => V.idxFun j
  proper a := by
    obtain ⟨i, hi⟩ := V.proper a
    refine ⟨e (Sum.inr i), ?_⟩
    simp only [Equiv.symm_apply_apply, hi]

@[simp]
private lemma padExtraSubspace_apply {α η : Type*} {r N n : ℕ}
    (e : Fin r ⊕ Fin N ≃ Fin n) (z : Fin r → α)
    (V : Combinatorics.Subspace η α (Fin N)) (x : η → α) :
    padExtraSubspace e z V x =
      Sum.elim z (V x) ∘ e.symm := by
  funext i
  cases hi : e.symm i <;>
    simp [padExtraSubspace, Combinatorics.Subspace.coe_apply, hi, Sum.elim, Function.comp_apply]

/-- Fiberwise tiles remain finite, contained, and disjoint after their fixed prefixes are padded
back into the ambient cube. -/
private lemma padded_tiles_facts {α η : Type*} [Fintype α] [Fintype (η → α)]
    [DecidableEq α] {r N n : ℕ}
    (e : Fin r ⊕ Fin N ≃ Fin n) (D : Finset (Fin n → α))
    (tiles : (Fin r → α) → Set (Combinatorics.Subspace η α (Fin N)))
    (hfinite : ∀ z, (tiles z).Finite)
    (hcontained : ∀ z V, V ∈ tiles z →
      Subspace.IsContained V (fiber (D.map
        (e.arrowCongr (Equiv.refl α)).symm.toEmbedding) z))
    (hpairwise : ∀ z, (tiles z).PairwiseDisjoint fun V ↦
      (Subspace.range V : Set (Fin N → α))) :
    let global : Set (Combinatorics.Subspace η α (Fin n)) :=
      ⋃ z, padExtraSubspace e z '' tiles z
    global.Finite ∧
      (∀ V ∈ global, Subspace.IsContained V D) ∧
      (global.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (Fin n → α))) := by
  classical
  dsimp only
  refine ⟨Set.finite_iUnion fun z ↦ (hfinite z).image (padExtraSubspace e z), ?_, ?_⟩
  · intro U hU x
    simp only [Set.mem_iUnion, Set.mem_image] at hU
    obtain ⟨z, V, hV, rfl⟩ := hU
    have hx := hcontained z V hV x
    simp only [mem_fiber, Finset.mem_map_equiv, Equiv.symm_symm] at hx
    simpa [padExtraSubspace_apply, Equiv.arrowCongr] using hx
  · rw [Set.pairwiseDisjoint_iff]
    intro U hU U' hU' hcommon
    simp only [Set.mem_iUnion, Set.mem_image] at hU hU'
    obtain ⟨z, V, hV, rfl⟩ := hU
    obtain ⟨z', V', hV', rfl⟩ := hU'
    obtain ⟨w, hw, hw'⟩ := hcommon
    obtain ⟨x, hx⟩ := Subspace.mem_range.mp hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.mp hw'
    have hzx : Sum.elim z (V x) = Sum.elim z' (V' x') := by
      funext c
      simpa only [padExtraSubspace_apply, Function.comp_apply, Equiv.symm_apply_apply] using
        congrFun (hx.trans hx'.symm) (e c)
    have hzz : z = z' := funext fun j ↦ congrFun hzx (Sum.inl j)
    subst z'
    apply congrArg (padExtraSubspace e z)
    apply Set.pairwiseDisjoint_iff.mp (hpairwise z) hV hV'
    refine ⟨V x, Subspace.mem_range.mpr ⟨x, rfl⟩,
      Subspace.mem_range.mpr ⟨x', ?_⟩⟩
    exact funext fun j ↦ (congrFun hzx (Sum.inr j)).symm

/-- After padding fiberwise tiles, the uncovered part of each fiber is exactly the uncovered part
of the corresponding local family. -/
private lemma fiber_uncovered_padded {α η : Type*} [Fintype α] [Fintype (η → α)]
    [DecidableEq α] {r N n : ℕ}
    (e : Fin r ⊕ Fin N ≃ Fin n) (D : Finset (Fin n → α))
    (tiles : (Fin r → α) → Set (Combinatorics.Subspace η α (Fin N)))
    (z : Fin r → α) :
    let wordEquiv := e.arrowCongr (Equiv.refl α)
    let global : Set (Combinatorics.Subspace η α (Fin n)) :=
      ⋃ z, padExtraSubspace e z '' tiles z
    fiber ((uncovered D global).map wordEquiv.symm.toEmbedding) z =
      uncovered (fiber (D.map wordEquiv.symm.toEmbedding) z) (tiles z) := by
  classical
  dsimp only
  ext y
  simp only [mem_fiber, Finset.mem_map_equiv, uncovered, Finset.mem_filter]
  constructor
  · rintro ⟨hyD, hyfree⟩
    refine ⟨hyD, ?_⟩
    intro V hV hyV
    apply hyfree (padExtraSubspace e z V)
    · exact Set.mem_iUnion_of_mem z <| Set.mem_image_of_mem _ hV
    · obtain ⟨x, hx⟩ := Subspace.mem_range.mp hyV
      exact Subspace.mem_range.mpr ⟨x, by
        simp [padExtraSubspace_apply, Equiv.arrowCongr, hx]⟩
  · rintro ⟨hyD, hyfree⟩
    refine ⟨hyD, ?_⟩
    intro U hU hyU
    simp only [Set.mem_iUnion, Set.mem_image] at hU
    obtain ⟨z', V, hV, rfl⟩ := hU
    obtain ⟨x, hx⟩ := Subspace.mem_range.mp hyU
    have hconcat : Sum.elim z y = Sum.elim z' (V x) := by
      apply (e.arrowCongr (Equiv.refl α)).injective
      simpa [padExtraSubspace_apply, Equiv.arrowCongr] using hx.symm
    have hzz : z = z' := funext fun j ↦ congrFun hconcat (Sum.inl j)
    subst z'
    apply hyfree V hV
    refine Subspace.mem_range.mpr ⟨x, funext ?_⟩
    intro j 
    exact (congrFun hconcat (Sum.inr j)).symm

/-- Merge the tiles removed at one packing stage with a recursive tiling of the remainder. -/
private lemma combine_tiling_stage {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m S : ℕ} {β c : ℝ}
    (U R : Finset (ι → Fin (k + 1)))
    (newTiles oldTiles : Set
      (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι))
    (hnewfinite : newTiles.Finite) (holdfinite : oldTiles.Finite)
    (hRU : R ⊆ U)
    (hnewcontained : ∀ V ∈ newTiles, Subspace.IsContained V R)
    (hRcovered : ∀ w ∈ R, ∃ V ∈ newTiles, w ∈ Subspace.range V)
    (hnewdisjoint : newTiles.PairwiseDisjoint fun V ↦
      (Subspace.range V : Set (ι → Fin (k + 1))))
    (holdcontained : ∀ V ∈ oldTiles, Subspace.IsContained V (U \ R))
    (holddisjoint : oldTiles.PairwiseDisjoint fun V ↦
      (Subspace.range V : Set (ι → Fin (k + 1))))
    (hRdens : c ≤ (R.dens : ℝ))
    (holdconclusion : ((uncovered (U \ R) oldTiles).dens : ℝ) < 2 * β ∨
      ((uncovered (U \ R) oldTiles).dens : ℝ) + S * c ≤ ((U \ R).dens : ℝ)) :
    let allTiles := newTiles ∪ oldTiles
    allTiles.Finite ∧
      (∀ V ∈ allTiles, Subspace.IsContained V U) ∧
      (allTiles.PairwiseDisjoint fun V ↦
        (Subspace.range V : Set (ι → Fin (k + 1)))) ∧
      (((uncovered U allTiles).dens : ℝ) < 2 * β ∨
        ((uncovered U allTiles).dens : ℝ) + (S + 1) * c ≤ (U.dens : ℝ)) := by
  classical
  dsimp only
  refine ⟨hnewfinite.union holdfinite, ?_, ?_, ?_⟩
  · intro V hV
    rcases hV with hV | hV
    · intro x
      exact hRU (hnewcontained V hV x)
    · intro x
      exact (Finset.mem_sdiff.mp (holdcontained V hV x)).1
  · apply Set.PairwiseDisjoint.union hnewdisjoint holddisjoint
    intro V hV V' hV' _
    rw [Set.disjoint_left]
    intro w hw hw'
    obtain ⟨x, hx⟩ := Subspace.mem_range.mp hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.mp hw'
    exact (Finset.mem_sdiff.mp (hx' ▸ holdcontained V' hV' x')).2
      (hx ▸ hnewcontained V hV x)
  · have huncovered : uncovered U (newTiles ∪ oldTiles) =
        uncovered (U \ R) oldTiles := by
      ext w
      simp only [uncovered, Finset.mem_filter, Finset.mem_sdiff, Set.mem_union]
      grind [Subspace.mem_range, Subspace.IsContained]
    rw [huncovered]
    rcases holdconclusion with hlt | hle
    · left
      exact hlt
    · right
      rw [dens_sdiff_of_subset hRU] at hle
      nlinarith

/-- The canonical tile in each good fiber lies in the filtered region, and these tiles cover that
region. -/
private lemma canonical_tiles_cover {k m b : ℕ} {ι ζ : Type*}
    [Fintype ι] [Fintype ζ]
    [DecidableEq (ζ → Fin (k + 1))]
    (hm : 1 ≤ m) (hmb : m ≤ b) (e : ι ≃ ζ ⊕ Fin b)
    (U : Finset (ι → Fin (k + 1)))
    (B : (ζ → Fin (k + 1)) → Finset (Fin b → Fin (k + 1)))
    (hB : B = fun z ↦ fiber (transportWords e U) z)
    (good : Finset (ζ → Fin (k + 1)))
    (tile : (ζ → Fin (k + 1)) →
      Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (htile : tile = fun z ↦ transportSubspace e z (pickSubspace hm hmb (B z)))
    (hpick : ∀ z ∈ good, Subspace.IsContained (pickSubspace hm hmb (B z)) (B z))
    (R : Finset (ι → Fin (k + 1)))
    (hR : R = U.filter fun w ↦
      (fun a ↦ w (e.symm (Sum.inl a))) ∈ good ∧
        (fun j ↦ w (e.symm (Sum.inr j))) ∈
          Subspace.range (pickSubspace hm hmb (B (fun a ↦ w (e.symm (Sum.inl a)))))) :
    (∀ z ∈ good, Subspace.IsContained (tile z) R) ∧
      (∀ w ∈ R, ∃ z ∈ good, w ∈ Subspace.range (tile z)) := by
  classical
  subst B
  constructor
  · intro z hz x
    have hmemU : tile z x ∈ U := by
      simpa only [htile, transportSubspace_apply, mem_fiber, mem_transportWords] using
        hpick z hz x
    have hparts : (fun a ↦ tile z x (e.symm (Sum.inl a))) = z := by
      funext a
      simp only [htile, transportSubspace_apply, Function.comp_apply,
        Equiv.apply_symm_apply, Sum.elim_inl]
    rw [hR, Finset.mem_filter]
    refine ⟨hmemU, hparts.symm ▸ hz, ?_⟩
    rw [hparts]
    refine Subspace.mem_range.mpr ⟨x, ?_⟩
    funext j
    simp only [htile, transportSubspace_apply, Function.comp_apply,
      Equiv.apply_symm_apply, Sum.elim_inr]
  · intro w hw
    rw [hR, Finset.mem_filter] at hw
    obtain ⟨_, hz, hrange⟩ := hw
    obtain ⟨x, hx⟩ := Subspace.mem_range.mp hrange
    refine ⟨_, hz, Subspace.mem_range.mpr ⟨x, ?_⟩⟩
    rw [htile, transportSubspace_apply, hx]
    exact eq_concat_parts e w

/-- A positive-density set of nonempty fibers gives a proportional ambient density lower bound. -/
private lemma density_of_nonempty_fibers {k b : ℕ} {ι ζ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype (ζ → Fin (k + 1))]
    (e : ι ≃ ζ ⊕ Fin b) (R : Finset (ι → Fin (k + 1)))
    (good : Finset (ζ → Fin (k + 1))) {β : ℝ}
    (hgood : β ≤ (good.dens : ℝ))
    (hnonempty : ∀ z ∈ good, (fiber (transportWords e R) z).Nonempty) :
    β / ((k : ℝ) + 1) ^ b ≤ (R.dens : ℝ) := by
  classical
  have hcard : (Fintype.card (Fin b → Fin (k + 1)) : ℝ) = ((k : ℝ) + 1) ^ b := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
  have hfiber (z : ζ → Fin (k + 1)) (hz : z ∈ good) :
      1 / ((k : ℝ) + 1) ^ b ≤ ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [← hcard]
    exact one_div_card_le_dens (hnonempty z hz)
  have haverage : (R.dens : ℝ) =
      𝔼 z : (ζ → Fin (k + 1)), ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [average_density_fiber, dens_transportWords]
  rw [haverage, div_eq_mul_inv, mul_comm β (((k : ℝ) + 1) ^ b)⁻¹, ← one_div]
  apply le_trans (mul_le_mul_of_nonneg_left hgood (by positivity))
  rw [← Finset.expect_indicator_one (s := good), Finset.mul_expect]
  apply Finset.expect_le_expect
  intro z _
  by_cases hz : z ∈ good
  · rw [Set.indicator_of_mem (by simpa using hz)]
    simpa only [Pi.one_apply, mul_one] using hfiber z hz
  · rw [Set.indicator_of_notMem (by simpa using hz), mul_zero]
    positivity

/-- Removing the canonical tiles chosen in one fresh block preserves insensitivity in every
section over the blocks that remain. -/
private lemma canonical_remainder_sections_insensitive {k m S b : ℕ} (i : Fin k)
    {ι ω : Type*} [Fintype ι] [Fintype ω]
    (hm : 1 ≤ m) (hmb : m ≤ b)
    (e₁ : ι ≃ (ω ⊕ Fin (S * b)) ⊕ Fin b)
    (e₂ : ι ≃ (ω ⊕ Fin b) ⊕ Fin (S * b))
    (U : Finset (ι → Fin (k + 1)))
    (B : (ω ⊕ Fin (S * b) → Fin (k + 1)) → Finset (Fin b → Fin (k + 1)))
    (good : Finset (ω ⊕ Fin (S * b) → Fin (k + 1)))
    (R : Finset (ι → Fin (k + 1)))
    (hR : R = U.filter fun w ↦
      (fun a ↦ w (e₁.symm (Sum.inl a))) ∈ good ∧
        (fun j ↦ w (e₁.symm (Sum.inr j))) ∈
          Subspace.range (pickSubspace hm hmb (B (fun a ↦ w (e₁.symm (Sum.inl a))))))
    (hU : ∀ v, IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e₂ U) v))
    (hBcongr : ∀ u y y', InsensitiveEquiv i.castSucc (Fin.last k) y y' →
      B (Sum.elim u y) = B (Sum.elim u y'))
    (hgood : ∀ u y y', B (Sum.elim u y) = B (Sum.elim u y') →
      (Sum.elim u y ∈ good ↔ Sum.elim u y' ∈ good))
    (hswap : ∀ (v : ω ⊕ Fin b → Fin (k + 1)) y,
      Sum.elim v y ∘ e₂ =
        Sum.elim (Sum.elim (fun a ↦ v (Sum.inl a)) y)
          (fun j ↦ v (Sum.inr j)) ∘ e₁) :
    ∀ v, IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e₂ (U \ R)) v) := by
  classical
  intro v
  rw [fiber_transportWords_sdiff]
  let u : ω → Fin (k + 1) := fun a ↦ v (Sum.inl a)
  let x : Fin b → Fin (k + 1) := fun j ↦ v (Sum.inr j)
  have hv : v = Sum.elim u x := (Sum.elim_comp_inl_inr v).symm
  have hword (y : Fin (S * b) → Fin (k + 1)) :
      Sum.elim v y ∘ e₂ = Sum.elim (Sum.elim u y) x ∘ e₁ := by
    simpa only [u, x] using hswap v y
  have hUpart := hU v
  apply sdiff hUpart
  intro y y' hyy'
  have hsection : B (Sum.elim u y) = B (Sum.elim u y') := hBcongr u y y' hyy'
  have hmemU : Sum.elim v y ∘ e₂ ∈ U ↔ Sum.elim v y' ∘ e₂ ∈ U := by
    simpa only [mem_fiber, mem_transportWords] using hUpart (x := y) (y := y') hyy'
  have hout (z : Fin (S * b) → Fin (k + 1)) :
      (fun a ↦ (Sum.elim v z ∘ e₂) (e₁.symm (Sum.inl a))) = Sum.elim u z := by
    rw [hword z]
    funext a
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl]
  have hblock (z : Fin (S * b) → Fin (k + 1)) :
      (fun j ↦ (Sum.elim v z ∘ e₂) (e₁.symm (Sum.inr j))) = x := by
    rw [hword z]
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr]
  have hmemR (z : Fin (S * b) → Fin (k + 1)) :
      z ∈ fiber (transportWords e₂ R) v ↔
        Sum.elim v z ∘ e₂ ∈ U ∧ Sum.elim u z ∈ good ∧
          x ∈ Subspace.range (pickSubspace hm hmb (B (Sum.elim u z))) := by
    rw [mem_fiber, mem_transportWords, hR, Finset.mem_filter, hout z, hblock z]
  rw [hmemR y, hmemR y', hsection, hmemU, hgood u y y' hsection]

/-- The block density-increment tiling of paper Lemma 12.

The coordinates are split into an already consumed part `ω` and `T` fresh blocks of size `b`. The
invariant is that all sections of the working family over the fresh blocks stay insensitive; each
stage either has already reached uncovered density below `2 * β` or removes disjoint tiles of total
density at least `β / (k + 1) ^ b`, and choosing the local subspace canonically from the section
keeps the invariant for the later blocks. -/
private lemma exists_tiling_of_insensitive_sections {k : ℕ} (i : Fin k) (hDHJ : HasDensityHJ k)
    {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hb : Subspace.restrictAlphabetBound k m β ≤ b) :
    ∀ T : ℕ, ∀ ι ω : Type, ∀ [Fintype ι] [DecidableEq ι] [Fintype ω],
      ∀ e : ι ≃ ω ⊕ Fin (T * b), ∀ U : Finset (ι → Fin (k + 1)),
        (∀ v : ω → Fin (k + 1),
          IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e U) v)) →
        ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι),
          𝒱.Finite ∧ (∀ V ∈ 𝒱, Subspace.IsContained V U) ∧
          (𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (ι → Fin (k + 1)))) ∧
          (((uncovered U 𝒱).dens : ℝ) < 2 * β ∨
            ((uncovered U 𝒱).dens : ℝ) + T * (β / ((k : ℝ) + 1) ^ b) ≤ (U.dens : ℝ)) := by
  classical
  intro T
  induction T with
  | zero =>
      intro ι ω _ _ _ e U _
      refine ⟨∅, Set.finite_empty, by simp, Set.pairwiseDisjoint_empty, ?_⟩
      right
      simp only [uncovered_empty, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ S ih =>
      intro ι ω _ _ _ e U hins
      by_cases hU : (U.dens : ℝ) < 2 * β
      · exact ⟨∅, Set.finite_empty, by simp, Set.pairwiseDisjoint_empty, Or.inl (by simpa using hU)⟩
      push Not at hU
      have hsplit : S * b + b = (S + 1) * b := by ring
      set s : Fin ((S + 1) * b) ≃ Fin (S * b) ⊕ Fin b :=
        (finSumFinEquiv.trans (finCongr hsplit)).symm with hs
      set e₁ : ι ≃ (ω ⊕ Fin (S * b)) ⊕ Fin b :=
        e.trans (((Equiv.refl ω).sumCongr s).trans
          (Equiv.sumAssoc ω (Fin (S * b)) (Fin b)).symm) with he₁
      set e₂ : ι ≃ (ω ⊕ Fin b) ⊕ Fin (S * b) :=
        e.trans (((Equiv.refl ω).sumCongr (s.trans (Equiv.sumComm (Fin (S * b)) (Fin b)))).trans
          (Equiv.sumAssoc ω (Fin b) (Fin (S * b))).symm) with he₂
      set B : (ω ⊕ Fin (S * b) → Fin (k + 1)) → Finset (Fin b → Fin (k + 1)) :=
        fun z ↦ fiber (transportWords e₁ U) z with hBdef
      have hB (u : ω → Fin (k + 1)) (r : Fin (S * b) → Fin (k + 1)) :
          B (Sum.elim u r) = fiber (transportWords s (fiber (transportWords e U) u)) r :=
        fiber_transportWords_regroup e s U u r
      have hBins (z : ω ⊕ Fin (S * b) → Fin (k + 1)) :
          IsInsensitive i.castSucc (Fin.last k) (B z) := by
        rw [← Sum.elim_comp_inl_inr z, hB]
        exact fiberSection (reindex s (hins _)) _
      have havg : (𝔼 z : (ω ⊕ Fin (S * b) → Fin (k + 1)), ((B z).dens : ℝ)) = (U.dens : ℝ) := by
        simp only [hBdef]
        rw [average_density_fiber, dens_transportWords]
      have hgood :
          β ≤ ((Finset.univ.filter fun z : ω ⊕ Fin (S * b) → Fin (k + 1) ↦
            β ≤ ((B z).dens : ℝ)).dens : ℝ) := by
        refine le_trans ?_ (density_ge_threshold (fun z ↦ ((B z).dens : ℝ)) (2 * β) β
          (fun z ↦ by exact_mod_cast Finset.dens_le_one (s := B z))
          (by linarith) (by rw [havg]; exact hU))
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      set good : Finset (ω ⊕ Fin (S * b) → Fin (k + 1)) :=
        Finset.univ.filter fun z ↦ β ≤ ((B z).dens : ℝ) with hgooddef
      set tile : (ω ⊕ Fin (S * b) → Fin (k + 1)) →
          Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι :=
        fun z ↦ transportSubspace e₁ z (pickSubspace hm hmb (B z)) with htiledef
      have hpick (z : ω ⊕ Fin (S * b) → Fin (k + 1)) (hz : z ∈ good) :
          Subspace.IsContained (pickSubspace hm hmb (B z)) (B z) :=
        pickSubspace_isContained hm hmb
          (exists_isContained_of_insensitive hDHJ hm i hβ₀ hb (B z) (hBins z)
            (by simpa only [hgooddef, Finset.mem_filter, Finset.mem_univ, true_and] using hz))
      set R : Finset (ι → Fin (k + 1)) := U.filter (fun w ↦
        (fun a ↦ w (e₁.symm (Sum.inl a))) ∈ good ∧
          (fun j ↦ w (e₁.symm (Sum.inr j))) ∈
            Subspace.range (pickSubspace hm hmb (B (fun a ↦ w (e₁.symm (Sum.inl a))))))
        with hRdef
      have hRU : R ⊆ U := Finset.filter_subset _ _
      obtain ⟨htileR, hRtile⟩ :=
        canonical_tiles_cover hm hmb e₁ U B hBdef good tile htiledef hpick R hRdef
      have hdensR : β / ((k : ℝ) + 1) ^ b ≤ (R.dens : ℝ) := by
        apply density_of_nonempty_fibers e₁ R good
          (by simpa only [hgooddef] using hgood)
        intro z hz
        refine ⟨pickSubspace hm hmb (B z) (fun _ ↦ 0), ?_⟩
        rw [mem_fiber, mem_transportWords]
        simpa only [htiledef, transportSubspace_apply] using htileR z hz (fun _ ↦ 0)
      have hins' : ∀ v : ω ⊕ Fin b → Fin (k + 1),
          IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e₂ (U \ R)) v) := by
        apply canonical_remainder_sections_insensitive i hm hmb e₁ e₂ U B good R hRdef
        · intro v
          let u : ω → Fin (k + 1) := fun a ↦ v (Sum.inl a)
          let x : Fin b → Fin (k + 1) := fun j ↦ v (Sum.inr j)
          have hv : v = Sum.elim u x := (Sum.elim_comp_inl_inr v).symm
          rw [hv, he₂,
            fiber_transportWords_regroup e
              (s.trans (Equiv.sumComm (Fin (S * b)) (Fin b))) U u x]
          exact fiberSection (reindex _ (hins _)) _
        · intro u y y' hyy'
          rw [hB, hB]
          exact fiber_congr (reindex s (hins u)) hyy'
        · intro u y y' hsection
          simp only [hgooddef, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsection]
        · intro v y
          let u : ω → Fin (k + 1) := fun a ↦ v (Sum.inl a)
          let x : Fin b → Fin (k + 1) := fun j ↦ v (Sum.inr j)
          have hv : v = Sum.elim u x := (Sum.elim_comp_inl_inr v).symm
          rw [hv, he₁, he₂]
          exact (concat_comp_swap e s u y x).symm
      obtain ⟨𝒲, hfin', hcont', hdisj', hdens'⟩ := ih ι (ω ⊕ Fin b) e₂ (U \ R) hins'
      let newTiles := tile '' (good : Set (ω ⊕ Fin (S * b) → Fin (k + 1)))
      have hnewdisjoint : newTiles.PairwiseDisjoint fun V ↦
          (Subspace.range V : Set (ι → Fin (k + 1))) := by
        rw [Set.pairwiseDisjoint_iff]
        intro V hV V' hV' hmeet
        obtain ⟨z, hz, rfl⟩ := hV
        obtain ⟨z', hz', rfl⟩ := hV'
        obtain ⟨w, hw, hw'⟩ := hmeet
        obtain ⟨x, hx⟩ := Subspace.mem_range.mp hw
        obtain ⟨x', hx'⟩ := Subspace.mem_range.mp hw'
        have hzz : z = z' := by
          funext a
          simpa only [htiledef, transportSubspace_apply, Function.comp_apply,
            Equiv.apply_symm_apply, Sum.elim_inl] using
            congrFun (hx.trans hx'.symm) (e₁.symm (Sum.inl a))
        rw [hzz]
      obtain ⟨hfinite, hcontained, hdisjoint, hdensity⟩ :=
        combine_tiling_stage U R newTiles 𝒲
          (good.finite_toSet.image tile) hfin' hRU
          (fun _ hV ↦ by obtain ⟨z, hz, rfl⟩ := hV; exact htileR z hz)
          (fun w hw ↦ by
            obtain ⟨z, hz, hmem⟩ := hRtile w hw
            exact ⟨tile z, ⟨z, hz, rfl⟩, hmem⟩)
          hnewdisjoint hcont' hdisj' hdensR hdens'
      refine ⟨newTiles ∪ 𝒲, hfinite, hcontained, hdisjoint, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hdensity

/-- Finite-stage block packing gives one exact sufficient dimension for one-family tiling. -/
lemma exists_tilingSufficient_dimension (k m : ℕ) (hDHJ : HasDensityHJ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) :
    ∃ N, TilingSufficient k m β N := by
  by_cases hβ : β < 1
  · set b := max m (Subspace.restrictAlphabetBound k m β) with hbdef
    have hc : 0 < β / ((k : ℝ) + 1) ^ b := by positivity
    obtain ⟨T, hT⟩ := exists_nat_gt (1 / (β / ((k : ℝ) + 1) ^ b))
    rw [div_lt_iff₀ hc] at hT
    refine ⟨T * b, ?_⟩
    intro i D hD hDβ
    have hsections : ∀ v : Fin 0 → Fin (k + 1),
        IsInsensitive i.castSucc (Fin.last k)
          (fiber (transportWords (Equiv.emptySum (Fin 0) (Fin (T * b))).symm D) v) := by
      intro v x y hxy
      simp only [mem_fiber, mem_transportWords]
      apply hD
      intro a hai hal c
      simpa only [Function.comp_apply, Equiv.emptySum_symm_apply, Sum.elim_inr] using
        hxy a hai hal c
    obtain ⟨𝒱, hfinite, hcontained, hpairwise, hconclusion⟩ :=
      exists_tiling_of_insensitive_sections i hDHJ hm (le_max_left _ _) hβ₀ hβ
        (le_max_right _ _) T (Fin (T * b)) (Fin 0)
        (Equiv.emptySum (Fin 0) (Fin (T * b))).symm D hsections
    refine ⟨𝒱, hfinite, hcontained, hpairwise, ?_⟩
    rcases hconclusion with hlt | hle
    · exact hlt
    · exfalso
      have hD₁ : (D.dens : ℝ) ≤ 1 := by exact_mod_cast Finset.dens_le_one (s := D)
      have hnonneg : (0 : ℝ) ≤ ((uncovered D 𝒱).dens : ℝ) := by positivity
      linarith
  · refine ⟨m, ?_⟩
    intro _i D _hD hDβ
    have hD₁ : (D.dens : ℝ) ≤ 1 := by exact_mod_cast Finset.dens_le_one (s := D)
    linarith

/-- A tiling in every fixed extra-coordinate section combines to a tiling of the full cube. -/
private lemma tilingSufficient_mono {k m N n : ℕ} {β : ℝ}
    (hN : TilingSufficient k m β N) (hNn : N ≤ n) :
    TilingSufficient k m β n := by
  classical
  intro i D hD hDβ
  let r := n - N
  have hNr : N + r = n := Nat.add_sub_of_le hNn
  let e : Fin r ⊕ Fin N ≃ Fin n :=
    (Equiv.sumComm (Fin r) (Fin N)).trans <| finSumFinEquiv.trans (finCongr hNr)
  let wordEquiv :=
    e.arrowCongr (Equiv.refl (Fin (k + 1)))
  let D' := D.map wordEquiv.symm.toEmbedding
  let slice := fun z : Fin r → Fin (k + 1) ↦ fiber D' z
  have hslice (z : Fin r → Fin (k + 1)) :
      IsInsensitive i.castSucc (Fin.last k) (slice z) := by
    intro x y hxy
    simp only [slice, mem_fiber, D', Finset.mem_map_equiv]
    apply hD
    intro a hai hal c
    cases hc : e.symm c with
    | inl j => simp [wordEquiv, Equiv.arrowCongr, hc]
    | inr j => simpa [wordEquiv, Equiv.arrowCongr, hc] using hxy a hai hal j
  have existsLocal (z : Fin r → Fin (k + 1)) :
      ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin N)),
        𝒱.Finite ∧
        (∀ V ∈ 𝒱, Subspace.IsContained V (slice z)) ∧
        (𝒱.PairwiseDisjoint fun V ↦
          (Subspace.range V : Set (Fin N → Fin (k + 1)))) ∧
        ((uncovered (slice z) 𝒱).dens : ℝ) < 2 * β := by
    by_cases hz : 2 * β ≤ ((slice z).dens : ℝ)
    · exact hN i (slice z) (hslice z) hz
    · exact ⟨∅, Set.finite_empty, by simp, Set.pairwiseDisjoint_empty,
        by simpa using lt_of_not_ge hz⟩
  choose tiles hlocalFinite hlocalContained hlocalDisjoint hlocalDensity using existsLocal
  let global : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) :=
    ⋃ z, padExtraSubspace e z '' tiles z
  obtain ⟨hglobalFinite, hglobalContained, hglobalDisjoint⟩ := padded_tiles_facts e D tiles
    hlocalFinite
    (fun z V hV ↦ by simpa only [slice, D'] using hlocalContained z V hV)
    hlocalDisjoint
  refine ⟨global, hglobalFinite, hglobalContained, hglobalDisjoint, ?_⟩
  · let E := (uncovered D global).map wordEquiv.symm.toEmbedding
    have hfiber (z : Fin r → Fin (k + 1)) :
        fiber E z = uncovered (slice z) (tiles z) := by
      simpa only [E, global, slice, D', wordEquiv] using
        fiber_uncovered_padded e D tiles z
    have hEdens :
        (E.dens : ℝ) = ((uncovered D global).dens : ℝ) := by
      simp only [E, Finset.dens_map_equiv]
    rw [← hEdens, ← average_density_fiber]
    apply Finset.expect_lt
    · intro z _
      rw [hfiber]
      exact (hlocalDensity z).le
    · let z : Fin r → Fin (k + 1) := fun _ ↦ 0
      refine ⟨z, Finset.mem_univ z, ?_⟩
      rw [hfiber]
      exact hlocalDensity z

/-- One-family tiling sufficiency is upward closed after padding with unused final coordinates. -/
lemma exists_eventually_tilingSufficient (k m : ℕ) (hDHJ : HasDensityHJ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) :
    ∃ N, ∀ n ≥ N, TilingSufficient k m β n := by
  obtain ⟨N, hN⟩ := exists_tilingSufficient_dimension k m hDHJ hm hβ₀
  refine ⟨N, ?_⟩
  intro _n hn
  exact tilingSufficient_mono hN hn

/-- A sufficient ambient dimension for tiling one insensitive family.  The tiling argument needs
density Hales--Jewett for the smaller alphabet, so the witness is selected under
`HasDensityHJ k`. -/
noncomputable def tilingBound (k m : ℕ) (β : ℝ) : ℕ := by
  classical
  exact if h : HasDensityHJ k ∧ 1 ≤ m ∧ 0 < β then
    Nat.find (exists_eventually_tilingSufficient k m h.1 h.2.1 h.2.2)
  else 0

/-- The selected one-family tiling bound satisfies the tiling predicate in every larger
dimension. -/
lemma tilingBound_spec (k m n : ℕ) (hDHJ : HasDensityHJ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β)
    (hn : tilingBound k m β ≤ n) : TilingSufficient k m β n := by
  classical
  rw [tilingBound, dif_pos ⟨hDHJ, hm, hβ₀⟩] at hn
  exact Nat.find_spec (exists_eventually_tilingSufficient k m hDHJ hm hβ₀) n hn

/-- The preimage of a word family in a subspace parameter cube. -/
noncomputable def parameterPreimage {η α ι : Type*} [Fintype (η → α)]
    (V : Combinatorics.Subspace η α ι) (D : Finset (ι → α)) : Finset (η → α) := by
  classical
  apply Finset.univ.filter
  intro x
  exact V x ∈ D

/-- Pulling an insensitive family back through a subspace preserves its sensitivity pair. -/
lemma parameterPreimage_isInsensitive {α η ι : Type*}
    [Fintype (η → α)] {a b : α} (V : Combinatorics.Subspace η α ι) (D : Finset (ι → α))
    (hD : IsInsensitive a b D) : IsInsensitive a b (parameterPreimage V D) := by
  classical
  intro x y hxy
  simp only [parameterPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
  apply hD
  intro c hca hcb i
  cases hi : V.idxFun i with
  | inl d => rw [V.apply_inl hi, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi, V.apply_inr hi]
    exact hxy c hca hcb e

/-- Composing a finite disjoint family of inner tiles with one outer tile preserves finiteness,
containment, and pairwise-disjointness. -/
lemma composed_inner_tiles_facts {k d M n : ℕ}
    (D : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))
    (𝒲 : Set (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin M)))
    (h𝒲 : 𝒲.Finite)
    (hcontained : ∀ W ∈ 𝒲, Subspace.IsContained W (parameterPreimage V D))
    (hpairwise : 𝒲.PairwiseDisjoint fun W ↦
      (Subspace.range W : Set (Fin M → Fin (k + 1)))) :
    let 𝒰 := Subspace.compose V '' 𝒲
    𝒰.Finite ∧
      (∀ U ∈ 𝒰, Subspace.IsContained U D) ∧
      (𝒰.PairwiseDisjoint fun U ↦
        (Subspace.range U : Set (Fin n → Fin (k + 1)))) := by
  classical
  refine ⟨h𝒲.image (Subspace.compose V), ?_, ?_⟩
  · intro U hU x
    obtain ⟨W, hW, rfl⟩ := hU
    simp only [Subspace.compose_apply]
    simpa only [parameterPreimage, Finset.mem_filter, Finset.mem_univ, true_and] using
      hcontained W hW x
  · rw [Set.pairwiseDisjoint_iff]
    intro U hU U' hU' hcommon
    obtain ⟨W, hW, rfl⟩ := hU
    obtain ⟨W', hW', rfl⟩ := hU'
    apply congrArg (Subspace.compose V)
    apply Set.pairwiseDisjoint_iff.mp hpairwise hW hW'
    obtain ⟨z, hz, hz'⟩ := hcommon
    obtain ⟨x, hx⟩ := Subspace.mem_range.mp hz
    obtain ⟨y, hy⟩ := Subspace.mem_range.mp hz'
    refine ⟨W x, Subspace.mem_range.mpr ⟨x, rfl⟩,
      Subspace.mem_range.mpr ⟨y, ?_⟩⟩
    apply Subspace.injective V
    simpa only [Subspace.compose_apply] using hy.trans hx.symm

/-- Mapping a parameter-cube family into a subspace scales its ambient density by the density of
the whole subspace range. -/
private lemma dens_map_subspace_eq_mul_range {α η ι : Type*}
    [Fintype (η → α)] [Fintype (ι → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (η → α)) :
    ((A.map ⟨V, Subspace.injective V⟩).dens : ℝ) =
      (A.dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
  simp only [Finset.nnratCast_dens, Subspace.range, Finset.card_map]
  rw [Finset.card_image_iff.mpr (Subspace.injective V).injOn]
  by_cases h : Fintype.card (η → α) = 0
  · let : IsEmpty (η → α) := Fintype.card_eq_zero_iff.mp h
    have hA : A = ∅ := Subsingleton.elim _ _
    rw [hA]
    simp
  · field_simp
    simp only [Finset.card_univ]

/-- An ambient dimension is sufficient for tiling every dense intersection of `r` insensitive
families. -/
def IntersectionTilingSufficient (k r m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ (_ : 1 ≤ r), ∀ hrk : r ≤ k,
    ∀ D : Fin r → Finset (Fin n → Fin (k + 1)),
    (∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) →
    2 * r * β ≤ ((intersection D).dens : ℝ) →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      𝒱.Finite ∧
      (∀ V ∈ 𝒱, Subspace.IsContained V (intersection D)) ∧
      (𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (Fin n → Fin (k + 1)))) ∧
      ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β

/-- One indexed insensitive family is exactly the one-family tiling statement. -/
private lemma intersectionTilingSufficient_one {k m n : ℕ} {β : ℝ}
    (h : TilingSufficient k m β n) :
    IntersectionTilingSufficient k 1 m β n := by
  intro _ hrk D hD hDβ
  have hintersection : intersection D = D 0 := by
    ext x
    simp [Fin.forall_fin_one]
  obtain ⟨𝒱, hfinite, hcontained, hpairwise, huncovered⟩ :=
    h (Fin.castLE hrk 0) (D 0) (hD 0) (by
      rw [hintersection] at hDβ
      norm_num at hDβ ⊢
      exact hDβ)
  refine ⟨𝒱, hfinite, ?_, hpairwise, ?_⟩
  · simpa only [hintersection] using hcontained
  · rw [hintersection]
    norm_num
    exact huncovered

/-- Errors inside pairwise-disjoint outer tiles have total ambient density at most their common
relative-density bound. -/
private lemma mapped_inner_errors_density_le {k M n : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)))
    (hfinite : 𝒱.Finite)
    (hpairwise : 𝒱.PairwiseDisjoint fun V ↦
      (Subspace.range V : Set (Fin n → Fin (k + 1))))
    (localError : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) →
      Finset (Fin M → Fin (k + 1)))
    (hlocal : ∀ V, ((localError V).dens : ℝ) ≤ 2 * β) :
    let outer := hfinite.toFinset
    let errors := outer.biUnion fun V ↦
      (localError V).map ⟨V, Subspace.injective V⟩
    (errors.dens : ℝ) ≤ 2 * β := by
  classical
  dsimp only
  let outer := hfinite.toFinset
  let innerError := fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
    (localError V).map ⟨V, Subspace.injective V⟩
  have herror_pairwise : (outer : Set _).PairwiseDisjoint innerError := by
    intro V hV V' hV' hVV
    change Disjoint (innerError V) (innerError V')
    rw [Finset.disjoint_left]
    intro w hw hw'
    apply Set.disjoint_left.mp (hpairwise
      (by simpa [outer] using hV) (by simpa [outer] using hV') hVV)
    · obtain ⟨x, _hx, hxw⟩ := Finset.mem_map.mp hw
      exact Subspace.mem_range.mpr ⟨x, hxw⟩
    · obtain ⟨x', _hx', hx'w⟩ := Finset.mem_map.mp hw'
      exact Subspace.mem_range.mpr ⟨x', hx'w⟩
  rw [Finset.dens_biUnion herror_pairwise]
  change (NNRat.castHom ℝ) (∑ V ∈ outer, (innerError V).dens) ≤ 2 * β
  rw [map_sum (NNRat.castHom ℝ)]
  have hsummand (V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)) :
      ((innerError V).dens : ℝ) ≤ 2 * β * ((Subspace.range V).dens : ℝ) := by
    dsimp only [innerError]
    rw [dens_map_subspace_eq_mul_range]
    exact mul_le_mul_of_nonneg_right (hlocal V) (by positivity)
  apply (Finset.sum_le_sum fun V _ ↦ hsummand V).trans
  rw [← Finset.mul_sum]
  have hranges_pairwise : (outer : Set _).PairwiseDisjoint
      (fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
        Subspace.range V) := by
    intro V hV V' hV' hVV
    change Disjoint (Subspace.range V) (Subspace.range V')
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact Set.disjoint_left.mp (hpairwise
      (by simpa [outer] using hV) (by simpa [outer] using hV') hVV) hw hw'
  have hsum : (∑ V ∈ outer, ((Subspace.range V).dens : ℝ)) ≤ 1 := by
    have hdens_ranges : (((outer.biUnion Subspace.range).dens : ℚ≥0) : ℝ) =
        ∑ V ∈ outer, ((Subspace.range V).dens : ℝ) := by
      rw [Finset.dens_biUnion hranges_pairwise]
      change (NNRat.castHom ℝ) (∑ V ∈ outer, (Subspace.range V).dens) = _
      rw [map_sum (NNRat.castHom ℝ)]
      rfl
    rw [← hdens_ranges]
    exact_mod_cast Finset.dens_le_one (s := outer.biUnion Subspace.range)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hβ₀.le)

/-- A point missed by all composed tiles is either missed by all outer tiles, or belongs to the
uncovered inner error inside the unique outer tile containing it. -/
private lemma uncovered_composed_tiles_subset {k r m M n : ℕ}
    (D : Fin r.succ → Finset (Fin n → Fin (k + 1)))
    (D₀ : Fin r → Finset (Fin n → Fin (k + 1)))
    (hsubset : intersection D ⊆ intersection D₀)
    (𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)))
    (hfinite : 𝒱.Finite)
    (tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) →
      Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))) :
    let pullback := fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
      parameterPreimage V (D (Fin.last r))
    let global := ⋃ V : 𝒱, Subspace.compose V.val '' tiles V
    let errors := hfinite.toFinset.biUnion fun V ↦
      (uncovered (pullback V) (tiles V)).map ⟨V, Subspace.injective V⟩
    uncovered (intersection D) global ⊆ uncovered (intersection D₀) 𝒱 ∪ errors := by
  classical
  dsimp only
  intro w hw
  simp only [uncovered, Finset.mem_filter] at hw
  simp only [uncovered, Finset.mem_filter, Finset.mem_union]
  by_cases hparent : ∃ V ∈ 𝒱, w ∈ Subspace.range V
  · right
    obtain ⟨V, hV, hwV⟩ := hparent
    obtain ⟨x, hx⟩ := Subspace.mem_range.mp hwV
    refine Finset.mem_biUnion.mpr ⟨V, by simpa using hV, ?_⟩
    apply Finset.mem_map.mpr
    refine ⟨x, ?_, hx⟩
    simp only [Finset.mem_filter]
    constructor
    · simp only [parameterPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx ▸ (mem_intersection.mp hw.1 (Fin.last r))
    · intro W hW hxW
      apply hw.2 (Subspace.compose V W)
      · exact Set.mem_iUnion_of_mem ⟨V, hV⟩ <|
          Set.mem_image_of_mem (Subspace.compose V) hW
      · obtain ⟨y, hy⟩ := Subspace.mem_range.mp hxW
        exact Subspace.mem_range.mpr ⟨y, by rw [Subspace.compose_apply, hy, hx]⟩
  · left
    refine ⟨hsubset hw.1, ?_⟩
    intro V hV hwV
    exact hparent ⟨V, hV, hwV⟩

/-- Composing the inner tilings with a disjoint outer tiling preserves all packing properties and
adds the final insensitive family to the containment statement. -/
private lemma composed_outer_tiles_facts {k r m M n : ℕ}
    (D : Fin (r + 1) → Finset (Fin n → Fin (k + 1)))
    (D₀ : Fin r → Finset (Fin n → Fin (k + 1)))
    (hD₀ : ∀ i, D₀ i = D (Fin.castSucc i))
    (𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)))
    (hfinite : 𝒱.Finite)
    (hcontained : ∀ V ∈ 𝒱, Subspace.IsContained V (intersection D₀))
    (hpairwise : 𝒱.PairwiseDisjoint fun V ↦
      (Subspace.range V : Set (Fin n → Fin (k + 1))))
    (tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) →
      Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M)))
    (hinner : ∀ V,
      (Subspace.compose V '' tiles V).Finite ∧
      (∀ U ∈ Subspace.compose V '' tiles V,
        Subspace.IsContained U (D (Fin.last r))) ∧
      ((Subspace.compose V '' tiles V).PairwiseDisjoint fun U ↦
        (Subspace.range U : Set (Fin n → Fin (k + 1))))) :
    let global := ⋃ V : 𝒱, Subspace.compose V.val '' tiles V
    global.Finite ∧
      (∀ U ∈ global, Subspace.IsContained U (intersection D)) ∧
      (global.PairwiseDisjoint fun U ↦
        (Subspace.range U : Set (Fin n → Fin (k + 1)))) := by
  classical
  let : Finite 𝒱 := hfinite
  dsimp only
  refine ⟨Set.finite_iUnion fun V ↦ (hinner V).1, ?_, ?_⟩
  · intro U hU x
    simp only [Set.mem_iUnion] at hU
    obtain ⟨V, W, hW, rfl⟩ := hU
    rw [mem_intersection]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact (hinner V).2.1 (Subspace.compose V W)
        (Set.mem_image_of_mem (Subspace.compose V.val) hW) x
    · intro j
      simpa only [Subspace.compose_apply, hD₀ j] using
        mem_intersection.mp (hcontained V V.prop (W x)) j
  · rw [Set.pairwiseDisjoint_iff]
    intro U hU U' hU' hcommon
    simp only [Set.mem_iUnion] at hU hU'
    obtain ⟨V, hU⟩ := hU
    obtain ⟨V', hU'⟩ := hU'
    have hVV : V = V' := by
      refine Subtype.ext (Set.pairwiseDisjoint_iff.mp hpairwise V.prop V'.prop ?_)
      obtain ⟨w, hw, hw'⟩ := hcommon
      obtain ⟨x, hx⟩ := Subspace.mem_range.mp hw
      obtain ⟨x', hx'⟩ := Subspace.mem_range.mp hw'
      obtain ⟨W, hW, rfl⟩ := hU
      obtain ⟨W', hW', rfl⟩ := hU'
      refine ⟨V.val (W x), Subspace.mem_range.mpr ⟨W x, rfl⟩,
        Subspace.mem_range.mpr ⟨W' x', ?_⟩⟩
      simpa only [Subspace.compose_apply] using hx'.trans hx.symm
    subst V'
    exact Set.pairwiseDisjoint_iff.mp (hinner V).2.2 hU hU' hcommon

/-- The two-stage outer/inner packing step for adding one insensitive family. -/
private lemma extend_intersection_tiling {k r m M n : ℕ}
    (hr₀ : 1 ≤ r) (hrk : r + 1 ≤ k) {β : ℝ} (hβ₀ : 0 < β)
    (houter : IntersectionTilingSufficient k r M β n)
    (hinner : TilingSufficient k m β M) :
    IntersectionTilingSufficient k (r + 1) m β n := by
  intro _ hrk' D hD hDβ
  let D₀ : Fin r → Finset (Fin n → Fin (k + 1)) := fun i ↦
    D (Fin.castSucc i)
  have hsubset : intersection D ⊆ intersection D₀ := by grind [mem_intersection]
  have hD₀ (i : Fin r) :
      IsInsensitive (Fin.castLE (by omega) i).castSucc (Fin.last k) (D₀ i) := by
    have hindex : Fin.castLE hrk' (Fin.castSucc i) = Fin.castLE (by omega) i := Fin.ext rfl
    rw [← hindex]
    simpa only [D₀] using hD (Fin.castSucc i)
  obtain ⟨𝒱, hfinite, hcontained, hpairwise, huncovered⟩ :=
    houter hr₀ (by omega) D₀ hD₀ (by
        apply le_trans (b := 2 * ((r : ℝ) + 1) * β)
        · nlinarith
        · have hdens : ((intersection D).dens : ℝ) ≤ ((intersection D₀).dens : ℝ) := by
            exact_mod_cast Finset.dens_mono hsubset
          convert hDβ.trans hdens using 1
          norm_num)
  let iLast : Fin k := ⟨r, by omega⟩
  let DLast := D (Fin.last r)
  have hLast : IsInsensitive iLast.castSucc (Fin.last k) DLast := by
    convert hD (Fin.last r) using 1
    simp only [iLast, Fin.castLE, Fin.last, Fin.castSucc]
  let pullback := fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
    parameterPreimage V DLast
  have hPullback (V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)) :
      IsInsensitive iLast.castSucc (Fin.last k) (pullback V) :=
    parameterPreimage_isInsensitive V DLast hLast
  have existsInner (V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)) :
      ∃ 𝒲 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M)),
        𝒲.Finite ∧
        (∀ W ∈ 𝒲, Subspace.IsContained W (pullback V)) ∧
        (𝒲.PairwiseDisjoint fun W ↦
          (Subspace.range W : Set (Fin M → Fin (k + 1)))) ∧
        ((uncovered (pullback V) 𝒲).dens : ℝ) < 2 * β := by
    by_cases hV : 2 * β ≤ ((pullback V).dens : ℝ)
    · exact hinner iLast (pullback V) (hPullback V) hV
    · exact ⟨∅, Set.finite_empty, by simp, Set.pairwiseDisjoint_empty,
        by simpa using lt_of_not_ge hV⟩
  choose tiles htilesFinite htilesContained htilesDisjoint htilesDensity using existsInner
  let composed := fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
    Subspace.compose V '' tiles V
  have hcomposed (V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n)) :
      (composed V).Finite ∧
      (∀ U ∈ composed V, Subspace.IsContained U DLast) ∧
      ((composed V).PairwiseDisjoint fun U ↦
        (Subspace.range U : Set (Fin n → Fin (k + 1)))) :=
    composed_inner_tiles_facts DLast V (tiles V)
      (htilesFinite V) (htilesContained V) (htilesDisjoint V)
  let global : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) :=
    ⋃ V : 𝒱, composed V
  obtain ⟨hglobalFinite, hglobalContained, hglobalDisjoint⟩ :=
    composed_outer_tiles_facts D D₀ (fun _ ↦ rfl) 𝒱 hfinite
      hcontained hpairwise tiles (fun V ↦ by simpa only [composed] using hcomposed V)
  refine ⟨global, ?_, ?_, ?_, ?_⟩
  · simpa only [global, composed] using hglobalFinite
  · simpa only [global, composed] using hglobalContained
  · simpa only [global, composed] using hglobalDisjoint
  · let outer := hfinite.toFinset
    let innerError := fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
      (uncovered (pullback V) (tiles V)).map ⟨V, Subspace.injective V⟩
    let errors := outer.biUnion innerError
    have herrors : (errors.dens : ℝ) ≤ 2 * β := by
      simpa only [errors, outer, innerError] using
        mapped_inner_errors_density_le hβ₀ 𝒱 hfinite hpairwise
          (fun V ↦ uncovered (pullback V) (tiles V))
          (fun V ↦ (htilesDensity V).le)
    have huncovered_subset :
        uncovered (intersection D) global ⊆
          uncovered (intersection D₀) 𝒱 ∪ errors := by
      simpa only [global, composed, errors, outer, innerError, pullback, DLast] using
        uncovered_composed_tiles_subset D D₀ hsubset 𝒱 hfinite tiles
    have hdens :
        ((uncovered (intersection D) global).dens : ℝ) ≤
          ((uncovered (intersection D₀) 𝒱 ∪ errors).dens : ℝ) := by
      exact_mod_cast Finset.dens_mono huncovered_subset
    have hdens_union :
        ((uncovered (intersection D₀) 𝒱 ∪ errors).dens : ℝ) ≤
          ((uncovered (intersection D₀) 𝒱).dens : ℝ) + (errors.dens : ℝ) := by
      exact_mod_cast Finset.dens_union_le (uncovered (intersection D₀) 𝒱) errors
    refine hdens.trans_lt (hdens_union.trans_lt ?_)
    convert add_lt_add_of_lt_of_le huncovered herrors using 1
    push_cast
    ring

/-- Induction on the number of insensitive families gives one exact sufficient intersection-tiling
dimension. -/
lemma exists_intersectionTilingSufficient_dimension (k r m : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) :
    ∃ N, IntersectionTilingSufficient k r m β N := by
  induction r using Nat.strong_induction_on generalizing m with
  | h r ih =>
      obtain rfl | hr := r
      · omega
      obtain rfl | s := hr
      · obtain ⟨N, hN⟩ := exists_tilingSufficient_dimension k m hDHJ hm hβ₀
        exact ⟨N, intersectionTilingSufficient_one hN⟩
      · let M := max 1 (tilingBound k m β)
        have hM : 1 ≤ M := le_max_left _ _
        obtain ⟨N, houter⟩ :=
          ih (s + 1) (by omega) M (by omega) (by omega) hM
        have hinner : TilingSufficient k m β M :=
          tilingBound_spec k m M hDHJ hm hβ₀ (le_max_right _ _)
        exact ⟨N, extend_intersection_tiling (by omega) (by omega) hβ₀ houter hinner⟩

/-- Exact intersection-tiling sufficiency transports to every larger coordinate dimension. -/
private lemma intersectionTilingSufficient_mono {k r m N n : ℕ} {β : ℝ}
    (hN : IntersectionTilingSufficient k r m β N) (hNn : N ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  classical
  intro hr₀ hrk D hD hDβ
  let q := n - N
  have hNq : N + q = n := Nat.add_sub_of_le hNn
  let e : Fin q ⊕ Fin N ≃ Fin n :=
    (Equiv.sumComm (Fin q) (Fin N)).trans <| finSumFinEquiv.trans (finCongr hNq)
  let wordEquiv := e.arrowCongr (Equiv.refl (Fin (k + 1)))
  let D' := fun i ↦ (D i).map wordEquiv.symm.toEmbedding
  let slice := fun z : Fin q → Fin (k + 1) ↦ fun i ↦ fiber (D' i) z
  have hslice (z : Fin q → Fin (k + 1)) (i : Fin r) :
      IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (slice z i) := by
    intro x y hxy
    simp only [slice, mem_fiber, D', Finset.mem_map_equiv]
    apply hD i
    intro a hai hal c
    cases hc : e.symm c with
    | inl j => simp [wordEquiv, Equiv.arrowCongr, hc]
    | inr j => simpa [wordEquiv, Equiv.arrowCongr, hc] using hxy a hai hal j
  let I := intersection D
  let I' := I.map wordEquiv.symm.toEmbedding
  have hIdens : (I'.dens : ℝ) = (I.dens : ℝ) := by
    simp only [I', Finset.dens_map_equiv]
  have hfiberI (z : Fin q → Fin (k + 1)) :
      fiber I' z = intersection (slice z) := by
    ext y
    simp only [mem_fiber, Finset.mem_map_equiv, I', I, mem_intersection, slice, D',
      Equiv.symm_symm]
  have existsLocal (z : Fin q → Fin (k + 1)) :
      ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin N)),
        𝒱.Finite ∧
        (∀ V ∈ 𝒱, Subspace.IsContained V (intersection (slice z))) ∧
        (𝒱.PairwiseDisjoint fun V ↦
          (Subspace.range V : Set (Fin N → Fin (k + 1)))) ∧
        ((uncovered (intersection (slice z)) 𝒱).dens : ℝ) < 2 * r * β := by
    by_cases hz : 2 * r * β ≤ ((intersection (slice z)).dens : ℝ)
    · exact hN hr₀ hrk (slice z) (hslice z) hz
    · exact ⟨∅, Set.finite_empty, by simp, Set.pairwiseDisjoint_empty,
        by simpa using lt_of_not_ge hz⟩
  choose tiles hlocalFinite hlocalContained hlocalDisjoint hlocalDensity using existsLocal
  let global : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) :=
    ⋃ z, padExtraSubspace e z '' tiles z
  obtain ⟨hglobalFinite, hglobalContained, hglobalDisjoint⟩ := padded_tiles_facts e I tiles
    hlocalFinite
    (fun z V hV ↦ by simpa only [I', ← hfiberI z] using hlocalContained z V hV)
    hlocalDisjoint
  refine ⟨global, hglobalFinite, ?_, hglobalDisjoint, ?_⟩
  · simpa only [I, mem_intersection] using hglobalContained
  · let E := (uncovered I global).map wordEquiv.symm.toEmbedding
    have hfiber (z : Fin q → Fin (k + 1)) :
        fiber E z = uncovered (intersection (slice z)) (tiles z) := by
      rw [← hfiberI z]
      simpa only [E, global, I', wordEquiv] using fiber_uncovered_padded e I tiles z
    have hEdens :
        (E.dens : ℝ) = ((uncovered I global).dens : ℝ) := by
      simp only [E, Finset.dens_map_equiv]
    rw [← hEdens, ← average_density_fiber]
    apply Finset.expect_lt
    · intro z _
      rw [hfiber]
      exact (hlocalDensity z).le
    · let z : Fin q → Fin (k + 1) := fun _ ↦ 0
      refine ⟨z, Finset.mem_univ z, ?_⟩
      rw [hfiber]
      exact hlocalDensity z

/-- Intersection-tiling sufficiency is upward closed after padding with unused final
coordinates. -/
lemma exists_eventually_intersectionTilingSufficient (k r m : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) :
    ∃ N, ∀ n ≥ N, IntersectionTilingSufficient k r m β n := by
  obtain ⟨N, hN⟩ :=
    exists_intersectionTilingSufficient_dimension k r m hDHJ hr₀ hrk hm hβ₀
  exact ⟨N, fun _n hn ↦ intersectionTilingSufficient_mono hN hn⟩

/-- A sufficient ambient dimension for tiling an intersection of insensitive families, again
selected under `HasDensityHJ k`. -/
noncomputable def intersectionTilingBound (k r m : ℕ) (β : ℝ) : ℕ := by
  classical
  exact if h : HasDensityHJ k ∧ 1 ≤ r ∧ r ≤ k ∧ 1 ≤ m ∧ 0 < β then
    Nat.find (exists_eventually_intersectionTilingSufficient
      k r m h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

/-- The selected intersection-tiling bound satisfies the tiling predicate in every larger
dimension. -/
lemma intersectionTilingBound_spec (k r m n : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k r m β ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  classical
  rw [intersectionTilingBound,
    dif_pos ⟨hDHJ, hr₀, hrk, hm, hβ₀⟩] at hn
  exact Nat.find_spec
    (exists_eventually_intersectionTilingSufficient k r m hDHJ hr₀ hrk hm hβ₀) n hn

/-- An intersection of insensitive families can be tiled by disjoint subspaces. -/
lemma exists_disjoint_subspaces_iInter {k : ℕ} (r m n : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    (β : ℝ) (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k r m β ≤ n)
    (D : Fin r → Finset (Fin n → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i))
    (hDβ : 2 * r * β ≤ ((intersection D).dens : ℝ)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      𝒱.Finite ∧
      (∀ V ∈ 𝒱, Subspace.IsContained V (intersection D)) ∧
      (𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (Fin n → Fin (k + 1)))) ∧
      ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β :=
  intersectionTilingBound_spec k r m n hDHJ hr₀ hrk hm hβ₀ hn hr₀ hrk D hD hDβ

end IsInsensitive
end DensityHalesJewett

end

section

/- From DensityHalesJewett.DensityIncrement.CorrelatedFibers by Gabriel Dahia. -/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- A finite word family contains no complete combinatorial line. -/
def IsLineFree {α ι : Type*} (A : Finset (ι → α)) : Prop :=
  ∀ l : Combinatorics.Line α ι, ∃ a, l a ∉ A

/-- Pull a word family back to the parameter cube of a subspace. -/
def pullback {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι → α)) : Finset (η → α) :=
  Finset.univ.filter fun x ↦ V x ∈ A

/-- The working parameter dimension of the correlated-fibers lemma. -/
noncomputable def correlatedFibersParameters (k m : ℕ) (δ : ℝ) : ℕ :=
  max m (Parameters.m₀ k δ)

/-- The line-canonization dimension of the correlated-fibers lemma. -/
noncomputable def correlatedFibersLines (k m : ℕ) (δ : ℝ) : ℕ :=
  max 1 (GrahamRothschild.bound (k + 1) 2 (correlatedFibersParameters k m δ))

/-- A bound for the correlated-fibers lemma.  Uniformization now returns its own coordinate cut,
so the bound constrains the total ambient dimension. -/
noncomputable def correlatedFibersBound (k m : ℕ) (δ : ℝ) : ℕ :=
  Subspace.variableCutFibersBound (k + 1) (correlatedFibersLines k m δ)
    (Parameters.η k δ ^ 2 / 2)

/-- Uniformization followed by line canonization produces a large subspace on which every
restricted-alphabet line is uniformly good or uniformly sparse. -/
lemma exists_uniform_fibers_and_homogeneous_lines {k M L : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ)
    {ι κ : Type*} [Finite ι] [Fintype (κ → Fin (k + 1))]
    [Fintype (ι ⊕ κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ))
    (huniform : 1 ≤ L → ∃ U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι,
      ∀ x, (A.dens : ℝ) - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
      ((∀ l : Combinatorics.Line (Fin k) (Fin M),
          Parameters.θ k δ ≤
            ((Finset.univ.filter fun y ↦
              ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) ∨
        (∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k δ)) := by
  let : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      simp only [Fintype.card_fin]
      omega)
  let ε := Parameters.η k δ ^ 2 / 2
  have hε₀ : 0 < ε := by positivity [Parameters.η_pos hk hδ₀]
  by_cases hM : 1 ≤ M
  · have hL : 1 ≤ L := by
      by_contra hL
      obtain rfl : L = 0 := by omega
      obtain ⟨R, _⟩ :=
        GrahamRothschild.lines_twoColor (Fin (k + 1)) M 0
          (by simpa only [Fintype.card_fin] using hGR) ∅
      obtain ⟨i, _⟩ := R.proper ⟨0, hM⟩
      exact Fin.elim0 i
    obtain ⟨U, hU⟩ := huniform hL
    let : Fintype (Combinatorics.Line (Fin (k + 1)) (Fin L)) :=
      Subspace.lineFintype (k + 1) L
    let goodLines :=
      Finset.univ.filter fun q : Combinatorics.Line (Fin (k + 1)) (Fin L) ↦
        Parameters.θ k δ ≤
          ((Finset.univ.filter fun y ↦
            ∀ a : Fin k, Sum.elim (U (q a.castSucc)) y ∈ A).dens : ℝ)
    obtain ⟨R, hgood | hbad⟩ :=
      GrahamRothschild.lines_twoColor (Fin (k + 1)) M L
        (by simpa only [Fintype.card_fin] using hGR) goodLines
    · refine ⟨Subspace.compose U R, ?_, ?_⟩
      · intro x
        rw [Subspace.compose_apply]
        have hx := hU (R x)
        linarith
      · left
        intro l
        have hl := hgood (l.map Fin.castSucc)
        simpa only [goodLines, Finset.mem_filter, Finset.mem_univ, true_and,
          Subspace.mapLine_apply, Combinatorics.Line.map_apply,
          Subspace.compose_apply] using hl
    · refine ⟨Subspace.compose U R, ?_, ?_⟩
      · intro x
        rw [Subspace.compose_apply]
        have hx := hU (R x)
        linarith
      · right
        intro l
        have hl := hbad (l.map Fin.castSucc)
        simp only [goodLines, Finset.mem_filter, Finset.mem_univ, true_and,
          Subspace.mapLine_apply, Combinatorics.Line.map_apply] at hl
        simpa only [Subspace.compose_apply] using lt_of_not_ge hl
  · have hM₀ : M = 0 := by omega
    subst M
    let : Fintype (ι → Fin (k + 1)) := Fintype.ofFinite _
    have havg :
        δ ≤ 𝔼 x : ι → Fin (k + 1), ((fiber A x).dens : ℝ) := by
      simpa only [average_density_fiber] using hA
    obtain ⟨x, _, hx⟩ :=
      Finset.exists_le_of_le_expect Finset.univ_nonempty havg
    let W : Combinatorics.Subspace (Fin 0) (Fin (k + 1)) ι := {
      idxFun := fun i ↦ Sum.inl (x i)
      proper := fun e ↦ Fin.elim0 e
    }
    refine ⟨W, ?_, ?_⟩
    · intro z
      have hW : W z = x := by
        funext i
        simp only [W, Combinatorics.Subspace.coe_apply, Sum.elim_inl, id_eq]
      rw [hW]
      dsimp only [ε] at hε₀
      linarith
    · left
      intro l
      exact Fin.elim0 l.proper.choose

/-- Restricting the parameter directions of a good correlated-fibers subspace preserves its
uniform fiber and common-line-fiber estimates. -/
lemma restrict_correlated_fibers_subspace {k m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    {δ : ℝ} {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι)
    (hfibers : ∀ x,
      δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k δ ≤
        ((Finset.univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k δ ≤
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) hm hmM
  let V := Subspace.compose W R
  refine ⟨V, ?_, ?_⟩
  · intro x
    simpa only [V, Subspace.compose_apply] using hfibers (R x)
  · intro l
    let Rk := Subspace.repeatInitial (Fin k) hm hmM
    simpa only [V, R, Rk, Subspace.compose_apply, Subspace.composeLine_apply,
      Subspace.repeatInitial_map] using
        hlines (Subspace.composeLine Rk l)

/-- Uniformize the fibers and canonize their line-density coloring.

The working parameter dimension is chosen large enough both for the requested `m`-dimensional
output and for the density Hales--Jewett argument at dimension `Parameters.m₀ k δ`.  In the
monochromatic good case, restrict the working subspace to `m` parameters.  In the bad case, retain
the larger subspace as a certificate whose every restricted-alphabet line has common-suffix density
strictly below `Parameters.θ k δ`. -/
lemma exists_correlated_fibers_or_sparse_certificate {k M L : ℕ} (hk : 2 ≤ k)
    (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ₀ : 0 < δ)
    {ι κ : Type*} [Finite ι] [Fintype (κ → Fin (k + 1))]
    [Fintype (ι ⊕ κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hmM : m ≤ M) (hm₀M : Parameters.m₀ k δ ≤ M)
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L)
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (hA : δ ≤ (A.dens : ℝ))
    (huniform : 1 ≤ L → ∃ U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι,
      ∀ x, (A.dens : ℝ) - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    (∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k δ ≤
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) ∨
      ∃ M : ℕ, Parameters.m₀ k δ ≤ M ∧
        ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
          (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
          ∀ l : Combinatorics.Line (Fin k) (Fin M),
            ((Finset.univ.filter fun y ↦
              ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
                Parameters.θ k δ := by
  obtain ⟨W, hfibers, hgood | hsparse⟩ :=
    exists_uniform_fibers_and_homogeneous_lines hk hδ₀ hGR A hA huniform
  · exact .inl <|
      restrict_correlated_fibers_subspace hm hmM A W hfibers hgood
  · right
    exact ⟨M, hm₀M, W, hfibers, hsparse⟩

/-- Uniformly dense fibers force a positive-density set of suffixes whose restricted parameter
slice has density at least `δ / 4`. -/
lemma dense_suffixes_of_uniform_fibers {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι)
    (hfibers : ∀ x,
      δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    δ / 4 ≤
      ((Finset.univ.filter fun y : κ → Fin (k + 1) ↦
        δ / 4 ≤
          ((Finset.univ.filter fun x : Fin M → Fin k ↦
            Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let f := fun y : κ → Fin (k + 1) ↦
    ((Finset.univ.filter fun x : Fin M → Fin k ↦
      Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)
  have hη₀ := Parameters.η_pos hk hδ₀
  have hηδ := Parameters.η_le_δ_div_six k δ
  have havg : δ - Parameters.η k δ ^ 2 / 2 ≤
      Finset.expect Finset.univ f := by
    rw [Subspace.average_restrictedParameterSlice]
    exact Finset.le_expect Finset.univ_nonempty fun x _ ↦ hfibers (Fin.castSucc ∘ x)
  have hthreshold := density_ge_threshold f
    (δ - Parameters.η k δ ^ 2 / 2) (δ / 4)
    (fun y ↦ by
      dsimp only [f]
      exact_mod_cast Finset.dens_le_one)
    (by nlinarith [sq_nonneg δ]) havg
  refine (le_div_iff₀ (by linarith : 0 < 1 - δ / 4)).mpr ?_ |>.trans hthreshold
  nlinarith [sq_nonneg δ]

/-- Density Hales--Jewett in every dense suffix slice, followed by finite pigeonhole, produces
one parameter line shared by at least a `θ`-density set of suffixes. -/
lemma exists_popular_line_of_dense_suffixes {k M : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hM : Parameters.m₀ k δ ≤ M)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι)
    (hfibers : ∀ x,
      δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k δ ≤
        ((Finset.univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  classical
  let q := Parameters.m₀ k δ
  have hq₀ : 0 < q := Parameters.m₀_pos k δ
  let R := Subspace.repeatInitial (Fin (k + 1)) (Nat.one_le_iff_ne_zero.mpr hq₀.ne') hM
  let W₀ := Subspace.compose W R
  have hW₀ : ∀ x,
      δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W₀ x)).dens : ℝ) := by
    intro x
    simpa only [W₀, Subspace.compose_apply] using hfibers (R x)
  have hdense := dense_suffixes_of_uniform_fibers hk hδ₀ hδ₁ A W₀ hW₀
  let := Subspace.lineFintype k q
  let B := Finset.univ.filter fun y : κ → Fin (k + 1) ↦
    δ / 4 ≤
      ((Finset.univ.filter fun x : Fin q → Fin k ↦
        Sum.elim (W₀ (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)
  have hB : δ / 4 ≤ (B.dens : ℝ) := by
    simpa only [B] using hdense
  have hBne : B.Nonempty :=
    Finset.dens_pos.mp (by exact_mod_cast lt_of_lt_of_le (by linarith : 0 < δ / 4) hB)
  have hbound : Subspace.densityOneBound k (δ / 4) ≤ q := by
    dsimp only [q]
    rw [Subspace.densityOneBound, dif_pos ⟨by linarith, hDHJ⟩,
      Parameters.m₀, dif_pos ⟨hδ₀, hDHJ⟩]
    omega
  have existsLine (y : κ → Fin (k + 1)) (hy : y ∈ B) :
      ∃ l : Combinatorics.Line (Fin k) (Fin q),
        ∀ a, Sum.elim (W₀ (Fin.castSucc ∘ l a)) y ∈ A := by
    let S := Finset.univ.filter fun x : Fin q → Fin k ↦
      Sum.elim (W₀ (Fin.castSucc ∘ x)) y ∈ A
    obtain ⟨l, hl⟩ :=
      Subspace.densityOneBound_spec hDHJ (δ / 4) (by linarith) q hbound S <|
        Subspace.card_le_of_density_le (by omega) (δ / 4) S
          (by simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, S] using hy)
    exact ⟨l, fun a ↦ by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hl a⟩
  choose lineAt hlineAt using fun y : {y // y ∈ B} ↦ existsLine y y.2
  let l₀ := lineAt ⟨hBne.choose, hBne.choose_spec⟩
  let : Nonempty (Combinatorics.Line (Fin k) (Fin q)) := ⟨l₀⟩
  let f : (κ → Fin (k + 1)) → Combinatorics.Line (Fin k) (Fin q) := fun y ↦
    if hy : y ∈ B then lineAt ⟨y, hy⟩ else l₀
  obtain ⟨l, hl⟩ := Subspace.exists_fiber_density B f
  have hcommon :
      (B.filter fun y ↦ f y = l) ⊆
        Finset.univ.filter fun y ↦
          ∀ a, Sum.elim (W₀ (Fin.castSucc ∘ l a)) y ∈ A := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hline : lineAt ⟨y, hy.1⟩ = l := by
      simpa only [f, dif_pos hy.1] using hy.2
    intro a
    rw [← hline]
    exact hlineAt ⟨y, hy.1⟩ a
  have hcard :
      (Fintype.card (Combinatorics.Line (Fin k) (Fin q)) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ q - (k : ℝ) ^ q := by
    rw [Subspace.card_line k q (by omega), Nat.cast_sub]
    · simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    · exact Nat.pow_le_pow_left (Nat.le_succ k) q
  have hθ :
      Parameters.θ k δ ≤
        (B.dens : ℝ) / Fintype.card (Combinatorics.Line (Fin k) (Fin q)) := by
    unfold Parameters.θ
    rw [← hcard]
    exact div_le_div_of_nonneg_right hB (by positivity)
  let Rk := Subspace.repeatInitial (Fin k) (Nat.one_le_iff_ne_zero.mpr hq₀.ne') hM
  refine ⟨Subspace.composeLine Rk l, hθ.trans (hl.trans ?_)⟩
  exact_mod_cast Finset.dens_le_dens <| by
    simpa only [W₀, R, Rk, Subspace.compose_apply, Subspace.composeLine_apply,
      Subspace.repeatInitial_map] using hcommon

/-- The uniformly sparse certificate is impossible.

Average the dense fibers over suffixes, find many suffix slices of density at least `δ / 4`, and
apply `hDHJ` on an embedded `Parameters.m₀ k δ`-dimensional parameter cube in each such slice.
Pigeonholing the resulting lines gives one line with common-suffix density at least
`Parameters.θ k δ`, contradicting the certificate. -/
lemma not_exists_sparse_correlated_fibers_certificate {k : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1))) :
    ¬ ∃ M : ℕ, Parameters.m₀ k δ ≤ M ∧
      ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
        (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
        ∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k δ := by
  rintro ⟨M, hM, W, hfibers, hsparse⟩
  obtain ⟨l, hl⟩ :=
    exists_popular_line_of_dense_suffixes hk hDHJ hδ₀ hδ₁ hM A W hfibers
  exact (not_lt_of_ge hl) (hsparse l)

/-- Every parameter-cube line in a suitable subspace has a dense common fiber. -/
lemma exists_subspace_correlated_fibers {k M L : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Finite ι] [Fintype (κ → Fin (k + 1))]
    [Fintype (ι ⊕ κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hmM : m ≤ M) (hm₀M : Parameters.m₀ k δ ≤ M)
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L)
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (hA : δ ≤ (A.dens : ℝ))
    (huniform : 1 ≤ L → ∃ U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι,
      ∀ x, (A.dens : ℝ) - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k δ ≤
          ((Finset.univ.filter fun y ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) :=
  (exists_correlated_fibers_or_sparse_certificate hk m hm δ hδ₀ hmM hm₀M hGR A hA
    huniform).resolve_right (not_exists_sparse_correlated_fibers_certificate hk hDHJ δ hδ₀ hδ₁ A)

/-- The pullback of a word family to a subspace after fixing the suffix coordinates. -/
def suffixPullback {α η ι κ : Type*} [Fintype (η → α)]
    [DecidableEq (ι ⊕ κ → α)] (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι ⊕ κ → α)) (y : κ → α) : Finset (η → α) :=
  Finset.univ.filter fun x ↦ Sum.elim (V x) y ∈ A

/-- The parameter lines whose first-`k` points belong to a word family at a fixed suffix. -/
def suffixLines {k m : ℕ} {ι κ : Type*}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (y : κ → Fin (k + 1)) :
    Finset (Combinatorics.Line (Fin k) (Fin m)) :=
  Finset.univ.filter fun l ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A

/-- Fix suffix coordinates of a subspace. -/
def Subspace.fixSuffix {α η ι κ : Type*} (V : Combinatorics.Subspace η α ι)
    (y : κ → α) : Combinatorics.Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim V.idxFun (Sum.inl ∘ y)
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨Sum.inl i, hi⟩

/-- Fix suffix coordinates and transport the ambient coordinates along an equivalence. -/
def Subspace.fixSuffixReindex {α η ι κ ζ : Type*} (e : ι ⊕ κ ≃ ζ)
    (V : Combinatorics.Subspace η α ι) (y : κ → α) :
    Combinatorics.Subspace η α ζ :=
  (Subspace.fixSuffix V y).reindex (Equiv.refl _) (Equiv.refl _) e

/-- Pointwise fiber lower bounds imply the corresponding average lower bound for fixed-suffix
pullbacks.  This is a finite double-counting argument. -/
lemma average_suffixPullback_lower {α η ι κ : Type*} [Nonempty α] [Fintype (η → α)]
    [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (ι ⊕ κ → α)) (r : ℝ)
    (hV : ∀ x, r ≤ ((fiber A (V x)).dens : ℝ)) :
    r ≤ 𝔼 y : κ → α, ((suffixPullback V A y).dens : ℝ) := by
  have h_expect_eq : 𝔼 x : η → α, ((fiber A (V x)).dens : ℝ) =
      𝔼 y : κ → α, ((suffixPullback V A y).dens : ℝ) := by
    calc
      𝔼 x : η → α, ((fiber A (V x)).dens : ℝ)
          = 𝔼 x : η → α, 𝔼 y : κ → α, (Set.indicator (fiber A (V x)) (1 : (κ → α) → ℝ) y : ℝ) := by
        simp
      _ = 𝔼 y : κ → α, 𝔼 x : η → α, (Set.indicator (fiber A (V x)) (1 : (κ → α) → ℝ) y : ℝ) := by
        rw [Finset.expect_comm (Finset.univ : Finset (η → α)) (Finset.univ : Finset (κ → α))]
      _ = 𝔼 y : κ → α, 𝔼 x : η → α,
          (Set.indicator (suffixPullback V A y) (1 : (η → α) → ℝ) x : ℝ) := by
        apply Finset.expect_congr rfl
        intro y _
        apply Finset.expect_congr rfl
        intro x _
        by_cases h : Sum.elim (V x) y ∈ A <;> simp [fiber, suffixPullback, h]
      _ = 𝔼 y : κ → α, ((suffixPullback V A y).dens : ℝ) := by
        simp
  have h_r_le_expect : r ≤ 𝔼 x : η → α, ((fiber A (V x)).dens : ℝ) :=
    Finset.le_expect (Finset.univ_nonempty (α := η → α)) fun x _ => hV x
  exact h_r_le_expect.trans h_expect_eq.le

/-- If a function has average at least `δ - η²/2` but never reaches `δ + η²/2`, then it is at
least `δ - 2η` on all but an `η`-fraction of its domain. -/
lemma density_near_average {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (δ η : ℝ) (hη₀ : 0 < η)
    (havg : δ - η ^ 2 / 2 ≤ 𝔼 x : X, f x)
    (hupper : ∀ x, f x < δ + η ^ 2 / 2) :
    1 - η ≤ ((Finset.univ.filter fun x ↦ δ - 2 * η ≤ f x).dens : ℝ) := by
  set H := Finset.univ.filter fun x ↦ δ - 2 * η ≤ f x
  by_cases hH : 1 - η ≤ (H.dens : ℝ)
  · exact hH
  · exfalso
    have hfg : ∀ x : X, f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η)
        * (Set.indicator H (1 : X → ℝ) x : ℝ) := by
      intro x
      by_cases hxH : x ∈ H
      · rw [Set.indicator_of_mem (by simpa using hxH), Pi.one_apply, mul_one]
        linarith [hupper x]
      · rw [Set.indicator_of_notMem (by simpa using hxH), mul_zero, add_zero]
        have : ¬(δ - 2 * η ≤ f x) := by simpa [H] using hxH
        linarith
    have hexpect : 𝔼 x : X, f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * ((H.dens : ℝ)) := by
      apply (Finset.expect_le_expect fun x _ ↦ hfg x).trans_eq
      rw [Finset.expect_add_distrib, Finset.expect_const univ_nonempty, ← Finset.mul_expect]
      simp
    linarith [havg, hexpect,
      mul_le_mul_of_nonneg_left (not_le.mp hH).le (by positivity : (0 : ℝ) ≤ η ^ 2 / 2 + 2 * η),
      mul_pos hη₀ hη₀, pow_pos hη₀ 3]

/-- Dense common suffix fibers for every line give the same lower bound for the average
fixed-suffix line density.  This is the second finite double-counting step. -/
lemma average_suffixLines_lower {k m : ℕ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))]
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (θ : ℝ)
    (hV : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      θ ≤ ((Finset.univ.filter fun y ↦
        ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    θ ≤ 𝔼 y : κ → Fin (k + 1), ((suffixLines V A y).dens : ℝ) := by
  have h_expect_eq : 𝔼 l : Combinatorics.Line (Fin k) (Fin m),
      ((Finset.univ.filter fun y ↦
        ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) =
      𝔼 y : κ → Fin (k + 1), ((suffixLines V A y).dens : ℝ) := by
    calc
      𝔼 l : Combinatorics.Line (Fin k) (Fin m),
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)
          = 𝔼 l : Combinatorics.Line (Fin k) (Fin m),
            𝔼 y : κ → Fin (k + 1),
            (Set.indicator (Finset.univ.filter fun y ↦
              ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A)
              (1 : (κ → Fin (k + 1)) → ℝ) y : ℝ) := by
        apply Finset.expect_congr rfl
        intro l _
        rw [← Finset.expect_indicator_one]
      _ = 𝔼 y : κ → Fin (k + 1),
          𝔼 l : Combinatorics.Line (Fin k) (Fin m),
          (Set.indicator (Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A)
            (1 : (κ → Fin (k + 1)) → ℝ) y : ℝ) := by
        rw [Finset.expect_comm (Finset.univ : Finset (Combinatorics.Line (Fin k) (Fin m)))
          (Finset.univ : Finset (κ → Fin (k + 1)))]
      _ = 𝔼 y : κ → Fin (k + 1),
          𝔼 l : Combinatorics.Line (Fin k) (Fin m),
          (Set.indicator (suffixLines V A y)
            (1 : Combinatorics.Line (Fin k) (Fin m) → ℝ) l : ℝ) := by
        apply Finset.expect_congr rfl
        intro y _
        apply Finset.expect_congr rfl
        intro l _
        dsimp [suffixLines]
        by_cases h : ∀ a : Fin k, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A <;> simp [h]
      _ = 𝔼 y : κ → Fin (k + 1), ((suffixLines V A y).dens : ℝ) := by
        simp
  have h_θ_le_expect : θ ≤ 𝔼 l : Combinatorics.Line (Fin k) (Fin m),
      ((Finset.univ.filter fun y ↦
        ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) :=
    Finset.le_expect (Finset.univ_nonempty (α := Combinatorics.Line (Fin k) (Fin m)))
      fun l _ => hV l
  exact h_θ_le_expect.trans h_expect_eq.le

/-- A function bounded above by one with average at least `θ` exceeds `θ/2` on a set of
density at least `θ/2`. -/
lemma density_half_threshold {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hf₁ : ∀ x, f x ≤ 1) (havg : θ ≤ 𝔼 x : X, f x) :
    θ / 2 ≤ ((Finset.univ.filter fun x ↦ θ / 2 ≤ f x).dens : ℝ) := by
  refine le_trans ?_
    (density_ge_threshold f θ (θ / 2) hf₁ (by linarith) havg)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ / 2)]
  nlinarith [sq_nonneg (θ / 2)]

/-- Two subsets of densities at least `1-η` and `θ/2` intersect when `η < θ/2`. -/
lemma exists_mem_inter_of_large_density {X : Type*} [Fintype X]
    (S T : Finset X) (η θ : ℝ)
    (hS : 1 - η ≤ (S.dens : ℝ)) (hT : θ / 2 ≤ (T.dens : ℝ))
    (hηθ : η < θ / 2) : ∃ x, x ∈ S ∧ x ∈ T := by
  classical
  by_contra h
  have hunion : ((S ∪ T).dens : ℝ) = (S.dens : ℝ) + (T.dens : ℝ) := by
    exact_mod_cast Finset.dens_union_of_disjoint
      (Finset.disjoint_left.mpr fun x hxS hxT ↦ h ⟨x, hxS, hxT⟩)
  have hle : ((S ∪ T).dens : ℝ) ≤ 1 := by
    exact_mod_cast Finset.dens_le_one (s := S ∪ T)
  linarith [hunion, hle]

/-- Correlated fibers yield either a dense fixed suffix or a fixed suffix supporting many
complete parameter lines. -/
lemma exists_suffix_many_lines {k m : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (Fin m → Fin (k + 1))]
    [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (hfiber : ∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      Parameters.θ k δ ≤
        ((Finset.univ.filter fun y ↦
          ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    (∃ y, δ + Parameters.η k δ ^ 2 / 2 ≤
      ((suffixPullback V A y).dens : ℝ)) ∨
    ∃ y, δ - 2 * Parameters.η k δ ≤ ((suffixPullback V A y).dens : ℝ) ∧
      Parameters.θ k δ / 2 ≤ ((suffixLines V A y).dens : ℝ) := by
  classical
  let f := fun y : κ → Fin (k + 1) ↦ ((suffixPullback V A y).dens : ℝ)
  let g := fun y : κ → Fin (k + 1) ↦ ((suffixLines V A y).dens : ℝ)
  by_cases hinc : ∃ y, δ + Parameters.η k δ ^ 2 / 2 ≤ f y
  · exact .inl hinc
  right
  have hη₀ : 0 < Parameters.η k δ := Parameters.η_pos hk hδ₀
  have hη₁ : Parameters.η k δ ≤ 1 :=
    (Parameters.η_le_δ_div_six k δ).trans (by linarith)
  have havgf : δ - Parameters.η k δ ^ 2 / 2 ≤ 𝔼 y, f y :=
    average_suffixPullback_lower V A _ hfiber
  have hupper : ∀ y, f y < δ + Parameters.η k δ ^ 2 / 2 := by
    intro y
    exact lt_of_not_ge fun hy ↦ hinc ⟨y, hy⟩
  have hmostly : 1 - Parameters.η k δ ≤
      ((Finset.univ.filter fun y ↦ δ - 2 * Parameters.η k δ ≤ f y).dens : ℝ) :=
    density_near_average f δ (Parameters.η k δ) hη₀ havgf hupper
  have havgg : Parameters.θ k δ ≤ 𝔼 y, g y :=
    average_suffixLines_lower V A (Parameters.θ k δ) hlines
  have hmany : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun y ↦ Parameters.θ k δ / 2 ≤ g y).dens : ℝ) := by
    refine density_half_threshold g (Parameters.θ k δ) (Parameters.θ_pos hk hδ₀)
      (Parameters.θ_le_one hk hδ₁) ?_ havgg
    intro y
    dsimp only [g]
    exact_mod_cast Finset.dens_le_one (s := suffixLines V A y)
  obtain ⟨y, hy₁, hy₂⟩ := exists_mem_inter_of_large_density
    (Finset.univ.filter fun y ↦ δ - 2 * Parameters.η k δ ≤ f y)
    (Finset.univ.filter fun y ↦ Parameters.θ k δ / 2 ≤ g y)
    (Parameters.η k δ) (Parameters.θ k δ) hmostly hmany
    (Parameters.η_lt_θ_div_two hk hδ₀)
  refine ⟨y, ?_, ?_⟩
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, f] using hy₁
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, g] using hy₂

/-- Fixing a suffix and reindexing preserves the relative-density and complete-line statistics.
The proof is coordinate bookkeeping using `Subspace.reindex_apply` and `Finset.mem_map_equiv`. -/
lemma Subspace.fixSuffixReindex_statistics {k m : ℕ} {ι κ ζ : Type*}
    [Fintype (Fin m → Fin (k + 1))]
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ζ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (e : ι ⊕ κ ≃ ζ) (A : Finset (ζ → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (y : κ → Fin (k + 1)) :
    let A' := A.map ((e.arrowCongr (Equiv.refl _)).symm.toEmbedding)
    (Subspace.relativeDensity (Subspace.fixSuffixReindex e V y) A : ℝ) =
        ((suffixPullback V A' y).dens : ℝ) ∧
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, Subspace.fixSuffixReindex e V y (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) =
        ((suffixLines V A' y).dens : ℝ) := by
  intro A'
  have h_fixSuffix_eval (x : Fin m → Fin (k + 1)) :
      (Subspace.fixSuffix V y : (Fin m → Fin (k + 1)) → (ι ⊕ κ → Fin (k + 1))) x
        = Sum.elim (V x) y := by
    ext j
    cases j <;> simp [Subspace.fixSuffix, Combinatorics.Subspace.coe_apply]
  have h_eval (x : Fin m → Fin (k + 1)) :
      Subspace.fixSuffixReindex e V y x = Sum.elim (V x) y ∘ e.symm := by
    calc
      Subspace.fixSuffixReindex e V y x
          = (Subspace.fixSuffix V y) x ∘ e.symm := by
        ext i
        simp [Subspace.fixSuffixReindex, Combinatorics.Subspace.reindex_apply]
      _ = Sum.elim (V x) y ∘ e.symm := by rw [h_fixSuffix_eval x]
  have h_mem_map (x : Fin m → Fin (k + 1)) :
      Subspace.fixSuffixReindex e V y x ∈ A ↔ Sum.elim (V x) y ∈ A' := by
    rw [h_eval x]
    dsimp [A']
    simp [Finset.mem_map_equiv, Equiv.arrowCongr]
  constructor
  · dsimp [Subspace.relativeDensity, suffixPullback]
    congr
    ext x
    simp [h_mem_map x]
  · dsimp [suffixLines]
    congr
    ext l
    exact forall_congr' fun a ↦ h_mem_map (Fin.castSucc ∘ l a)

/-- A bound for the many-lines lemma. -/
noncomputable def manyLinesBound (k m : ℕ) (δ : ℝ) : ℕ :=
  correlatedFibersBound k m δ

/-- Either density has already increased on an `m`-subspace, or a dense slice contains a positive
proportion of all parameter-cube lines. -/
lemma exists_subspace_many_lines {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    (m : ℕ) [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (hm : 1 ≤ m) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (n : ℕ) (hn : manyLinesBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)) ∨
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ - 2 * Parameters.η k δ ≤ (Subspace.relativeDensity V A : ℝ) ∧
      Parameters.θ k δ / 2 ≤
        ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
          ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) := by
  classical
  have hε₀ : 0 < Parameters.η k δ ^ 2 / 2 := by
    positivity [Parameters.η_pos hk hδ₀]
  obtain ⟨p, q, e, _hq, U, hU⟩ :=
    Subspace.variableCutFibersBound_spec (k + 1) (correlatedFibersLines k m δ) n
      (le_max_left _ _) hε₀ (by simpa only [manyLinesBound, correlatedFibersBound] using hn) A
  let A' := Subspace.splitWords e A
  have hA' : δ ≤ (A'.dens : ℝ) := by
    simpa only [A', Subspace.dens_splitWords] using hA
  obtain ⟨W, hWfiber, hWlines⟩ :=
    exists_subspace_correlated_fibers hk hDHJ m hm δ hδ₀ hδ₁
      (ι := Fin p) (κ := Fin q) (M := correlatedFibersParameters k m δ)
      (L := correlatedFibersLines k m δ) (le_max_left _ _) (le_max_right _ _)
      (le_max_right _ _) A' hA' (fun _ ↦ ⟨U, fun x ↦ by
        simpa only [A', Subspace.dens_splitWords] using hU x⟩)
  obtain ⟨y, hy⟩ | ⟨y, hy, hylines⟩ :=
    exists_suffix_many_lines hk δ hδ₀ hδ₁ A' W hWfiber hWlines
  · left
    use Subspace.fixSuffixReindex e W y
    rw [(Subspace.fixSuffixReindex_statistics e A W y).1]
    simpa only [A', Subspace.splitWords] using hy
  · right
    refine ⟨Subspace.fixSuffixReindex e W y, ?_, ?_⟩
    · rw [(Subspace.fixSuffixReindex_statistics e A W y).1]
      simpa only [A', Subspace.splitWords] using hy
    · rw [(Subspace.fixSuffixReindex_statistics e A W y).2]
      simpa only [A', Subspace.splitWords] using hylines

end DensityHalesJewett

end

section

/- From DensityHalesJewett.DensityIncrement.StructuredCorrelation by Gabriel Dahia. -/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- A power of the restricted-alphabet proportion eventually falls below the error tolerance. -/
lemma exists_restrictedParameterWords_decay {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    ∃ m : ℕ, ((k : ℝ) / (k + 1)) ^ m < Parameters.η k δ := by
  apply exists_pow_lt_of_lt_one (Parameters.η_pos hk hδ₀)
  apply (div_lt_one (by positivity : 0 < (k + 1 : ℝ))).mpr
  norm_num

/-- A parameter-cube dimension sufficient for the insensitive-intersection construction. -/
noncomputable def insensitiveIntersectionDimension (k : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 2 ≤ k ∧ 0 < δ then
    Nat.find (exists_restrictedParameterWords_decay h.1 h.2)
  else 0

/-- Above the selected dimension, the restricted-alphabet proportion is at most the error
tolerance. -/
lemma insensitiveIntersectionDimension_spec {k m : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hm : insensitiveIntersectionDimension k δ ≤ m) :
    ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k δ := by
  classical
  rw [insensitiveIntersectionDimension, dif_pos ⟨hk, hδ₀⟩] at hm
  refine (pow_le_pow_of_le_one (by positivity) ?_ hm).trans ?_
  · exact (div_le_one (by positivity : 0 < (k + 1 : ℝ))).mpr (by norm_num)
  · exact (Nat.find_spec (exists_restrictedParameterWords_decay hk hδ₀)).le

/-- Replace every occurrence of the final alphabet letter by a fixed restricted-alphabet
letter. -/
def replaceLastLetter {k m : ℕ} (i : Fin k) (x : Fin m → Fin (k + 1)) :
    Fin m → Fin (k + 1) :=
  fun c ↦ if x c = Fin.last k then i.castSucc else x c

/-- The endpoint family associated with one restricted-alphabet letter. -/
def endpointFamily {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (i : Fin k) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.filter fun x ↦ V (replaceLastLetter i x) ∈ A

/-- Parameter words which avoid the final alphabet letter. -/
def restrictedParameterWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.filter fun x ↦ ∀ c, x c ≠ Fin.last k

/-- The restricted parameter words are exactly the pointwise images of `Fin k`-valued words. -/
lemma restrictedParameterWords_eq_map (k m : ℕ) :
    restrictedParameterWords k m =
      Finset.univ.map (Function.Embedding.piCongrRight fun _ : Fin m ↦
        (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))) := by
  classical
  ext x
  simp only [restrictedParameterWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map]
  constructor
  · intro hx
    let y : Fin m → Fin k := fun c ↦ (x c).castPred (hx c)
    refine ⟨y, ?_⟩
    funext c
    exact Fin.castSucc_castPred (x c) (hx c)
  · rintro ⟨y, rfl⟩ c
    exact Fin.castSucc_ne_last (y c)

/-- The density of restricted parameter words is the expected power of the alphabet ratio. -/
lemma restrictedParameterWords_density (k m : ℕ) :
    ((restrictedParameterWords k m).dens : ℝ) = ((k : ℝ) / (k + 1)) ^ m := by
  rw [restrictedParameterWords_eq_map, Finset.nnratCast_dens, Finset.card_map,
    Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin,
    Fintype.card_pi_const, Fintype.card_fin]
  rw [div_pow]
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Each endpoint family is insensitive to interchanging its selected letter with the final
letter. -/
lemma endpointFamily_isInsensitive {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) (i : Fin k) :
    IsInsensitive i.castSucc (Fin.last k) (endpointFamily A V i) := by
  intro x y hxy
  have hreplace : replaceLastLetter i x = replaceLastLetter i y := by
    funext c
    by_cases hxi : x c = i.castSucc <;> by_cases hyi : y c = i.castSucc <;>
      grind [replaceLastLetter, hxy (x c), hxy (y c)]
  simp only [endpointFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hreplace]

/-- Encode a restricted-alphabet line by the word using the final letter on its wildcard
coordinates. -/
private def lineEndpoint {k m : ℕ} (l : Combinatorics.Line (Fin k) (Fin m)) :
    Fin m → Fin (k + 1) :=
  fun c ↦
    match l.idxFun c with
    | none => Fin.last k
    | some a => a.castSucc

/-- The endpoint word remembers every fixed letter and every wildcard coordinate of a line. -/
private lemma lineEndpoint_injective {k m : ℕ} :
    Function.Injective (lineEndpoint : Combinatorics.Line (Fin k) (Fin m) →
      (Fin m → Fin (k + 1))) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ hll
  congr
  funext c
  have hc := congrFun hll c
  cases hfc : f c <;> cases hgc : g c <;>
    simp_all [lineEndpoint, Fin.castSucc_ne_last, eq_comm (a := Fin.last k)]

/-- Complete restricted-alphabet parameter lines inject into the intersection of the endpoint
families, giving the required density lower bound. -/
lemma endpointFamily_intersection_dense {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hδ₀ : 0 < δ)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hrestricted : ((restrictedParameterWords k m).dens : ℝ) ≤ 1 / 2)
    (hlines : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    Parameters.θ k δ / 4 ≤
      ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
  classical
  let good := Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
    ∀ a, V (Fin.castSucc ∘ l a) ∈ A
  let endpointEmbedding :
      Combinatorics.Line (Fin k) (Fin m) ↪ (Fin m → Fin (k + 1)) :=
    ⟨lineEndpoint, lineEndpoint_injective⟩
  have hsubset :
      good.map endpointEmbedding ⊆ IsInsensitive.intersection (endpointFamily A V) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hx
    apply IsInsensitive.mem_intersection.mpr
    intro i
    simp only [endpointFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgood :
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A := by
      simpa only [good, Finset.mem_filter, Finset.mem_univ, true_and] using hl
    have heval :
        replaceLastLetter i (lineEndpoint l) = Fin.castSucc ∘ l i := by
      funext c
      cases hc : l.idxFun c with
      | none =>
          simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc]
      | some a =>
          simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc,
            Fin.castSucc_ne_last]
    change V (replaceLastLetter i (lineEndpoint l)) ∈ A
    rw [heval]
    exact hgood i
  have hmono :
      ((good.map endpointEmbedding).dens : ℝ) ≤
        ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsubset
  refine (le_trans ?_ hmono)
  have hgood :
      Parameters.θ k δ / 2 ≤ (good.dens : ℝ) := by
    simpa only [good] using hlines
  have hlinepos :
      0 < (Fintype.card (Combinatorics.Line (Fin k) (Fin m)) : ℝ) := by
    have hgoodpos : 0 < (good.dens : ℝ) :=
      (div_pos (Parameters.θ_pos hk hδ₀) (by norm_num)).trans_le hgood
    have hgne : good.Nonempty := Finset.dens_pos.mp (by exact_mod_cast hgoodpos)
    let : Nonempty (Combinatorics.Line (Fin k) (Fin m)) := ⟨hgne.choose⟩
    exact_mod_cast Fintype.card_pos
  rw [Finset.nnratCast_dens, Finset.card_map]
  rw [Finset.nnratCast_dens] at hgood hrestricted
  have hlinecard :
      (Fintype.card (Combinatorics.Line (Fin k) (Fin m)) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m := by
    rw [Subspace.card_line k m (by omega), Nat.cast_sub]
    · simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    · exact Nat.pow_le_pow_left (Nat.le_succ k) m
  have hwordcard :
      (Fintype.card (Fin m → Fin (k + 1)) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ m := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
  have hrestrictedcard :
      (restrictedParameterWords k m).card = k ^ m := by
    rw [restrictedParameterWords_eq_map, Finset.card_map, Finset.card_univ,
      Fintype.card_pi_const, Fintype.card_fin]
  rw [hlinecard] at hgood hlinepos
  rw [hwordcard] at ⊢
  rw [hrestrictedcard, Nat.cast_pow, hwordcard] at hrestricted
  have hwordpos : 0 < ((k + 1 : ℕ) : ℝ) ^ m := by positivity
  have hhalf :
      ((k + 1 : ℕ) : ℝ) ^ m / 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m := by
    apply (div_le_iff₀ hwordpos).mp at hrestricted
    nlinarith
  rw [le_div_iff₀ hlinepos] at hgood
  rw [le_div_iff₀ hwordpos]
  nlinarith [hhalf, hgood, Parameters.θ_pos hk hδ₀]

/-- In a line-free ambient family, a word lying both in its pullback and in every endpoint family
cannot use the final alphabet letter. -/
lemma pullback_inter_endpointFamily_subset_restricted {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A) :
    pullback V A ∩ IsInsensitive.intersection (endpointFamily A V) ⊆
      restrictedParameterWords k m := by
  intro x hx
  obtain ⟨hxpull, hxinter⟩ := Finset.mem_inter.mp hx
  simp only [restrictedParameterWords, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c hc
  let p : Combinatorics.Line (Fin (k + 1)) (Fin m) := {
    idxFun := fun i ↦ if x i = Fin.last k then none else some (x i)
    proper := ⟨c, if_pos hc⟩
  }
  have hp_last : p (Fin.last k) = x := by
    funext i
    by_cases hi : x i = Fin.last k <;>
      simp only [p, Combinatorics.Line.coe_apply, hi, ↓reduceIte, Option.getD_none,
        Option.getD_some]
  have hp_cast (i : Fin k) : p i.castSucc = replaceLastLetter i x := by
    funext j
    by_cases hj : x j = Fin.last k <;>
      simp only [p, replaceLastLetter, Combinatorics.Line.coe_apply, hj, ↓reduceIte,
        Option.getD_none, Option.getD_some]
  obtain ⟨a, ha⟩ := hfree (Subspace.composeLine V p)
  apply ha
  rw [Subspace.composeLine_apply]
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
  · rw [hp_cast]
    have hi := IsInsensitive.mem_intersection.mp hxinter i
    simpa only [endpointFamily, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · rw [hp_last]
    simpa only [pullback, Finset.mem_filter, Finset.mem_univ, true_and] using hxpull

/-- In a sufficiently large parameter cube, words avoiding the final letter have density at most
`η`. -/
lemma restrictedParameterWords_density_le_eta {k m : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m) :
    ((restrictedParameterWords k m).dens : ℝ) ≤ Parameters.η k δ := by
  rw [restrictedParameterWords_density]
  exact insensitiveIntersectionDimension_spec hk hδ₀ hm_large

/-- Many complete restricted-alphabet lines yield a large insensitive intersection whose part
inside a line-free family is small.  This packages the endpoint construction, its injective
line count, the identification of the intersection, and the geometric-decay estimate. -/
lemma exists_endpoint_insensitive_intersection {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A)
    (hlines : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    ∃ C : Fin k → Finset (Fin m → Fin (k + 1)),
      (∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) ∧
      Parameters.θ k δ / 4 ≤ ((IsInsensitive.intersection C).dens : ℝ) ∧
      ((pullback V A ∩ IsInsensitive.intersection C).dens : ℝ) ≤
        Parameters.η k δ := by
  refine ⟨endpointFamily A V, endpointFamily_isInsensitive A V, ?_, ?_⟩
  · refine endpointFamily_intersection_dense hk hδ₀ A V ?_ hlines
    apply (restrictedParameterWords_density_le_eta hk hδ₀ hm_large).trans
    exact (Parameters.η_le_δ_div_six k δ).trans (by linarith)
  · refine le_trans ?_ <|
      restrictedParameterWords_density_le_eta hk hδ₀ hm_large
    exact_mod_cast Finset.dens_mono <|
      pullback_inter_endpointFamily_subset_restricted A V hfree

/-- Removing an intersection of density at least `θ / 4`, while losing at most `η` of a family
of density `δ - 2η`, gives the two complement estimates used below. -/
lemma density_complement_bounds {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (A C : Finset X) (δ η θ : ℝ)
    (hδ₀ : 0 ≤ δ) (hη₀ : 0 ≤ η) (hA : δ - 2 * η ≤ (A.dens : ℝ))
    (hC : θ / 4 ≤ (C.dens : ℝ))
    (hAC : ((A ∩ C).dens : ℝ) ≤ η)
    (hgain : (δ + 6 * η) * (1 - θ / 4) ≤ δ - 3 * η) :
    (δ + 6 * η) * ((Cᶜ).dens : ℝ) ≤ ((A ∩ Cᶜ).dens : ℝ) ∧
      δ - 3 * η ≤ ((A ∩ Cᶜ).dens : ℝ) := by
  have hsplitA : ((A ∩ C).dens : ℝ) + ((A ∩ Cᶜ).dens : ℝ) = (A.dens : ℝ) := by
    norm_cast
    simpa only [sdiff_eq_inter_compl] using Finset.dens_inter_add_dens_sdiff A C
  have hsplitC : ((Cᶜ).dens : ℝ) + (C.dens : ℝ) = 1 := by
    norm_cast
    simpa only [← compl_eq_univ_sdiff, Finset.dens_univ] using
      Finset.dens_sdiff_add_dens_eq_dens C.subset_univ
  have houtside : δ - 3 * η ≤ ((A ∩ Cᶜ).dens : ℝ) := by
    linarith [hsplitA, hA, hAC]
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ ?_).trans (hgain.trans houtside)
    · linarith [hsplitC, hC]
    · linarith [hδ₀, hη₀]
  · exact houtside

/-- An intersection of insensitive families with a density gain on its complement. -/
lemma exists_large_insensitive_intersection {k : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (m n : ℕ) (hm : 1 ≤ m)
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m)
    (hn : manyLinesBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ))
    (hfree : IsLineFree A)
    (hsmall : ∀ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (Subspace.relativeDensity V A : ℝ) < δ + Parameters.η k δ ^ 2 / 2) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ C : Fin k → Finset (Fin m → Fin (k + 1)),
        (∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) ∧
        (δ + 6 * Parameters.η k δ) *
            ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
          ((pullback V A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) ∧
        δ - 3 * Parameters.η k δ ≤
          ((pullback V A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) := by
  classical
  let : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
    Fintype.ofInjective (fun l ↦ l.idxFun) fun _ _ h ↦ Combinatorics.Line.ext h
  obtain ⟨V, hV⟩ | ⟨V, hV, hlines⟩ :=
    exists_subspace_many_lines hk hDHJ m hm δ hδ₀ hδ₁ n hn A hA
  · exact ((not_lt_of_ge hV) (hsmall V)).elim
  obtain ⟨C, hC, hCdense, hAC⟩ :=
    exists_endpoint_insensitive_intersection hk δ hδ₀ hδ₁ hm_large A V hfree hlines
  refine ⟨V, C, hC, ?_⟩
  apply density_complement_bounds
  · exact hδ₀.le
  · exact (Parameters.η_pos hk hδ₀).le
  · simpa only [Subspace.relativeDensity, pullback] using hV
  · exact hCdense
  · exact hAC
  · exact Parameters.large_intersection_complement_gain hk hδ₀

/-- The part of the complement of an indexed intersection at which membership first fails. -/
def firstFailurePiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Finset X :=
  (C i)ᶜ ∩ Finset.univ.filter fun x ↦ ∀ j, j < i → x ∈ C j

/-- Replace the first failed set by its complement, retain the preceding sets, and make all
subsequent constraints vacuous. -/
def firstFailureFamily {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Fin k → Finset X :=
  fun j ↦ if j < i then C j else if j = i then (C j)ᶜ else Finset.univ

/-- Every member of the first-failure family has the required sensitivity pair. -/
lemma firstFailureFamily_isInsensitive {k : ℕ} {ι : Type*}
    [Fintype (ι → Fin (k + 1))] [DecidableEq (ι → Fin (k + 1))]
    (C : Fin k → Finset (ι → Fin (k + 1)))
    (hC : ∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) (i : Fin k) :
    ∀ j, IsInsensitive j.castSucc (Fin.last k) (firstFailureFamily C i j) := by
  intro j
  dsimp [firstFailureFamily]
  by_cases hij : j < i
  · simp [hij, hC j]
  · by_cases hej : j = i
    · rw [hej]
      simpa using (hC i).compl
    · simp [hij, hej, IsInsensitive]

/-- Intersecting the first-failure family recovers its selected piece. -/
lemma firstFailureFamily_intersection {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) :
    IsInsensitive.intersection (firstFailureFamily C i) = firstFailurePiece C i := by
  ext x
  simp only [IsInsensitive.mem_intersection, firstFailureFamily, firstFailurePiece,
    Finset.mem_inter, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    constructor
    · have hxi := hx i
      simp only [lt_self_iff_false, ↓reduceIte, Finset.mem_compl] at hxi
      exact hxi
    · intro j hij
      simpa only [if_pos hij] using hx j
  · rintro ⟨hnot, hbefore⟩ j
    by_cases hij : j < i
    · simpa only [if_pos hij] using hbefore j hij
    · by_cases hji : j = i
      · subst j
        simpa only [lt_self_iff_false, ↓reduceIte, Finset.mem_compl] using hnot
      · simp only [if_neg hij, if_neg hji, Finset.mem_univ]

/-- The first-failure pieces cover the complement of the original intersection. -/
lemma firstFailurePiece_biUnion {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    Finset.univ.biUnion (firstFailurePiece C) = (IsInsensitive.intersection C)ᶜ := by
  classical
  ext x
  constructor
  · intro hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [firstFailurePiece, Finset.mem_inter, Finset.mem_compl] at hi
    rw [Finset.mem_compl]
    intro hinter
    exact hi.1 (IsInsensitive.mem_intersection.mp hinter i)
  · rw [Finset.mem_compl]
    intro hx
    have hfailed : ∃ i, x ∉ C i := by
      by_contra! h
      exact hx <| IsInsensitive.mem_intersection.mpr h
    let I := Finset.univ.filter fun i : Fin k ↦ x ∉ C i
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := hfailed
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := I.min' hI
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [firstFailurePiece, Finset.mem_inter, Finset.mem_compl]
    constructor
    · exact (Finset.mem_filter.mp (I.min'_mem hI)).2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hij
      by_contra hj
      have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (not_lt_of_ge (I.min'_le j hjI)) hij

/-- A first-failure piece is disjoint from every piece at a later index. -/
lemma firstFailurePiece_disjoint_of_lt {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) {i j : Fin k} (hij : i < j) :
    Disjoint (firstFailurePiece C i : Set X) (firstFailurePiece C j : Set X) := by
  dsimp only [Disjoint]
  intro x hxi hxj
  simp only [firstFailurePiece, coe_inter, coe_compl, coe_filter, mem_univ, true_and,
    Set.subset_inter_iff] at *
  simp only [Set.bot_eq_empty, Set.subset_empty_iff]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  exact (hxi.1 hy) (hxj.2 hy i hij)

/-- Distinct first-failure pieces are pairwise disjoint. -/
lemma firstFailurePiece_pairwiseDisjoint {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint fun i ↦ (firstFailurePiece C i : Set X) := by
  intro i _ j _ hij
  obtain hij | hji := lt_or_gt_of_ne hij
  · exact firstFailurePiece_disjoint_of_lt C hij
  · exact (firstFailurePiece_disjoint_of_lt C hji).symm

/-- The first-failure partition converts the densities of its pieces, and of their intersections
with `A`, into sums. -/
lemma firstFailurePiece_density_sums {k : ℕ}
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X) :
    (∑ i, ((firstFailurePiece C i).dens : ℝ)) =
        (((IsInsensitive.intersection C)ᶜ).dens : ℝ) ∧
      (∑ i, ((A ∩ firstFailurePiece C i).dens : ℝ)) =
        ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) := by
  constructor
  · have h := Finset.dens_biUnion (s := Finset.univ) (t := firstFailurePiece C) <|
      Finset.pairwiseDisjoint_coe.mp <| by
        simpa only [Finset.coe_univ] using firstFailurePiece_pairwiseDisjoint C
    rw [firstFailurePiece_biUnion] at h
    rw [← NNRat.cast_sum]
    exact congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) h.symm
  · have hpairwise :
        (Set.univ : Set (Fin k)).PairwiseDisjoint fun i ↦
          (A ∩ firstFailurePiece C i : Set X) :=
      (firstFailurePiece_pairwiseDisjoint C).mono_on fun _ _ ↦
        Set.inter_subset_right
    have h := Finset.dens_biUnion (s := Finset.univ)
      (t := fun i ↦ A ∩ firstFailurePiece C i) <|
        Finset.pairwiseDisjoint_coe.mp <| by
          simpa only [Finset.coe_univ, Finset.coe_inter] using hpairwise
    rw [← Finset.inter_biUnion, firstFailurePiece_biUnion] at h
    rw [← NNRat.cast_sum]
    exact congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) h.symm

/-- The quantitative hypotheses and the first-failure density sums force one piece to be both
large and relatively dense in `A`. -/
lemma exists_dense_firstFailurePiece_of_density_sums {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X)
    (hweighted : (δ + 6 * Parameters.η k δ) *
        ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hlarge : δ - 3 * Parameters.η k δ ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hsumPieces : (∑ i, ((firstFailurePiece C i).dens : ℝ)) =
      (((IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hsumIntersections : (∑ i, ((A ∩ firstFailurePiece C i).dens : ℝ)) =
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)) :
    ∃ i : Fin k,
      Parameters.γ k δ ≤ ((firstFailurePiece C i).dens : ℝ) ∧
      (δ + Parameters.γ k δ) * ((firstFailurePiece C i).dens : ℝ) ≤
        ((A ∩ firstFailurePiece C i).dens : ℝ) := by
  by_contra! h
  let g := Parameters.γ k δ
  let e := Parameters.η k δ
  let c := (((IsInsensitive.intersection C)ᶜ).dens : ℝ)
  let a := ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)
  let : Nonempty (Fin k) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_two hk⟩⟩
  have hg₀ : 0 < g := Parameters.γ_pos hk hδ₀
  have he₀ : 0 < e := Parameters.η_pos hk hδ₀
  have hsum_lt :
      ∑ i, ((A ∩ firstFailurePiece C i).dens : ℝ) <
        ∑ i, ((δ + g) * ((firstFailurePiece C i).dens : ℝ) + g) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    by_cases hi : g ≤ ((firstFailurePiece C i).dens : ℝ)
    · linarith [h i (by simpa only [g] using hi)]
    · have hinter :
          ((A ∩ firstFailurePiece C i).dens : ℝ) ≤ ((firstFailurePiece C i).dens : ℝ) := by
        exact_mod_cast Finset.dens_le_dens Finset.inter_subset_right
      have hcoefficient : 0 ≤ δ + g := by linarith
      nlinarith [mul_nonneg hcoefficient
        (by positivity : 0 ≤ ((firstFailurePiece C i).dens : ℝ))]
  have hupper : a < (δ + g) * c + (k : ℝ) * g := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_lt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_lt
    rwa [hsumPieces, hsumIntersections] at hsum_lt
  have hac : a ≤ c := by
    dsimp only [a, c]
    exact_mod_cast Finset.dens_le_dens Finset.inter_subset_right
  have hc : δ / 2 ≤ c := by
    dsimp only [a, c] at hlarge hac
    linarith [Parameters.η_le_δ_div_six k δ]
  have hcoef : 3 * e ≤ 6 * e - g := by
    dsimp only [e, g]
    linarith [Parameters.γ_le_three_mul_η k δ]
  have hleft :
      3 * e * (δ / 2) ≤ (6 * e - g) * c :=
    mul_le_mul hcoef hc (by positivity) (by linarith)
  have hk_real : 0 < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hk
  have hright : (k : ℝ) * g ≤ δ * e ^ 2 := by
    have hdiv : g ≤ δ * e ^ 2 / (k : ℝ) := by
      dsimp only [g, e]
      unfold Parameters.γ
      exact min_le_left _ _
    simpa only [mul_comm] using (le_div_iff₀ hk_real).mp hdiv
  have hstrict : δ * e ^ 2 < 3 * e * (δ / 2) := by
    dsimp only [e]
    nlinarith [Parameters.η_le_δ_div_six k δ]
  have hgap : (6 * e - g) * c < (k : ℝ) * g := by
    dsimp only [a, c, e, g] at hweighted hupper
    nlinarith
  exact (not_lt_of_ge hleft) (hgap.trans_le hright |>.trans hstrict)

/-- The first-failure partition and its quantitative weighted averaging.

The complement of `intersection C` is partitioned by `firstFailurePiece C i`.  The two global
density estimates ensure that one piece is both large enough and has the required relative
`A`-density. -/
lemma exists_dense_firstFailurePiece {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X)
    (hweighted : (δ + 6 * Parameters.η k δ) *
        ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hlarge : δ - 3 * Parameters.η k δ ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)) :
    ∃ i : Fin k,
      Parameters.γ k δ ≤ ((firstFailurePiece C i).dens : ℝ) ∧
      (δ + Parameters.γ k δ) * ((firstFailurePiece C i).dens : ℝ) ≤
        ((A ∩ firstFailurePiece C i).dens : ℝ) := by
  obtain ⟨hsumPieces, hsumIntersections⟩ :=
    firstFailurePiece_density_sums A C
  exact exists_dense_firstFailurePiece_of_density_sums hk hδ₀ hδ₁ A C hweighted
    hlarge hsumPieces hsumIntersections

/-- The Boolean reconstruction of a first-failure piece as an insensitive intersection.

Complement closure preserves the sensitivity pair at the failure index, while the universal
sets after that index impose no constraints. -/
lemma firstFailureFamily_facts {k : ℕ} {ι : Type*}
    [Fintype (ι → Fin (k + 1))] [DecidableEq (ι → Fin (k + 1))]
    (C : Fin k → Finset (ι → Fin (k + 1)))
    (hC : ∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) (i : Fin k) :
    (∀ j, IsInsensitive j.castSucc (Fin.last k) (firstFailureFamily C i j)) ∧
      IsInsensitive.intersection (firstFailureFamily C i) = firstFailurePiece C i ∧
      Finset.univ.biUnion (firstFailurePiece C) = (IsInsensitive.intersection C)ᶜ ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint fun j ↦
        (firstFailurePiece C j : Set (ι → Fin (k + 1))) :=
  ⟨firstFailureFamily_isInsensitive C hC i,
    firstFailureFamily_intersection C i, firstFailurePiece_biUnion C,
    firstFailurePiece_pairwiseDisjoint C⟩

/-- Correlation with a positive-density intersection of insensitive families. -/
lemma exists_structured_correlation {k : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (m n : ℕ) (hm : 1 ≤ m)
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m)
    (hn : manyLinesBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ))
    (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ D : Fin k → Finset (Fin m → Fin (k + 1)),
        (∀ i, IsInsensitive i.castSucc (Fin.last k) (D i)) ∧
        Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ) ∧
        (δ + Parameters.γ k δ) * ((IsInsensitive.intersection D).dens : ℝ) ≤
          ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ) := by
  classical
  by_cases hlarge : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)
  · obtain ⟨V, hV⟩ := hlarge
    let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let : DecidableEq (Fin m → Fin (k + 1)) := Classical.decEq _
    let D := fun _ : Fin k ↦ (Finset.univ : Finset (Fin m → Fin (k + 1)))
    have hD : IsInsensitive.intersection D = Finset.univ := by
      simpa only [IsInsensitive.intersection, D] using
        (Finset.inf_const (s := (Finset.univ : Finset (Fin k))) Finset.univ_nonempty
          (Finset.univ : Finset (Fin m → Fin (k + 1))))
    refine ⟨V, D, ?_, ?_, ?_⟩
    · intro i x y _
      simp only [D, Finset.mem_univ]
    · rw [hD]
      norm_num
      nlinarith [Parameters.η_le_δ_div_six k δ,
        Parameters.γ_le_η_sq_div_two k δ, Parameters.η_pos hk hδ₀,
        sq_nonneg (1 - Parameters.η k δ)]
    · rw [hD]
      norm_num
      change δ + Parameters.γ k δ ≤ (Subspace.relativeDensity V A : ℝ)
      linarith [Parameters.γ_le_η_sq_div_two k δ]
  · have hsmall : ∀ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
        (Subspace.relativeDensity V A : ℝ) < δ + Parameters.η k δ ^ 2 / 2 := by
      intro V
      exact lt_of_not_ge fun hV ↦ hlarge ⟨V, hV⟩
    obtain ⟨V, C, hC, hweighted, houtside⟩ :=
      exists_large_insensitive_intersection hk hDHJ m n hm δ hδ₀ hδ₁ hm_large hn A hA
        hfree hsmall
    obtain ⟨i, hidense, hicorrelation⟩ :=
      exists_dense_firstFailurePiece hk hδ₀ hδ₁ (pullback V A) C hweighted
        houtside
    obtain ⟨hD, hintersection, _, _⟩ := firstFailureFamily_facts C hC i
    refine ⟨V, firstFailureFamily C i, hD, ?_, ?_⟩
    · rw [hintersection]
      exact hidense
    · rw [hintersection]
      exact hicorrelation

end DensityHalesJewett

end

section

/- From DensityHalesJewett.DensityIncrement by Gabriel Dahia. -/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- An ambient dimension supports all working dimensions needed by the density-increment
dichotomy. -/
def IncrementBoundSufficient (k d : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ (_ : 2 ≤ k), HasDensityHJ k → 1 ≤ d → 0 < δ → δ ≤ 1 →
    ∃ m, 1 ≤ m ∧
      insensitiveIntersectionDimension k δ ≤ m ∧
      manyLinesBound k m δ ≤ n ∧
      IsInsensitive.intersectionTilingBound k k d
        (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m

/-- Sufficient ambient dimensions for the density-increment dichotomy occur eventually. -/
lemma exists_eventually_incrementBoundSufficient (k d : ℕ) (δ : ℝ) :
    ∃ N, ∀ n ≥ N, IncrementBoundSufficient k d δ n := by
  let m := max (max 1 (insensitiveIntersectionDimension k δ))
    (IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))))
  refine ⟨manyLinesBound k m δ, ?_⟩
  intro n hn _ _ _ _ _
  refine ⟨m, ?_, ?_, hn, ?_⟩ <;>
    dsimp only [m] <;> omega

/-- A sufficient ambient dimension for the density-increment dichotomy. -/
noncomputable def incrementBound (k d : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_eventually_incrementBoundSufficient k d δ)

/-- Select one working dimension supporting both structured correlation and the final tiling
argument.

The bound simultaneously leaves enough ambient coordinates for the many-lines construction and
makes the resulting parameter cube large enough for the insensitive-intersection construction and
for tiling that intersection by `d`-subspaces. -/
lemma incrementBound_spec {k d : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {n : ℕ} (hn : incrementBound k d δ ≤ n) :
    ∃ m, 1 ≤ m ∧
      insensitiveIntersectionDimension k δ ≤ m ∧
      manyLinesBound k m δ ≤ n ∧
      IsInsensitive.intersectionTilingBound k k d
        (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m := by
  classical
  unfold incrementBound at hn
  exact Nat.find_spec (exists_eventually_incrementBoundSufficient k d δ) n hn
    hk hDHJ hd hδ₀ hδ₁

/-- The insensitive-intersection tiling theorem supplies a nonempty finite family of disjoint
`d`-subspaces with small uncovered part. -/
lemma exists_finite_structured_tiling {k d m : ℕ}
    (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_tiling : IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (D : Fin k → Finset (Fin m → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ)) :
    ∃ 𝒱 : Finset (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)),
      𝒱.Nonempty ∧
      (∀ W ∈ 𝒱, Subspace.IsContained W (IsInsensitive.intersection D)) ∧
      ((𝒱 : Set (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m))).PairwiseDisjoint fun W ↦
        (Subspace.range W : Set (Fin m → Fin (k + 1)))) ∧
      ((IsInsensitive.uncovered (η := Fin d)
        (IsInsensitive.intersection D) (𝒱 : Set _)).dens : ℝ) <
        Parameters.γ k δ ^ 2 / 2 := by
  classical
  let β := Parameters.γ k δ ^ 2 / (4 * (k : ℝ))
  have hγ₀ := Parameters.γ_pos hk hδ₀
  have hγ₁ : Parameters.γ k δ ≤ 1 := by
    linarith [Parameters.γ_le_three_mul_η k δ, Parameters.η_le_δ_div_six k δ]
  have hβ₀ : 0 < β := by positivity
  have hβ_simplify :
      2 * (k : ℝ) * β = Parameters.γ k δ ^ 2 / 2 := by
    dsimp only [β]
    field_simp
    ring
  have hDβ :
      2 * (k : ℝ) * β ≤ ((IsInsensitive.intersection D).dens : ℝ) := by
    rw [hβ_simplify]
    nlinarith
  obtain ⟨𝒱, h𝒱finite, hcontained, hpairwise, huncovered⟩ :=
    IsInsensitive.exists_disjoint_subspaces_iInter (k := k) k d m hDHJ (by omega) le_rfl hd
      β hβ₀ hm_tiling D (by
        simpa only [Fin.castLE_rfl, id_eq] using hD) hDβ
  have h𝒱nonempty : 𝒱.Nonempty := by
    by_contra h𝒱
    rw [Set.not_nonempty_iff_eq_empty.mp h𝒱] at huncovered
    have hempty :
        IsInsensitive.uncovered (η := Fin d)
          (IsInsensitive.intersection D) (∅ : Set _) =
            IsInsensitive.intersection D := by
      ext x
      simp [IsInsensitive.uncovered]
    rw [hempty, hβ_simplify] at huncovered
    nlinarith
  refine ⟨h𝒱finite.toFinset, h𝒱finite.toFinset_nonempty.mpr h𝒱nonempty, ?_, ?_, ?_⟩
  · intro W hW
    exact hcontained W (h𝒱finite.mem_toFinset.mp hW)
  · simpa only [h𝒱finite.coe_toFinset] using hpairwise
  · simpa only [h𝒱finite.coe_toFinset, hβ_simplify] using huncovered

/-- The structured correlation and the small uncovered part give an aggregate density gain over
the disjoint tile family. -/
lemma structured_tiling_density_sum {k d m n : ℕ}
    (hk : 2 ≤ k) {δ : ℝ} (hδ₀ : 0 < δ)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (D : Fin k → Finset (Fin m → Fin (k + 1)))
    (hDdense : Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ))
    (𝒱 : Finset (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)))
    (hcontained : ∀ W ∈ 𝒱, Subspace.IsContained W (IsInsensitive.intersection D))
    (hpairwise :
      ((𝒱 : Set (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m))).PairwiseDisjoint fun W ↦
      (Subspace.range W : Set (Fin m → Fin (k + 1)))))
    (huncovered :
      ((IsInsensitive.uncovered (η := Fin d)
        (IsInsensitive.intersection D) (𝒱 : Set _)).dens : ℝ) <
        Parameters.γ k δ ^ 2 / 2) :
    (δ + Parameters.γ k δ / 2) *
        ∑ W ∈ 𝒱, ((Subspace.range W).dens : ℝ) ≤
      ∑ W ∈ 𝒱, ((pullback V A ∩ Subspace.range W).dens : ℝ) := by
  classical
  let C := IsInsensitive.intersection D
  let P := pullback V A
  let T := 𝒱.biUnion Subspace.range
  have hTsub : T ⊆ C := by
    intro x hx
    simp only [T, Finset.mem_biUnion] at hx
    obtain ⟨W, hW, hxW⟩ := hx
    obtain ⟨z, rfl⟩ := Subspace.mem_range.mp hxW
    exact hcontained W hW z
  have hpairwise_fin :
      Set.PairwiseDisjoint
        (𝒱 : Set (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)))
        Subspace.range := by
    intro W hW W' hW' hne
    apply Finset.disjoint_left.mpr
    intro x hxW hxW'
    exact Set.disjoint_left.mp (hpairwise hW hW' hne) hxW hxW'
  have hsumT :
      ∑ W ∈ 𝒱, ((Subspace.range W).dens : ℝ) = (T.dens : ℝ) := by
    exact_mod_cast (Finset.dens_biUnion hpairwise_fin).symm
  have hpairwise_inter :
      Set.PairwiseDisjoint
        (𝒱 : Set (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)))
        (fun W ↦ P ∩ Subspace.range W) := by
    intro W hW W' hW' hne
    exact (hpairwise_fin hW hW' hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hinterT :
      𝒱.biUnion (fun W ↦ P ∩ Subspace.range W) = P ∩ T := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, T]
    aesop
  have hsumPT :
      ∑ W ∈ 𝒱, ((P ∩ Subspace.range W).dens : ℝ) = ((P ∩ T).dens : ℝ) := by
    rw [← hinterT]
    exact_mod_cast (Finset.dens_biUnion hpairwise_inter).symm
  have huncovered_eq : IsInsensitive.uncovered (η := Fin d) C (𝒱 : Set _) = C \ T := by
    ext x
    simp [IsInsensitive.uncovered, T]
  have hPT_eq : (P ∩ C) ∩ T = P ∩ T := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hTsub]
  have hremainder_real :
      (((P ∩ C) \ T).dens : ℝ) ≤ ((C \ T).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens
      (Finset.sdiff_subset_sdiff Finset.inter_subset_right (subset_refl T))
  have hdecomp :
      ((P ∩ T).dens : ℝ) + (((P ∩ C) \ T).dens : ℝ) =
        ((P ∩ C).dens : ℝ) := by
    norm_cast
    simpa only [hPT_eq] using Finset.dens_inter_add_dens_sdiff (P ∩ C) T
  have hTdens : (T.dens : ℝ) ≤ (C.dens : ℝ) := by exact_mod_cast Finset.dens_le_dens hTsub
  have hγ₀ := Parameters.γ_pos hk hδ₀
  have hcoefficient : 0 ≤ δ + Parameters.γ k δ / 2 := by linarith
  rw [hsumT, hsumPT]
  apply (mul_le_mul_of_nonneg_left hTdens hcoefficient).trans
  rw [huncovered_eq] at huncovered
  dsimp only [C, P] at hDdense hcorrelation huncovered hdecomp hremainder_real hTdens ⊢
  nlinarith

/-- Intersecting a family with a subspace range factors its ambient density into relative density
and range density. -/
lemma Subspace.dens_inter_range_eq_relativeDensity_mul_range
    {η α ι : Type*} [Fintype (η → α)] [Fintype (ι → α)]
    [DecidableEq (ι → α)]
    (W : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) :
    ((A ∩ range W).dens : ℝ) =
      (relativeDensity W A : ℝ) * ((range W).dens : ℝ) := by
  classical
  let B := Finset.univ.filter fun x : η → α ↦ W x ∈ A
  have hAB : A ∩ range W = B.image W := by
    ext w
    simp only [B, range, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    grind
  rw [hAB]
  simp only [Finset.nnratCast_dens, relativeDensity, range, B]
  rw [Finset.card_image_iff.mpr (Subspace.injective W).injOn,
    Finset.card_image_iff.mpr (Subspace.injective W).injOn]
  by_cases h : Fintype.card (η → α) = 0
  · let : IsEmpty (η → α) := Fintype.card_eq_zero_iff.mp h
    have hB : (Finset.univ.filter fun x : η → α ↦ W x ∈ A) = ∅ :=
      Subsingleton.elim _ _
    rw [hB]
    simp
  · field_simp
    simp only [Finset.card_univ]

/-- Finite weighted averaging selects a tile whose pullback density realizes the aggregate
gain. -/
lemma exists_dense_tile_of_density_sum {k d m n : ℕ}
    {δ : ℝ} (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (𝒱 : Finset (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)))
    (h𝒱 : 𝒱.Nonempty)
    (hsum : (δ + Parameters.γ k δ / 2) *
        ∑ W ∈ 𝒱, ((Subspace.range W).dens : ℝ) ≤
      ∑ W ∈ 𝒱, ((pullback V A ∩ Subspace.range W).dens : ℝ)) :
    ∃ W ∈ 𝒱,
      δ + Parameters.γ k δ / 2 ≤
        (Subspace.relativeDensity W (pullback V A) : ℝ) := by
  by_contra! h
  apply (not_lt_of_ge hsum)
  calc
    (∑ W ∈ 𝒱, ((pullback V A ∩ Subspace.range W).dens : ℝ)) <
        ∑ W ∈ 𝒱, (δ + Parameters.γ k δ / 2) *
          ((Subspace.range W).dens : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty h𝒱
      intro W hW
      rw [Subspace.dens_inter_range_eq_relativeDensity_mul_range]
      apply mul_lt_mul_of_pos_right (h W hW)
      exact_mod_cast Finset.dens_pos.mpr
        ⟨W (fun _ ↦ 0), Subspace.mem_range.mpr ⟨fun _ ↦ 0, rfl⟩⟩
    _ = (δ + Parameters.γ k δ / 2) *
        ∑ W ∈ 𝒱, ((Subspace.range W).dens : ℝ) := by
      rw [Finset.mul_sum]

/-- Relative density in a composite subspace is relative density in the inner subspace of the
outer pullback. -/
lemma Subspace.relativeDensity_compose {α η ζ ι : Type*}
    [Fintype (η → α)] [Fintype (ζ → α)] [DecidableEq (η → α)]
    [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace ζ α η)
    (A : Finset (ι → α)) :
    (relativeDensity (compose V W) A : ℝ) =
      (relativeDensity W (pullback V A) : ℝ) := by
  simp only [relativeDensity, pullback, Finset.mem_filter, Finset.mem_univ, true_and,
    compose_apply]

/-- Tile a structured insensitive intersection and extract a dense tile.

Apply `IsInsensitive.exists_disjoint_subspaces_iInter` with error
`γ² / (4k)`.  Pairwise disjointness turns the densities on the tile ranges into finite sums, and
the uncovered-density estimate preserves half of the correlation gain.  Finite averaging then
selects one `d`-tile of relative `A`-density at least `δ + γ/2`; composing that tile with `V`
gives the required ambient subspace. -/
lemma exists_density_increment_subspace_of_structured_correlation {k d m n : ℕ}
    (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_tiling : IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (D : Fin k → Finset (Fin m → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      δ + Parameters.γ k δ / 2 ≤ (Subspace.relativeDensity W A : ℝ) := by
  obtain ⟨𝒱, h𝒱, hcontained, hpairwise, huncovered⟩ :=
    exists_finite_structured_tiling hk hDHJ hd hδ₀ hδ₁ hm_tiling D hD hDdense
  obtain ⟨W, _, hW⟩ :=
    exists_dense_tile_of_density_sum A V 𝒱 h𝒱 <|
      structured_tiling_density_sum hk hδ₀ A V D hDdense hcorrelation 𝒱
        hcontained hpairwise huncovered
  refine ⟨Subspace.compose V W, ?_⟩
  rwa [Subspace.relativeDensity_compose]

/-- A dense word family either contains a line or has increased density on a prescribed-dimensional
subspace. -/
lemma density_increment {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (n : ℕ) (hn : incrementBound k d δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
        δ + Parameters.γ k δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  classical
  by_cases hfree : IsLineFree A
  · obtain ⟨m, hm, hm_large, hmn, hm_tiling⟩ :=
      incrementBound_spec hk hDHJ hd hδ₀ hδ₁ hn
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let : Nonempty (Combinatorics.Line (Fin k) (Fin m)) :=
      ⟨Combinatorics.Line.diagonal (Fin k) (Fin m)⟩
    obtain ⟨V, D, hD, hDdense, hcorrelation⟩ :=
      exists_structured_correlation hk hDHJ m n hm δ hδ₀ hδ₁ hm_large hmn A hA hfree
    exact Or.inr <|
      exists_density_increment_subspace_of_structured_correlation hk hDHJ hd hδ₀ hδ₁ hm_tiling
        A V D hD hDdense hcorrelation
  · rw [IsLineFree] at hfree
    push Not at hfree
    left
    exact hfree

end DensityHalesJewett

end

section

/- From DensityHalesJewett.Main by Gabriel Dahia. -/

open Finset
open Combinatorics

namespace DensityHalesJewett

/-- Identify a binary word with the coordinates on which it equals `1`. -/
def binarySupport {ι : Type*} [Fintype ι] (w : ι → Fin 2) : Finset ι :=
  Finset.univ.filter fun i ↦ w i = 1

/-- Two binary words are the ordered points of a combinatorial line exactly when their supports
are strictly comparable. -/
lemma binary_line_iff_ssubset {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    (∃ l : Combinatorics.Line (Fin 2) ι, l 0 = x ∧ l 1 = y) ↔
      binarySupport x ⊂ binarySupport y := by
  have hmem : ∀ (w : ι → Fin 2) (j : ι), j ∈ binarySupport w ↔ w j = 1 := by simp [binarySupport]
  constructor
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨i, hi⟩ := l.proper
    refine (ssubset_iff_of_subset ?_).2 ⟨i, by simp [hmem, hi], by simp [hmem, hi]⟩
    intro j hj
    cases hj' : l.idxFun j <;> simp_all
  · intro h
    obtain ⟨i, hiy, hix⟩ := exists_of_ssubset h
    have hsub : ∀ j, x j = 1 → y j = 1 := by
      intro j hj
      exact (hmem y j).1 (h.1 ((hmem x j).2 hj))
    refine ⟨⟨fun j ↦ if x j = y j then some (x j) else none, i, by grind⟩, ?_, ?_⟩ <;>
      funext j <;> grind [Combinatorics.Line.coe_apply]

/-- Binary support faithfully records a binary word. -/
lemma binarySupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (binarySupport : (ι → Fin 2) → Finset ι) := by
  intro x y hxy
  funext i
  apply Fin.ext
  have hi : x i = 1 ↔ y i = 1 := by
    simpa only [binarySupport, mem_filter, mem_univ, true_and] using Finset.ext_iff.mp hxy i
  grind

/-- A squared elementary upper bound for the normalized central binomial coefficient. -/
lemma centralBinom_ratio_sq_mul_le (m : ℕ) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 * (3 * m + 1) ≤ 1 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
      have hrec : ((m + 1 : ℕ) : ℝ) * Nat.centralBinom (m + 1) =
          2 * (2 * m + 1) * Nat.centralBinom m := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hratio : (Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1) =
          ((Nat.centralBinom m : ℝ) / 4 ^ m) *
            ((2 * m + 1 : ℝ) / (2 * (m + 1))) := by
        rw [pow_succ]
        field_simp
        push_cast at hrec ⊢
        linear_combination 2 * hrec
      rw [hratio, mul_pow, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ih
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos (by positivity))).mpr
      push_cast
      ring_nf
      nlinarith

/-- The middle binomial coefficient is at most the reciprocal square-root proportion of the
Boolean cube. -/
lemma centralBinom_ratio_le_inv_sqrt (m : ℕ) :
    (Nat.centralBinom m : ℝ) / 4 ^ m ≤ (√(3 * m + 1))⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [one_pow] using centralBinom_ratio_sq_mul_le m

/-- The two normalizations of the binomial denominator, one per half-dimension and one per
dimension, agree. -/
private lemma two_pow_two_mul (m : ℕ) : (2 : ℝ) ^ (2 * m) = 4 ^ m := by
  rw [pow_mul]
  norm_num

/-- Reduce the normalized middle binomial coefficient in any dimension to the central coefficient
in half that dimension. -/
lemma middleBinomial_ratio_le_central (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤
      (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst n
    have hdiv : 2 * m / 2 = m := by grind
    rw [hdiv, Nat.centralBinom, two_pow_two_mul]
  · subst n
    have hdiv : (2 * m + 1) / 2 = m := by grind
    rw [hdiv, Nat.centralBinom]
    cases m with
    | zero => norm_num
    | succ m =>
      have hchoose : (2 * (m + 1) + 1).choose (m + 1) ≤
          2 * Nat.centralBinom (m + 1) := by
        rw [Nat.choose_succ_left (2 * (m + 1)) (m + 1) (by grind)]
        simpa only [Nat.add_sub_cancel, two_mul] using
          add_le_add (Nat.choose_le_centralBinom m (m + 1))
            (Nat.choose_le_centralBinom (m + 1) (m + 1))
      rw [pow_succ, two_pow_two_mul, mul_comm (4 ^ (m + 1) : ℝ) 2]
      apply le_trans (b := (2 * Nat.centralBinom (m + 1) : ℝ) /
        (2 * 4 ^ (m + 1)))
      · exact (div_le_div_iff_of_pos_right
          (by positivity : (0 : ℝ) < 2 * 4 ^ (m + 1))).mpr <| by
            exact_mod_cast hchoose
      · field_simp
        rfl

/-- Eventually the middle layer occupies less than any prescribed positive proportion of the
Boolean cube. -/
lemma exists_middleBinomial_lt (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → (n.choose (n / 2) : ℝ) < δ * 2 ^ n := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ (√(3 * (m : ℝ) + 1))⁻¹)
      Filter.atTop (nhds 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply Real.tendsto_sqrt_atTop.comp
    simpa only [add_comm] using
      tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ))
          Filter.atTop Filter.atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const hδ)
  refine ⟨2 * M, ?_⟩
  intro n hn
  have hMn : M ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by grind)
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
  apply (middleBinomial_ratio_le_central n).trans_lt
  apply (centralBinom_ratio_le_inv_sqrt (n / 2)).trans_lt
  exact hM (n / 2) hMn

/-- Density Hales--Jewett for the binary alphabet. -/
lemma dhj_two : HasDensityHJ 2 := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_middleBinomial_lt δ hδ
  refine ⟨N, ?_⟩
  intro n hn A hA
  by_contra hline
  let B := A.image binarySupport
  have hB : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))) := by
    intro s hs t ht hst hsub
    change s ∈ B at hs
    change t ∈ B at ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    apply hline
    obtain ⟨l, hlx, hly⟩ := (binary_line_iff_ssubset x y).2 <|
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, hst⟩
    refine ⟨l, ?_⟩
    intro a
    obtain rfl | ⟨i, rfl⟩ := a.eq_zero_or_eq_succ
    · rw [hlx]
      exact hx
    · simp only [Fin.eq_zero i]
      change l 1 ∈ A
      rwa [hly]
  have hcard : #A ≤ n.choose (n / 2) := by
    rw [← Finset.card_image_of_injective A binarySupport_injective]
    simpa only [B, Fintype.card_fin] using hB.sperner
  exact (not_lt_of_ge (hA.trans <| by exact_mod_cast hcard)) (hN n hn)

/-- A positive uniform increment eventually raises the density floor above one. -/
lemma exists_density_increment_steps {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 1 < δ + (R : ℝ) * (Parameters.γ k δ / 2) := by
  refine ⟨⌈2 / (Parameters.γ k δ)⌉₊ + 1, ?_⟩
  refine lt_trans (?_) (lt_add_of_pos_left _ hδ)
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ zero_lt_two).2
  simp only [one_mul]
  apply (div_lt_iff₀ (Parameters.γ_pos hk hδ)).1
  apply lt_of_le_of_lt (Nat.ceil_le.mp le_rfl) (by grind)

/-- Choose the dimensions for a finite density-increment iteration backwards.

The last parameter cube has dimension one.  At stage `j`, the preceding dimension is large enough
to apply `density_increment` with density floor `δ + j * (γ k δ / 2)` and target dimension
`d (j + 1)`. -/
lemma exists_density_increment_schedule (k R : ℕ) (δ : ℝ) :
    ∃ d : ℕ → ℕ,
      d R = 1 ∧
      (∀ j, j ≤ R → 1 ≤ d j) ∧
      ∀ j, j < R →
        incrementBound k (d (j + 1)) (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j := by
  let γ := Parameters.γ k δ
  let d_aux : ℕ → ℕ :=
    Nat.rec 1 (fun t d_t => max 1 (incrementBound k d_t (δ + ((R - (t + 1) : ℕ) : ℝ) * (γ / 2))))
  let d : ℕ → ℕ := fun j => d_aux (R - j)
  have h_aux_succ (t : ℕ) : d_aux (t + 1) =
      max 1 (incrementBound k (d_aux t) (δ + ((R - (t + 1) : ℕ) : ℝ) * (γ / 2))) := rfl
  have h_aux_one (t : ℕ) : 1 ≤ d_aux t := by
    induction t with
    | zero => simp [d_aux]
    | succ t ih => rw [h_aux_succ t]; exact le_max_left _ _
  have h_d_R : d R = 1 := by
    dsimp [d, d_aux]
    simp
  have h_d_one (j : ℕ) (hj : j ≤ R) : 1 ≤ d j := by
    dsimp [d]
    exact h_aux_one (R - j)
  have h_d_step (j : ℕ) (hj : j < R) :
      incrementBound k (d (j + 1)) (δ + (j : ℝ) * (γ / 2)) ≤ d j := by
    have h_sub : R - j = (R - (j + 1)) + 1 := by omega
    have h_index : (R - ((R - (j + 1) : ℕ) + 1) : ℕ) = j := by omega
    dsimp [d]
    rw [h_sub, h_aux_succ (R - (j + 1)), h_index]
    exact le_max_right _ _
  exact ⟨d, h_d_R, h_d_one, h_d_step⟩

/-- Split the first `m` coordinates from the remaining coordinates of `Fin n`. -/
def prefixCoordinateEquiv {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

/-- Assemble a word from its first `m` coordinates and a fixed remaining suffix. -/
def prefixCoordinateWord {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (x : Fin m → α) (y : Fin (n - m) → α) : Fin n → α :=
  Sum.elim x y ∘ (prefixCoordinateEquiv hmn).symm

/-- The coordinate subspace obtained by fixing every coordinate after the first `m`. -/
def prefixCoordinateSubspace {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) : Combinatorics.Subspace (Fin m) α (Fin n) where
  idxFun i := ((prefixCoordinateEquiv hmn).symm i).elim Sum.inr (Sum.inl ∘ y)
  proper e := by
    refine ⟨prefixCoordinateEquiv hmn (Sum.inl e), ?_⟩
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]

@[simp]
lemma prefixCoordinateSubspace_apply {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) (x : Fin m → α) :
    prefixCoordinateSubspace hmn y x = prefixCoordinateWord hmn x y := by
  funext i
  change (((prefixCoordinateEquiv hmn).symm i).elim Sum.inr (Sum.inl ∘ y)).elim id x =
    Sum.elim x y ((prefixCoordinateEquiv hmn).symm i)
  cases (prefixCoordinateEquiv hmn).symm i <;> rfl

/-- Some fixed suffix leaves a first-coordinate fiber at least as dense as the ambient family. -/
lemma exists_dense_prefixCoordinateWord {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ y : Fin (n - m) → Fin (k + 1),
      (A.dens : ℝ) ≤
        ((Finset.univ.filter fun x : Fin m → Fin (k + 1) ↦
          prefixCoordinateWord hmn x y ∈ A).dens : ℝ) := by
  let eCoord := (Equiv.sumComm (Fin (n - m)) (Fin m)).trans (prefixCoordinateEquiv hmn)
  let eWord := eCoord.arrowCongr (Equiv.refl (Fin (k + 1)))
  let A' := A.map eWord.symm.toEmbedding
  have hA' : (A'.dens : ℝ) = (A.dens : ℝ) := by
    simp only [A', Finset.dens_map_equiv]
  have havg :
      (A.dens : ℝ) ≤ Finset.expect Finset.univ (fun y : Fin (n - m) → Fin (k + 1) ↦
        ((fiber A' y).dens : ℝ)) := by
    rw [average_density_fiber, hA']
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty havg
  refine ⟨y, ?_⟩
  have hword (x : Fin m → Fin (k + 1)) :
      eWord (Sum.elim y x) = prefixCoordinateWord hmn x y := by
    funext i
    cases h : (prefixCoordinateEquiv hmn).symm i <;>
      simp [eWord, eCoord, prefixCoordinateWord, Equiv.arrowCongr, Sum.elim, h,
        Function.comp_apply]
  have hfiber : fiber A' y = Finset.univ.filter fun x : Fin m → Fin (k + 1) ↦
      prefixCoordinateWord hmn x y ∈ A := by
    ext x
    simp only [mem_fiber, Finset.mem_filter, Finset.mem_univ, true_and, A',
      Finset.mem_map_equiv, Equiv.symm_symm]
    rw [hword]
  rwa [← hfiber]

/-- A coordinate fiber of any prescribed smaller dimension has relative density at least the
ambient density. -/
lemma exists_density_preserving_subspace_of_le {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (A.dens : ℝ) ≤ (Subspace.relativeDensity V A : ℝ) := by
  obtain ⟨y, hy⟩ := exists_dense_prefixCoordinateWord hmn A
  refine ⟨prefixCoordinateSubspace hmn y, ?_⟩
  simpa only [Subspace.relativeDensity, prefixCoordinateSubspace_apply] using hy

/-- One scheduled density-increment stage either produces an ambient line or advances the nested
subspace while preserving the quantitative density invariant. -/
lemma density_increment_chain_step {k R n j : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ → ℕ) (hd : ∀ t, t ≤ R → 1 ≤ d t)
    (hstep : ∀ t, t < R →
      incrementBound k (d (t + 1))
        (δ + (t : ℝ) * (Parameters.γ k δ / 2)) ≤ d t)
    (hj : j < R) (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n))
    (hV : δ + (j : ℝ) * (Parameters.γ k δ / 2) ≤
      (Subspace.relativeDensity V A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ W : Combinatorics.Subspace (Fin (d (j + 1))) (Fin (k + 1)) (Fin n),
        δ + ((j + 1 : ℕ) : ℝ) * (Parameters.γ k δ / 2) ≤
          (Subspace.relativeDensity W A : ℝ) := by
  let : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      simp only [Fintype.card_fin]
      omega)
  let ρ := δ + (j : ℝ) * (Parameters.γ k δ / 2)
  have hγ := Parameters.γ_mono_lowerBound hk hδ
  have hρ₀ : 0 < ρ := by
    dsimp only [ρ]
    nlinarith [hγ.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
  have hρ₁ : ρ ≤ 1 := hV.trans (by exact_mod_cast Finset.dens_le_one (s := pullback V A))
  have hinc := density_increment hk hDHJ (d (j + 1))
    (hd (j + 1) (Nat.succ_le_of_lt hj)) ρ hρ₀ hρ₁ (d j) (hstep j hj)
      (pullback V A) (by
        simpa only [ρ, Subspace.relativeDensity, pullback] using hV)
  obtain ⟨l, hl⟩ | ⟨U, hU⟩ := hinc
  · left
    use Subspace.mapLine V l
    intro a
    simpa only [Subspace.mapLine_apply, pullback, Finset.mem_filter, Finset.mem_univ,
      true_and] using hl a
  · right
    use Subspace.compose V U
    rw [Subspace.relativeDensity_compose]
    dsimp only [ρ] at hU
    have hδρ : δ ≤ δ + (j : ℝ) * (Parameters.γ k δ / 2) := by
      nlinarith [hγ.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    norm_num [Nat.cast_add, Nat.cast_one]
    linarith [hγ.2 _ hδρ]

/-- Iterating the one-step lemma along the schedule either finds a line or reaches the last
scheduled subspace with the accumulated density lower bound. -/
lemma line_or_density_increment_chain {k R n : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ → ℕ) (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R →
      incrementBound k (d (j + 1))
        (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j)
    (A : Finset (Fin n → Fin (k + 1)))
    (V₀ : Combinatorics.Subspace (Fin (d 0)) (Fin (k + 1)) (Fin n))
    (hV₀ : δ ≤ (Subspace.relativeDensity V₀ A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin (d R)) (Fin (k + 1)) (Fin n),
        δ + (R : ℝ) * (Parameters.γ k δ / 2) ≤
          (Subspace.relativeDensity V A : ℝ) := by
  suffices ∀ j, j ≤ R →
      (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
        ∃ V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n),
          δ + (j : ℝ) * (Parameters.γ k δ / 2) ≤
            (Subspace.relativeDensity V A : ℝ) by
    exact this R le_rfl
  intro j hj
  induction j with
  | zero =>
      right
      exact ⟨V₀, by simpa only [Nat.cast_zero, zero_mul, add_zero] using hV₀⟩
  | succ j ih =>
      obtain hline | ⟨V, hV⟩ := ih (Nat.le_of_succ_le hj)
      · left
        exact hline
      · exact density_increment_chain_step hk hDHJ hδ d hd hstep
          (Nat.lt_of_succ_le hj) A V hV

/-- Iterate the density-increment dichotomy along a backward dimension schedule.

Pull back the family after each increment and compose the resulting nested subspaces.  A line in
any parameter cube gives a line in the original family.  Otherwise monotonicity of `Parameters.γ`
raises the density by at least `Parameters.γ k δ / 2` at every stage, and the final relative
density is at most one. -/
lemma line_or_iterated_density_le_one {k R n : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ → ℕ)
    (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R →
      incrementBound k (d (j + 1)) (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j)
    (hn : d 0 ≤ n) (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      δ + (R : ℝ) * (Parameters.γ k δ / 2) ≤ 1 := by
  obtain ⟨V₀, hV₀⟩ :=
    exists_density_preserving_subspace_of_le hn A
  obtain hline | ⟨V, hV⟩ :=
    line_or_density_increment_chain hk hDHJ hδ d hd hstep A V₀ (hA.trans hV₀)
  · left
    exact hline
  · right
    exact hV.trans (mod_cast Finset.dens_le_one (s := pullback V A))

/-- Density Hales--Jewett for every finite alphabet of cardinality at least two. -/
lemma density_hales_jewett_fin (k : ℕ) (hk : 2 ≤ k) : HasDensityHJ k := by
  induction k, hk using Nat.le_induction with
  | base => exact dhj_two
  | succ k hk hDHJ =>
      intro δ hδ
      obtain ⟨R, hR⟩ := exists_density_increment_steps hk hδ
      obtain ⟨d, _, hd, hstep⟩ := exists_density_increment_schedule k R δ
      refine ⟨d 0, ?_⟩
      intro n hn A hA
      refine (line_or_iterated_density_le_one hk hDHJ hδ d hd hstep hn A ?_).resolve_right ?_
      · exact Subspace.density_le_of_card_le (Nat.zero_lt_succ k) δ A hA
      · exact not_le_of_gt hR

end DensityHalesJewett

namespace Combinatorics.Line

/-- A threshold for the density Hales--Jewett theorem over an alphabet of size `k`. -/
noncomputable def densityTheoremBound (k : ℕ) (δ : ℝ) : ℕ :=
  if 2 ≤ k then DensityHalesJewett.Subspace.densityOneBound k δ else 1

/-- The density theorem for alphabets with at most one letter. -/
lemma exists_of_density_card_le_one (α : Type*) [Fintype α]
    (hα : Fintype.card α ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n → α))
    (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Line.diagonal α (Fin n), ?_⟩
  intro x
  have hcard : Fintype.card α = 1 :=
    Fintype.card_eq_one_of_forall_eq fun y ↦ Subsingleton.elim y x
  rw [hcard] at hAδ
  norm_num at hAδ
  obtain ⟨w, hw⟩ : A.Nonempty := Finset.card_pos.mp <| by
    exact_mod_cast hδ.trans_le hAδ
  simpa only [Subsingleton.elim (Line.diagonal α (Fin n) x) w] using hw

/-- Transport the finite-alphabet density theorem across the canonical alphabet equivalence. -/
lemma exists_of_density_card_ge_two (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : DensityHalesJewett.Subspace.densityOneBound (Fintype.card α) δ ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let e := Fintype.equivFin α
  let wordEquiv : (Fin n → α) ≃ (Fin n → Fin (Fintype.card α)) :=
    (Equiv.refl (Fin n)).arrowCongr e
  let B := A.map wordEquiv.toEmbedding
  have hB : δ * (Fintype.card α : ℝ) ^ n ≤ #B := by
    simpa only [B, Finset.card_map] using hAδ
  obtain ⟨l, hl⟩ := DensityHalesJewett.Subspace.densityOneBound_spec
    (DensityHalesJewett.density_hales_jewett_fin (Fintype.card α) hα)
    δ hδ n hn B hB
  refine ⟨l.map e.symm, ?_⟩
  intro x
  specialize hl (e x)
  rw [Finset.mem_map_equiv] at hl
  change (e.symm ∘ l (e x)) ∈ A at hl
  rwa [← e.symm_apply_apply x, Combinatorics.Line.map_apply]

lemma densityTheoremBound_spec (α : Type*) [Fintype α] (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound (Fintype.card α) δ ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  by_cases hα : 2 ≤ Fintype.card α
  · refine exists_of_density_card_ge_two α hα δ hδ n ?_ A hAδ
    simpa only [densityTheoremBound, if_pos hα] using hn
  · refine exists_of_density_card_le_one α (by grind) δ hδ n ?_ A hAδ
    simpa only [densityTheoremBound, if_neg hα] using hn

theorem exists_of_density (α : Type*) [Fintype α] (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound (Fintype.card α) δ ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A :=
  densityTheoremBound_spec α δ hδ n hn A hAδ

end Combinatorics.Line

end

section

/- From DensityHalesJewett.Szemeredi by Gabriel Dahia. -/

open Finset
open Combinatorics

namespace Combinatorics

/-- A nonconstant arithmetic progression of length `k` in an additive monoid. -/
structure ArithmeticProgression (α : Type*) [AddMonoid α] (k : ℕ) where
  /-- The initial term of the arithmetic progression. -/
  start : α
  /-- The common difference of the arithmetic progression. -/
  diff : α
  diff_ne_zero : diff ≠ 0

namespace ArithmeticProgression

/-- The term of `P` indexed by `i`. -/
def term {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (i : Fin k) : α :=
  P.start + (i : ℕ) • P.diff

/-- The proposition that every term of `P` belongs to `s`. -/
def IsSubset {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (s : Set α) : Prop :=
  ∀ i, P.term i ∈ s

end ArithmeticProgression
end Combinatorics

namespace DensityHalesJewett

namespace Line

/-- A base-encoded combinatorial line is a nonconstant arithmetic progression.  The encoding is
mathlib's `finFunctionFinEquiv`, which reads a word as the base-`k` digits of a natural number. -/
lemma baseEncode_isArithmeticProgression {k m : ℕ} (hk : 1 ≤ k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    ∃ P : Combinatorics.ArithmeticProgression ℕ k,
      ∀ a, P.term a = (finFunctionFinEquiv (l a) : ℕ) := by
  let d := ∑ i : Fin m, if l.idxFun i = none then k ^ (i : ℕ) else 0
  refine ⟨
    { start := (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ)
      diff := d
      diff_ne_zero := ?_ }, ?_⟩
  · refine Nat.ne_of_gt (Finset.sum_pos' ?_ ?_)
    · intro i _
      exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := l.proper
      exact ⟨i, Finset.mem_univ i, by simp [hi, Nat.zero_lt_of_lt hk]⟩
  · intro a
    change (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ) + (a : ℕ) • d
      = (finFunctionFinEquiv (l a) : ℕ)
    simp only [finFunctionFinEquiv_apply]
    rw [nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hli : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hli]

end Line

/-- A sufficiently dense initial interval has a complete digit block with at least half the
ambient density. -/
lemma exists_dense_digitBlock {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 2 * K / δ ≤ N) (A : Finset ℕ) (hAN : A ⊆ Finset.range N)
    (hA : δ * N ≤ #A) :
    ∃ q : ℕ, (q + 1) * K ≤ N ∧
      δ / 2 * K ≤ #(A ∩ Finset.Ico (q * K) ((q + 1) * K)) := by
  let Q := N / K
  let S := A ∩ Finset.range (Q * K)
  have htail : (#(A \ Finset.range (Q * K)) : ℝ) < K := by
    norm_cast
    refine (Finset.card_le_card (t := Finset.Ico (Q * K) N) ?_).trans_lt ?_
    · intro x hx
      rw [Finset.mem_Ico]
      rw [Finset.mem_sdiff, Finset.mem_range] at hx
      exact ⟨Nat.le_of_not_gt hx.2, Finset.mem_range.mp (hAN hx.1)⟩
    · rw [Nat.card_Ico]
      simpa only [Q, Nat.mod_eq_sub_mul_div, Nat.mul_comm] using
        Nat.mod_lt N (Nat.zero_lt_of_lt hK)
  have hS : δ / 2 * N ≤ (#S : ℝ) := by
    rw [← Finset.card_inter_add_card_sdiff A (Finset.range (Q * K))] at hA
    push_cast at hA
    dsimp only [S]
    nlinarith [htail, (div_le_iff₀ hδ).mp hN]
  have hmap : ∀ x ∈ S, x / K ∈ Finset.range Q := by
    intro x hx
    rw [Finset.mem_inter, Finset.mem_range] at hx
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hK)).2 hx.2)
  obtain ⟨q, hqQ, hq⟩ : ∃ q ∈ Finset.range Q,
      δ / 2 * K ≤ ∑ x ∈ S with x / K = q, (1 : ℝ) := by
    apply Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
      (M := ℝ) (s := S) (t := Finset.range Q) (f := fun x ↦ x / K)
      (w := fun _ ↦ 1) (b := δ / 2 * K) hmap
    · obtain ⟨x, hx⟩ : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hSempty
        rw [hSempty, Finset.card_empty, Nat.cast_zero] at hS
        exact not_lt_of_ge hS (mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hN))
      exact ⟨x / K, hmap x hx⟩
    · simp only [Finset.card_range, nsmul_eq_mul, Finset.sum_const, mul_one]
      refine le_trans ?_ hS
      rw [← mul_assoc, mul_comm (Q : ℝ) (δ / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self N K) (by positivity)
  refine ⟨q, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right K (Nat.succ_le_iff.mp (Finset.mem_range.mp hqQ))).trans
      (Nat.div_mul_le_self N K)
  · convert hq using 1
    norm_cast
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    ext x
    dsimp only [S]
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hxA, hxlo, hxhi⟩
      refine ⟨⟨hxA, hxhi.trans_le ?_⟩, ?_⟩
      · exact Nat.mul_le_mul_right K
          (Nat.succ_le_iff.mp (Finset.mem_range.mp hqQ))
      · apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp
            ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hK)).2 hxhi)
        · exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hK)).2 hxlo
    · rintro ⟨⟨hxA, _⟩, hxq⟩
      refine ⟨hxA, ?_, ?_⟩
      · rw [← hxq]
        simpa [Nat.mul_comm] using Nat.mul_div_le x K
      · rw [← hxq]
        exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hK)).mp (Nat.lt_succ_self _)

end DensityHalesJewett

namespace Combinatorics.ArithmeticProgression

/-- A threshold for the density theorem for arithmetic progressions of length `k`. -/
noncomputable def densityTheoremBound (k : ℕ) (δ : ℝ) : ℕ :=
  ⌈2 * (k ^ Combinatorics.Line.densityTheoremBound k (δ / 2) : ℕ) / δ⌉₊

theorem exists_of_density_nat (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound k δ ≤ n) (A : Finset ℕ)
    (hAn : A ⊆ range n) (hAδ : δ * n ≤ #A) :
    ∃ P : ArithmeticProgression ℕ k, P.IsSubset (A : Set ℕ) := by
  classical
  have hk_one : 1 ≤ k := by grind
  let m := Combinatorics.Line.densityTheoremBound k (δ / 2)
  let K := k ^ m
  obtain ⟨q, _, hqA⟩ : ∃ q : ℕ, (q + 1) * K ≤ n ∧
      δ / 2 * K ≤ #(A ∩ Finset.Ico (q * K) ((q + 1) * K)) := by
    refine DensityHalesJewett.exists_dense_digitBlock (one_le_pow₀ hk_one) hδ ?_ A hAn hAδ
    · apply Nat.le_of_ceil_le
      simpa only [densityTheoremBound, m, K] using hn
  let encode (x : Fin m → Fin k) := q * K + (finFunctionFinEquiv x : ℕ)
  let B := Finset.univ.filter fun x : Fin m → Fin k ↦ encode x ∈ A
  let encodeOnB (x : Fin m → Fin k) (_ : x ∈ B) := encode x
  have hBcard : #B = #(A ∩ Finset.Ico (q * K) ((q + 1) * K)) := by
    apply Finset.card_bij encodeOnB
    · intro x hx
      dsimp only [encodeOnB, encode]
      rw [Finset.mem_filter] at hx
      refine Finset.mem_inter.mpr ⟨hx.2, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
      rw [add_mul, one_mul]
      apply Nat.add_lt_add_left
      exact (finFunctionFinEquiv x).isLt
    · intro x _ y _ hxy
      dsimp only [encodeOnB, encode] at hxy
      exact finFunctionFinEquiv.injective (Fin.ext (Nat.add_left_cancel hxy))
    · intro y hy
      rw [Finset.mem_inter, Finset.mem_Ico] at hy
      have hz : y - q * K < K := by
        rw [Nat.sub_lt_iff_lt_add hy.2.1]
        simpa only [add_mul, one_mul, Nat.add_comm] using hy.2.2
      let z : Fin K := ⟨y - q * K, hz⟩
      let x := finFunctionFinEquiv.symm z
      have hxencode : (finFunctionFinEquiv x : ℕ) = y - q * K :=
        congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv z)
      dsimp only [encodeOnB, encode]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [encode]
        rw [hxencode, Nat.add_sub_of_le hy.2.1]
        exact hy.1
      · rw [hxencode, Nat.add_sub_of_le hy.2.1]
  obtain ⟨l, hl⟩ : ∃ l : Combinatorics.Line (Fin k) (Fin m), ∀ x : Fin k, l x ∈ B := by
    apply Combinatorics.Line.exists_of_density (Fin k) (δ / 2)
    · positivity
    · simp [m]
    · rw [Fintype.card_fin, hBcard]
      simpa only [K, Nat.cast_pow] using hqA
  obtain ⟨P, hP⟩ := DensityHalesJewett.Line.baseEncode_isArithmeticProgression hk_one l
  refine ⟨
    { start := q * K + P.start
      diff := P.diff
      diff_ne_zero := P.diff_ne_zero }, ?_⟩
  intro a
  change (q * K + P.start) + (a : ℕ) • P.diff ∈ A
  rw [add_assoc]
  change q * K + P.term a ∈ A
  rw [hP]
  exact (Finset.mem_filter.mp (hl a)).2

end Combinatorics.ArithmeticProgression

end

section

/- From DensityHalesJewett.Challenge by Gabriel Dahia. -/

open Filter Finset
open Combinatorics

namespace Combinatorics.Line

/-- **Density Hales--Jewett theorem**: for a positive density `δ`, every sufficiently long word
length `n` has the property that any set of at least a `δ` fraction of the words of length `n`
over `α` contains a combinatorial line. -/
theorem exists_of_density_atTop (α : Type*) [Fintype α] (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ A : Finset (Fin n → α), δ * (Fintype.card α : ℝ) ^ n ≤ #A →
      ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  refine eventually_atTop.2 ⟨densityTheoremBound (Fintype.card α) δ, ?_⟩
  intro n hn A hAδ
  exact exists_of_density α δ hδ n hn A hAδ

end Combinatorics.Line

/-- **Szemeredi's theorem**: for a positive density `δ`, every sufficiently large `n` has the
property that any subset of `range n` of size at least `δ * n` contains an arithmetic progression
of length `k`, i.e. `k` terms `a, a + d, a + 2 * d, …` with `d ≠ 0`. -/
theorem exists_of_density_nat_atTop (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ range n → δ * n ≤ #A →
      ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : Fin k, a + i * d ∈ A := by
  refine eventually_atTop.2 ⟨Combinatorics.ArithmeticProgression.densityTheoremBound k δ, ?_⟩
  intro n hn A hAn hAδ
  obtain ⟨P, hP⟩ :=
    Combinatorics.ArithmeticProgression.exists_of_density_nat k hk δ hδ n hn A hAn hAδ
  refine ⟨P.start, P.diff, P.diff_ne_zero, ?_⟩
  intro i
  simpa [Combinatorics.ArithmeticProgression.term, nsmul_eq_mul] using hP i

end




namespace RichIntegerAP
open Finset Filter
open scoped Pointwise Combinatorics.Additive
/- ### Part 3A: Balog-Szemerédi-Gowers -/

private lemma addEnergy_eq_sum_sq_rep (A : Finset ℤ) :
    E[A] = ∑ s ∈ A + A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card) ^ 2 := by
  classical
  let rep : ℤ → Finset (ℤ × ℤ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have h1 : E[A] = (Finset.sigma (A + A) (fun s => rep s ×ˢ rep s)).card := by
    refine Finset.card_bij
      (fun q _ => ⟨q.1.1 + q.2.1, ((q.1.1, q.2.1), (q.1.2, q.2.2))⟩) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqP, hqEq⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp h1
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp h2
      refine Finset.mem_sigma.mpr ⟨Finset.add_mem_add ha1 hb1, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha2, hb2⟩, hqEq.symm⟩
    · intro q₁ _ q₂ _ h
      have hfst : ((q₁.1.1, q₁.2.1), (q₁.1.2, q₁.2.2)) = ((q₂.1.1, q₂.2.1), (q₂.1.2, q₂.2.2)) := by
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun t => t.1.1) hfst
      have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.1.2) hfst
      have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun t => t.2.1) hfst
      have h22 : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2.2) hfst
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    · rintro ⟨s, ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩ hm
      obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hm
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1A, heq1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2A, heq2⟩ := Finset.mem_filter.mp hp2
      obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hp1A
      obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hp2A
      refine ⟨((a1, a2), (b1, b2)), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, Finset.mem_product.mpr ⟨hb1, hb2⟩⟩,
          heq1.trans heq2.symm⟩
      · exact Sigma.ext heq1 (heq_of_eq rfl)
  rw [h1, Finset.card_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_product, sq]

private lemma bsg_paths_diff_bound {A Spop NL0 : Finset ℤ} {δ γ : ℝ}
    (hA : A.Nonempty) (hδ : 0 < δ) (hγ : 0 < γ)
    (hNL0_ge : (δ / 2) * (A.card : ℝ) ≤ (NL0.card : ℝ))
    (hY0_le : ∑ a ∈ NL0,
      ((NL0.filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2) :
    ∃ A' ⊆ NL0, A'.Nonempty ∧
      (δ / 4) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (A.card : ℝ) ^ 3) ≤ (Spop.card : ℝ) ^ 4 := by
  classical
  let n : ℕ := A.card
  let NR : ℤ → Finset ℤ := fun a => A.filter (fun b => a + b ∈ Spop)
  let bad : ℤ → ℤ → Prop := fun a1 a2 => ((NR a1 ∩ NR a2).card : ℝ) < γ * (n : ℝ)
  have hbad_symm : ∀ a1 a2, bad a1 a2 ↔ bad a2 a1 := fun a1 a2 => by simp only [bad, Finset.inter_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hNL0_pos : (0 : ℝ) < (NL0.card : ℝ) := by nlinarith
  let A' : Finset ℤ := NL0.filter (fun a => ((NL0.filter (fun a' => bad a a')).card : ℝ) ≤
    (1 / 4) * (NL0.card : ℝ))
  have hA'_sub_NL : A' ⊆ NL0 := Finset.filter_subset _ _
  have hA'_card : (1 / 2) * (NL0.card : ℝ) ≤ (A'.card : ℝ) := by
    let badV : Finset ℤ := NL0 \ A'
    have hbadV_sum : (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ)) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := by
      calc (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ))
          = ∑ _a ∈ badV, ((1 / 4) * (NL0.card : ℝ)) := by simp
        _ ≤ ∑ a ∈ badV, ((NL0.filter (fun a' => bad a a')).card : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨haNL, haNot⟩ := Finset.mem_sdiff.mp ha
            by_contra hlt; push Not at hlt
            exact haNot (Finset.mem_filter.mpr ⟨haNL, hlt.le⟩)
        _ ≤ ∑ a ∈ NL0, ((NL0.filter (fun a' => bad a a')).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := hY0_le
    have hbadV_le : (badV.card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by nlinarith
    have hpart : (A'.card : ℝ) + (badV.card : ℝ) = (NL0.card : ℝ) := by
      have hcard : badV.card + A'.card = NL0.card := Finset.card_sdiff_add_card_eq_card hA'_sub_NL
      exact_mod_cast (show A'.card + badV.card = NL0.card by omega)
    linarith
  have hA'_ge_n : (δ / 4) * (n : ℝ) ≤ (A'.card : ℝ) := by linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (A'.card : ℝ) := by nlinarith
    exact_mod_cast this)
  let Q4 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (Spop ×ˢ Spop) ×ˢ (Spop ×ˢ Spop)
  let fib : ℤ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun d => Q4.filter (fun q => q.1.1 - q.1.2 + q.2.1 - q.2.2 = d)
  have hfib_lb : ∀ d ∈ A' - A', (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ ((fib d).card : ℝ) := by
    intro d hd
    obtain ⟨a1, ha1, a2, ha2, hda⟩ := Finset.mem_sub.mp hd
    let good3 : Finset ℤ := NL0.filter (fun a3 => ¬ bad a1 a3 ∧ ¬ bad a3 a2)
    have hgood3_card : (1 / 2) * (NL0.card : ℝ) ≤ (good3.card : ℝ) := by
      let B1 : Finset ℤ := NL0.filter (fun a3 => bad a1 a3)
      let B2 : Finset ℤ := NL0.filter (fun a3 => bad a2 a3)
      have hB1 : (B1.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha1).2
      have hB2 : (B2.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha2).2
      have hsub : NL0 \ good3 ⊆ B1 ∪ B2 := by
        intro a3 ha3
        obtain ⟨ha3NL, ha3not⟩ := Finset.mem_sdiff.mp ha3
        simp only [good3, Finset.mem_filter, not_and, not_not] at ha3not
        by_cases h1 : bad a1 a3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3NL, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3NL, (hbad_symm a3 a2).mp (ha3not ha3NL h1)⟩)
      have hdiff_le : ((NL0 \ good3).card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by
        have hnat : (NL0 \ good3).card ≤ B1.card + B2.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
        have hR : ((NL0 \ good3).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hpart : (good3.card : ℝ) + ((NL0 \ good3).card : ℝ) = (NL0.card : ℝ) := by
        have hcard : (NL0 \ good3).card + good3.card = NL0.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ NL0)
        exact_mod_cast (show good3.card + (NL0 \ good3).card = NL0.card by omega)
      linarith
    let paths : Finset (Σ _ : ℤ, ℤ × ℤ) :=
      Finset.sigma good3 (fun a3 => (NR a1 ∩ NR a3) ×ˢ (NR a3 ∩ NR a2))
    have hpaths_card : (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ (paths.card : ℝ) := by
      have hpeq : (paths.card : ℝ) =
          ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
        rw [Finset.card_sigma]; push_cast
        refine Finset.sum_congr rfl fun a3 _ => ?_
        rw [Finset.card_product]; push_cast; rfl
      rw [hpeq]
      calc (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3
          ≤ (good3.card : ℝ) * (γ * (n : ℝ) * (γ * (n : ℝ))) := by
            have hg : (δ / 4) * (n : ℝ) ≤ (good3.card : ℝ) := by linarith
            have h1 : (δ / 4) * (n : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) ≤ (good3.card : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg γ) (sq_nonneg _))
            linarith
        _ = ∑ _a3 ∈ good3, ((γ * (n : ℝ)) * (γ * (n : ℝ))) := by simp
        _ ≤ ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
            refine Finset.sum_le_sum fun a3 ha3 => ?_
            obtain ⟨_, hnb1, hnb2⟩ := Finset.mem_filter.mp ha3
            have h1 : γ * (n : ℝ) ≤ ((NR a1 ∩ NR a3).card : ℝ) := not_lt.mp hnb1
            have h2 : γ * (n : ℝ) ≤ ((NR a3 ∩ NR a2).card : ℝ) := not_lt.mp hnb2
            exact mul_le_mul h1 h2 (mul_nonneg hγ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hinj : paths.card ≤ (fib d).card := by
      refine Finset.card_le_card_of_injOn
        (fun t => ((a1 + t.2.1, t.1 + t.2.1), (t.1 + t.2.2, a2 + t.2.2))) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe] at ht ⊢
        obtain ⟨_, hp⟩ := Finset.mem_sigma.mp ht
        obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hp
        obtain ⟨h11, h13⟩ := Finset.mem_inter.mp hb1
        obtain ⟨h32, h22⟩ := Finset.mem_inter.mp hb2
        have hs1 : a1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h11).2
        have hs2 : t.1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h13).2
        have hs3 : t.1 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h32).2
        have hs4 : a2 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h22).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, Finset.mem_product.mpr ⟨hs3, hs4⟩⟩, ?_⟩
        dsimp only; omega
      · intro t1 _ t2 _ h
        dsimp only at h
        have e1 : a1 + t1.2.1 = a1 + t2.2.1 := congrArg (fun q => q.1.1) h
        have e2 : t1.1 + t1.2.1 = t2.1 + t2.2.1 := congrArg (fun q => q.1.2) h
        have e4 : a2 + t1.2.2 = a2 + t2.2.2 := congrArg (fun q => q.2.2) h
        have hb1 : t1.2.1 = t2.2.1 := by omega
        have ha3 : t1.1 = t2.1 := by omega
        have hb2 : t1.2.2 = t2.2.2 := by omega
        cases t1; cases t2
        dsimp only at ha3 hb1 hb2
        subst ha3
        congr 1
        exact Prod.ext hb1 hb2
    exact hpaths_card.trans (by exact_mod_cast hinj)
  have hsum_fib : ∑ d ∈ A' - A', ((fib d).card : ℝ) ≤ (Spop.card : ℝ) ^ 4 := by
    have hdisj : ((A' - A' : Finset ℤ) : Set ℤ).PairwiseDisjoint fib := by
      intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsub : (A' - A').biUnion fib ⊆ Q4 := by
      intro q hq
      obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hqf).1
    have hnat : ∑ d ∈ A' - A', (fib d).card ≤ Q4.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hQ4 : Q4.card = Spop.card ^ 4 := by
      simp only [Q4, Finset.card_product]; ring
    rw [hQ4] at hnat
    exact_mod_cast hnat
  refine ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, ?_⟩
  calc ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3)
      = ∑ _d ∈ A' - A', ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) := by simp
    _ ≤ ∑ d ∈ A' - A', ((fib d).card : ℝ) := Finset.sum_le_sum hfib_lb
    _ ≤ (Spop.card : ℝ) ^ 4 := hsum_fib

lemma balog_szemeredi_gowers {A : Finset ℤ} {c : ℝ}
    (hA : A.Nonempty) (hc0 : 0 < c) (hE : c * (A.card : ℝ) ^ 3 ≤ (E[A] : ℝ)) :
    ∃ A' ⊆ A, A'.Nonempty ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * (A'.card : ℝ) := by
  classical
  let n : ℕ := A.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let rep : ℤ → Finset (ℤ × ℤ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have hrep_le : ∀ s, (rep s).card ≤ n := by
    intro s
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p1 hp1 p2 hp2 h => ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    · have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      exact Prod.ext h (by omega)
  have hsum_rep : ∑ s ∈ A + A, (rep s).card = n ^ 2 := by
    have h1 : (A ×ˢ A).card = ∑ s ∈ A + A, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, rep, Finset.mem_filter]
        constructor
        · intro hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          exact ⟨p.1 + p.2, Finset.add_mem_add ha hb, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [← h1, Finset.card_product, sq]
  let δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  let Spop : Finset ℤ := (A + A).filter (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ))
  have hE_eq : (E[A] : ℝ) = ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 := by
    rw [addEnergy_eq_sum_sq_rep]; push_cast; rfl
  have hnonpop : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 3 := by
    calc ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2
        ≤ ∑ s ∈ (A + A) \ Spop, (δ * (n : ℝ)) * ((rep s).card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hsA, hsnot⟩ := Finset.mem_sdiff.mp hs
          have hlt : ((rep s).card : ℝ) < δ * (n : ℝ) := by
            by_contra hge
            push Not at hge
            exact hsnot (Finset.mem_filter.mpr ⟨hsA, hge⟩)
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ = δ * (n : ℝ) * ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ δ * (n : ℝ) * ∑ s ∈ A + A, ((rep s).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
      _ = δ * (n : ℝ) ^ 3 := by
          have : ∑ s ∈ A + A, ((rep s).card : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
          rw [this]; ring
  have hpop_sq : δ * (n : ℝ) ^ 3 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 := by
    have hsplit : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 + ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 =
        ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 :=
      Finset.sum_sdiff (Finset.filter_subset (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ)) (A + A))
    dsimp only [δ] at hnonpop ⊢
    linarith
  have hpop_sum : δ * (n : ℝ) ^ 2 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
    have h1 : ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrep_le s) (Nat.cast_nonneg _)
    nlinarith
  have hSpop_card : (Spop.card : ℝ) * δ ≤ (n : ℝ) := by
    have h1 : (Spop.card : ℝ) * (δ * (n : ℝ)) ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      calc (Spop.card : ℝ) * (δ * (n : ℝ)) = ∑ _s ∈ Spop, (δ * (n : ℝ)) := by simp
        _ ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ ∑ s ∈ A + A, ((rep s).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
    nlinarith
  let G : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ Spop)
  have hG_card : δ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    have hG_eq : G.card = ∑ s ∈ Spop, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [G, rep, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hs⟩; exact ⟨p.1 + p.2, hs, hp, rfl⟩
        · rintro ⟨s, hs, hp, hpeq⟩; exact ⟨hp, hpeq ▸ hs⟩
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hG_eqR : (G.card : ℝ) = ∑ s ∈ Spop, ((rep s).card : ℝ) := by exact_mod_cast hG_eq
    linarith
  let NL : ℤ → Finset ℤ := fun b => A.filter (fun a => (a, b) ∈ G)
  let NR : ℤ → Finset ℤ := fun a => A.filter (fun b => (a, b) ∈ G)
  have hsum_NL : ∑ b ∈ A, ((NL b).card : ℝ) = (G.card : ℝ) := by
    have hnat : G.card = ∑ b ∈ A, (NL b).card := by
      simp only [G, NL, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
      simp [Finset.mem_filter, Finset.mem_product, ha, hb]
    exact_mod_cast hnat.symm
  have hsum_NL_sq : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
    have hcs : (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      have hnn : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
          2 * (n : ℝ) * ∑ a ∈ A, ((NL a).card : ℝ) ^ 2 - 2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
        have hsq : ∀ a b : ℤ, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
            ((NL a).card : ℝ) ^ 2 - 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) + ((NL b).card : ℝ) ^ 2 :=
          fun _ _ => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcross : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
            2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
          have : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
              2 * ∑ a ∈ A, ((NL a).card : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [this, ← Finset.sum_mul, sq]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [n]
        ring
      linarith
    have h1 : (δ * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      calc (δ * (n : ℝ) ^ 2) ^ 2 ≤ (G.card : ℝ) ^ 2 := by gcongr
        _ = (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 := by rw [hsum_NL]
        _ ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := hcs
    nlinarith
  let γ : ℝ := δ ^ 2 / 16
  have hγ_pos : 0 < γ := by positivity
  let bad : ℤ → ℤ → Prop := fun a a' => (((NR a ∩ NR a').card : ℝ)) < γ * (n : ℝ)
  have hbad_symm : ∀ a a', bad a a' ↔ bad a' a := fun a a' => by
    simp only [bad, Finset.inter_comm]
  let Y : ℤ → ℕ := fun b => ((NL b ×ˢ NL b).filter (fun p => bad p.1 p.2)).card
  have hsum_Y : ∑ b ∈ A, (Y b : ℝ) ≤ γ * (n : ℝ) ^ 3 := by
    have hswap : ∑ b ∈ A, Y b = ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (NR p.1 ∩ NR p.2).card := by
      have h1 : ∀ b ∈ A, Y b = ∑ p ∈ A ×ˢ A, if bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G then 1 else 0 := by
        intro b _
        have heq : (NL b ×ˢ NL b).filter (fun p => bad p.1 p.2) =
            (A ×ˢ A).filter (fun p => bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext ⟨a1, a2⟩
          simp only [NL, Finset.mem_filter, Finset.mem_product]
          tauto
        dsimp only [Y]
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : bad p.1 p.2
      · simp only [hb, true_and, ↓reduceIte]
        have heq2 : NR p.1 ∩ NR p.2 = A.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext b
          simp only [NR, Finset.mem_inter, Finset.mem_filter]
          tauto
        rw [heq2, Finset.card_filter]
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hswapR : ∑ b ∈ A, (Y b : ℝ) =
        ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (γ * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (((A ×ˢ A).filter (fun p => bad p.1 p.2)).card : ℝ) * (γ * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * (γ * (n : ℝ)) := by
          have hγn : 0 ≤ γ * (n : ℝ) := mul_nonneg (by dsimp only [γ]; positivity) (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hγn
      _ = γ * (n : ℝ) ^ 3 := by
          rw [Finset.card_product]; push_cast; ring
  have hex_b0 : ∃ b0 ∈ A, (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 - (Y b0 : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ b ∈ A, ((1 / 8) * ((NL b).card : ℝ) ^ 2 - (Y b : ℝ)) <
        ∑ _b ∈ A, ((1 / 16) * δ ^ 2 * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hA hall
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
    dsimp only [γ] at hsum_Y
    linarith
  obtain ⟨b0, hb0A, hb0⟩ := hex_b0
  have hNL0_sq : (1 / 2) * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (Y b0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hNL0_ge : (δ / 2) * (n : ℝ) ≤ ((NL b0).card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (NL b0).card]
  have hNL0_pos : (0 : ℝ) < ((NL b0).card : ℝ) := by nlinarith
  have hY0_le : (Y b0 : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (sq_nonneg _)
    linarith
  have hY_sum : ∑ a ∈ NL b0,
      (((NL b0).filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have hY_eq : Y b0 = ∑ a ∈ NL b0, ((NL b0).filter (fun a' => bad a a')).card := by
      simp only [Y, Finset.card_filter, Finset.sum_product]
    have hY_eqR : (Y b0 : ℝ) = ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) := by
      exact_mod_cast hY_eq
    have hNR_eq : ∀ a ∈ NL b0, NR a = A.filter (fun b => a + b ∈ Spop) := fun a ha => by
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      ext b; simp [NR, G, haA, Finset.mem_filter, Finset.mem_product]
    have hbad_eq : ∀ a ∈ NL b0, ∀ a' ∈ NL b0, bad a a' ↔
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ) := fun a ha a' ha' => by simp only [bad, hNR_eq a ha, hNR_eq a' ha', n]
    have hcongr : ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) =
        ∑ a ∈ NL b0, (((NL b0).filter (fun a' =>
          (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
            γ * (A.card : ℝ))).card : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 2; ext a'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mpr h2⟩⟩
    linarith
  obtain ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, hdiff_bound⟩ :=
    bsg_paths_diff_bound hA hδ_pos hγ_pos hNL0_ge hY_sum
  have hA'_sub_A : A' ⊆ A := hA'_sub_NL.trans (Finset.filter_subset _ _)
  have hSpop4 : (Spop.card : ℝ) ^ 4 * δ ^ 4 ≤ (n : ℝ) ^ 4 := by
    calc (Spop.card : ℝ) ^ 4 * δ ^ 4 = ((Spop.card : ℝ) * δ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) hSpop_card 4
  have hfinal_diff : ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * (A'.card : ℝ) := by
    have h1 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hdiff_bound (pow_nonneg hδ_pos.le 4)
      have hlhs : ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) * δ ^ 4 =
          ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 := by
        dsimp only [γ]; ring
      linarith
    have h2 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) ≤ (n : ℝ) := by
      have hpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      have : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 := by
        linarith
      exact le_of_mul_le_mul_right this hpos3
    have h3 : ((A' - A').card : ℝ) * (δ ^ 10 / 4096) ≤ (A'.card : ℝ) := by
      calc ((A' - A').card : ℝ) * (δ ^ 10 / 4096)
          = (δ / 4) * (((A' - A').card : ℝ) * (δ ^ 9 / 1024)) := by ring
        _ ≤ (δ / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left h2 (div_nonneg hδ_pos.le (by norm_num))
        _ ≤ (A'.card : ℝ) := hA'_ge_n
    have heq : δ ^ 10 / 4096 = c ^ 10 / 4194304 := by dsimp only [δ]; ring
    rw [heq] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc0 10)]
    linarith
  refine ⟨A', hA'_sub_A, hA'_ne, ?_, hfinal_diff⟩
  dsimp only [δ] at hA'_ge_n
  linarith

/- ### Part 3B: Ruzsa Modeling Lemma (s = 6) -/

def IsFreiman6Iso {H : Type} [AddCommGroup H] (A : Finset ℤ) (φ : ℤ → H) : Prop :=
  ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ a3 ∈ A, ∀ a4 ∈ A, ∀ a5 ∈ A, ∀ a6 ∈ A,
  ∀ b1 ∈ A, ∀ b2 ∈ A, ∀ b3 ∈ A, ∀ b4 ∈ A, ∀ b5 ∈ A, ∀ b6 ∈ A,
    a1 + a2 + a3 + a4 + a5 + a6 = b1 + b2 + b3 + b4 + b5 + b6 ↔
    φ a1 + φ a2 + φ a3 + φ a4 + φ a5 + φ a6 = φ b1 + φ b2 + φ b3 + φ b4 + φ b5 + φ b6

lemma ruzsa_modeling_6 {A' : Finset ℤ} (hA' : A'.Nonempty) :
    ∃ (P : ℕ), P.Prime ∧
      12 * (6 • A' - 6 • A').card < P ∧ P ≤ 24 * (6 • A' - 6 • A').card ∧
      ∃ (A'' : Finset ℤ) (φ : ℤ → ZMod P),
        A'' ⊆ A' ∧ A''.Nonempty ∧
        A'.card ≤ 7 * A''.card ∧
        IsFreiman6Iso A'' φ := by
  classical
  let D : Finset ℤ := 6 • A' - 6 • A'
  have hD_ne : D.Nonempty := by
    obtain ⟨a0, ha0⟩ := hA'
    have h6 : 6 * a0 ∈ 6 • A' := by
      have : 6 • A' = A' + A' + A' + A' + A' + A' := by
        simp only [succ_nsmul, zero_nsmul, zero_add]
      rw [this]
      have h2 := Finset.add_mem_add ha0 ha0
      have h3 := Finset.add_mem_add h2 ha0
      have h4 := Finset.add_mem_add h3 ha0
      have h5 := Finset.add_mem_add h4 ha0
      have h6' := Finset.add_mem_add h5 ha0
      have : a0 + a0 + a0 + a0 + a0 + a0 = 6 * a0 := by ring
      rwa [this] at h6'
    exact ⟨0, Finset.mem_sub.mpr ⟨6 * a0, h6, 6 * a0, h6, sub_self _⟩⟩
  have h12D_ne : 12 * D.card ≠ 0 := Nat.mul_ne_zero (by norm_num) hD_ne.card_pos.ne'
  obtain ⟨P, hP_prime, hP_gt, hP_le⟩ := Nat.exists_prime_lt_and_le_two_mul (12 * D.card) h12D_ne
  have hP_pos : 0 < P := hP_prime.pos
  let Bmax : ℕ := (D.image Int.natAbs).sup id
  obtain ⟨Q, hQ_ge, hQ_prime⟩ := Nat.exists_infinite_primes (max (max Bmax P) 100 + 1)
  have hQ_gt_B : Bmax < Q := by omega
  have hQ_gt_P : P < Q := by omega
  have hQ_gt_100 : 100 < Q := by omega
  have : Fact Q.Prime := ⟨hQ_prime⟩
  have : NeZero Q := ⟨hQ_prime.ne_zero⟩
  have : NeZero P := ⟨hP_prime.ne_zero⟩
  have hd_nz : ∀ d ∈ D, d ≠ 0 → (d : ZMod Q) ≠ 0 := by
    intro d hd hd0 hzero
    have hdvd : (Q : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d Q).mp hzero
    have hnat_dvd : Q ∣ d.natAbs := Int.natCast_dvd.mp hdvd
    have hle_B : d.natAbs ≤ Bmax := Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs hd)
    have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    have hQ_le : Q ≤ d.natAbs := Nat.le_of_dvd hd_pos hnat_dvd
    omega
  let mQP : ℕ := Q / P
  let Kset : Finset ℤ := (Finset.Icc (1 : ℤ) (mQP : ℤ)) ∪ (Finset.Icc (-(mQP : ℤ)) (-1))
  have hKset_card : Kset.card ≤ 2 * mQP := by
    have h1 := Finset.card_union_le (Finset.Icc (1 : ℤ) (mQP : ℤ))
      (Finset.Icc (-(mQP : ℤ)) (-1))
    have hc1 : (Finset.Icc (1 : ℤ) (mQP : ℤ)).card = mQP := by
      rw [Int.card_Icc]
      have h : (mQP : ℤ) + 1 - 1 = (mQP : ℤ) := by ring
      rw [h, Int.toNat_natCast]
    have hc2 : (Finset.Icc (-(mQP : ℤ)) (-1)).card = mQP := by
      rw [Int.card_Icc]
      have h : (-1 : ℤ) + 1 - -(mQP : ℤ) = (mQP : ℤ) := by ring
      rw [h, Int.toNat_natCast]
    dsimp only [Kset]
    omega
  let badXi : Finset (ZMod Q) :=
    (D.erase 0).biUnion fun d => Kset.image fun k => ((k * (P : ℤ) : ℤ) : ZMod Q) * ((d : ZMod Q))⁻¹
  have hbadXi_lt : badXi.card < Q - 1 := by
    have h1 : badXi.card ≤ (D.erase 0).card * Kset.card := by
      calc badXi.card ≤ ∑ d ∈ D.erase 0, (Kset.image fun k => ((k * (P : ℤ) : ℤ) : ZMod Q) * ((d : ZMod Q))⁻¹).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D.erase 0, Kset.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (D.erase 0).card * Kset.card := by simp
    have hDe : (D.erase 0).card ≤ D.card := Finset.card_erase_le
    have h2 : badXi.card ≤ D.card * (2 * mQP) :=
      h1.trans (Nat.mul_le_mul hDe hKset_card)
    have h3 : (2 * D.card) * mQP * P ≤ (2 * D.card) * Q := by
      have := Nat.div_mul_le_self Q P
      calc (2 * D.card) * mQP * P = (2 * D.card) * (mQP * P) := by ring
        _ ≤ (2 * D.card) * Q := Nat.mul_le_mul_left _ this
    have h4 : badXi.card * P < (Q - 1) * P := by
      have hmul : badXi.card * P ≤ 2 * D.card * Q := by
        calc badXi.card * P ≤ (D.card * (2 * mQP)) * P := Nat.mul_le_mul_right P h2
          _ = (2 * D.card) * mQP * P := by ring
          _ ≤ (2 * D.card) * Q := h3
      have hbig : 2 * D.card * Q < (Q - 1) * P := by
        have h2Q : 2 * Q ≤ 12 * (Q - 1) := by omega
        calc 2 * D.card * Q = D.card * (2 * Q) := by ring
          _ ≤ D.card * (12 * (Q - 1)) := Nat.mul_le_mul_left _ h2Q
          _ = (12 * D.card) * (Q - 1) := by ring
          _ < P * (Q - 1) := Nat.mul_lt_mul_of_pos_right hP_gt (by omega)
          _ = (Q - 1) * P := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h4
  have hex_xi : ∃ ξ : ZMod Q, ξ ≠ 0 ∧ ξ ∉ badXi := by
    have hcard : ((Finset.univ : Finset (ZMod Q)).erase 0).card = Q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hsub : ¬ ((Finset.univ : Finset (ZMod Q)).erase 0 ⊆ badXi) := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨ξ, hξ1, hξ2⟩ := Finset.not_subset.mp hsub
    exact ⟨ξ, (Finset.mem_erase.mp hξ1).1, hξ2⟩
  obtain ⟨ξ, hξ_nz, hξ_good⟩ := hex_xi
  let bucket : ℤ → Fin 7 := fun a =>
    ⟨(7 * (ξ * (a : ZMod Q)).val) / Q, by
      have hlt : (ξ * (a : ZMod Q)).val < Q := ZMod.val_lt _
      exact Nat.div_lt_of_lt_mul (by omega)⟩
  have hex_j : ∃ j : Fin 7, A'.card ≤ 7 * (A'.filter (fun a => bucket a = j)).card := by
    by_contra hall
    push Not at hall
    have hpart : ∑ j : Fin 7, (A'.filter (fun a => bucket a = j)).card = A'.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨bucket a, ha, rfl⟩⟩
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    have hsum_lt : 7 * ∑ j : Fin 7, (A'.filter (fun a => bucket a = j)).card < 7 * A'.card := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin 7, 7 * (A'.filter (fun a => bucket a = j)).card
          < ∑ _j : Fin 7, A'.card := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hall j)
        _ = 7 * A'.card := by simp
    omega
  obtain ⟨j0, hj0⟩ := hex_j
  let A'' : Finset ℤ := A'.filter (fun a => bucket a = j0)
  have hA''_sub : A'' ⊆ A' := Finset.filter_subset _ _
  have hA''_ne : A''.Nonempty := Finset.card_pos.mp (by have := hA'.card_pos; dsimp only [A'']; omega)
  let φ : ℤ → ZMod P := fun a => (((ξ * (a : ZMod Q)).val : ℤ) : ZMod P)
  refine ⟨P, hP_prime, hP_gt, by dsimp only [D] at hP_le; omega, A'', φ, hA''_sub, hA''_ne, hj0, ?_⟩
  intro a1 ha1 a2 ha2 a3 ha3 a4 ha4 a5 ha5 a6 ha6 b1 hb1 b2 hb2 b3 hb3 b4 hb4 b5 hb5 b6 hb6
  let u : ℤ → ℤ := fun x => ((ξ * (x : ZMod Q)).val : ℤ)
  have hu_modQ : ∀ x : ℤ, (u x : ZMod Q) = ξ * (x : ZMod Q) := fun x => by
    simp [u]
  have hu_diff : ∀ x ∈ A'', ∀ y ∈ A'', |u x - u y| * 7 < (Q : ℤ) := by
    intro x hx y hy
    have hbx : (7 * (ξ * (x : ZMod Q)).val) / Q = j0.val :=
      congrArg Fin.val (Finset.mem_filter.mp hx).2
    have hby : (7 * (ξ * (y : ZMod Q)).val) / Q = j0.val :=
      congrArg Fin.val (Finset.mem_filter.mp hy).2
    have h1 := Nat.div_add_mod (7 * (ξ * (x : ZMod Q)).val) Q
    have h2 := Nat.div_add_mod (7 * (ξ * (y : ZMod Q)).val) Q
    have hm1 := Nat.mod_lt (7 * (ξ * (x : ZMod Q)).val) hQ_prime.pos
    have hm2 := Nat.mod_lt (7 * (ξ * (y : ZMod Q)).val) hQ_prime.pos
    rw [hbx] at h1
    rw [hby] at h2
    dsimp only [u]
    have h7 : |7 * (((ξ * (x : ZMod Q)).val : ℤ) - ((ξ * (y : ZMod Q)).val : ℤ))| < (Q : ℤ) := by
      rw [abs_lt]; omega
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 7)] at h7
    linarith
  let W : ℤ := (u a1 + u a2 + u a3 + u a4 + u a5 + u a6) - (u b1 + u b2 + u b3 + u b4 + u b5 + u b6)
  have hW_lt : |W| < (Q : ℤ) := by
    have d1 := hu_diff a1 ha1 b1 hb1
    have d2 := hu_diff a2 ha2 b2 hb2
    have d3 := hu_diff a3 ha3 b3 hb3
    have d4 := hu_diff a4 ha4 b4 hb4
    have d5 := hu_diff a5 ha5 b5 hb5
    have d6 := hu_diff a6 ha6 b6 hb6
    have hW_eq : W = (u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3) +
        (u a4 - u b4) + (u a5 - u b5) + (u a6 - u b6) := by dsimp [W]; ring
    rw [hW_eq]
    have htri : |(u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3) +
        (u a4 - u b4) + (u a5 - u b5) + (u a6 - u b6)| ≤
        |u a1 - u b1| + |u a2 - u b2| + |u a3 - u b3| +
        |u a4 - u b4| + |u a5 - u b5| + |u a6 - u b6| := by
      linarith [abs_add_le ((u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3) + (u a4 - u b4) + (u a5 - u b5)) (u a6 - u b6),
        abs_add_le ((u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3) + (u a4 - u b4)) (u a5 - u b5),
        abs_add_le ((u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3)) (u a4 - u b4),
        abs_add_le ((u a1 - u b1) + (u a2 - u b2)) (u a3 - u b3),
        abs_add_le (u a1 - u b1) (u a2 - u b2)]
    omega
  let d : ℤ := (a1 + a2 + a3 + a4 + a5 + a6) - (b1 + b2 + b3 + b4 + b5 + b6)
  have hW_modQ : (W : ZMod Q) = ξ * (d : ZMod Q) := by
    dsimp only [W, d]
    push_cast
    rw [hu_modQ, hu_modQ, hu_modQ, hu_modQ, hu_modQ, hu_modQ,
        hu_modQ, hu_modQ, hu_modQ, hu_modQ, hu_modQ, hu_modQ]
    ring
  have hW_modP : (W : ZMod P) =
      (φ a1 + φ a2 + φ a3 + φ a4 + φ a5 + φ a6) - (φ b1 + φ b2 + φ b3 + φ b4 + φ b5 + φ b6) := by
    dsimp only [W, φ, u]; push_cast; ring
  constructor
  · intro heq
    have hd0 : d = 0 := sub_eq_zero.mpr heq
    have hWQ0 : (W : ZMod Q) = 0 := by rw [hW_modQ, hd0, Int.cast_zero, mul_zero]
    have hdvdQ : (Q : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W Q).mp hWQ0
    have hW0 : W = 0 := by
      rcases hdvdQ with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hkne
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have : (Q : ℤ) ≤ |W| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hQ_prime.pos : (0 : ℤ) < Q)]
          nlinarith
        omega
      simp [hk, hk0]
    have hWP0 : (W : ZMod P) = 0 := by rw [hW0, Int.cast_zero]
    rw [hW_modP] at hWP0
    exact sub_eq_zero.mp hWP0
  · intro heqP
    by_contra hne
    have hd_nz_int : d ≠ 0 := sub_ne_zero.mpr hne
    have h6_mem : ∀ x1 ∈ A'', ∀ x2 ∈ A'', ∀ x3 ∈ A'', ∀ x4 ∈ A'', ∀ x5 ∈ A'', ∀ x6 ∈ A'',
        x1 + x2 + x3 + x4 + x5 + x6 ∈ 6 • A' := by
      intro x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6
      have h6eq : 6 • A' = A' + A' + A' + A' + A' + A' := by
        simp only [succ_nsmul, zero_nsmul, zero_add]
      rw [h6eq]
      exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
        (Finset.add_mem_add (hA''_sub h1) (hA''_sub h2)) (hA''_sub h3)) (hA''_sub h4)) (hA''_sub h5)) (hA''_sub h6)
    have hd_mem : d ∈ D := Finset.mem_sub.mpr
      ⟨_, h6_mem a1 ha1 a2 ha2 a3 ha3 a4 ha4 a5 ha5 a6 ha6,
       _, h6_mem b1 hb1 b2 hb2 b3 hb3 b4 hb4 b5 hb5 b6 hb6, rfl⟩
    have hd_modQ_nz : (d : ZMod Q) ≠ 0 := hd_nz d hd_mem hd_nz_int
    have hW_nz : W ≠ 0 := by
      intro hW0
      rw [hW0, Int.cast_zero] at hW_modQ
      rcases mul_eq_zero.mp hW_modQ.symm with h1 | h2
      · exact hξ_nz h1
      · exact hd_modQ_nz h2
    have hWP0 : (W : ZMod P) = 0 := by rw [hW_modP, heqP, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd W P).mp hWP0
    have hk_nz : k ≠ 0 := by intro hk0; apply hW_nz; simp [hk, hk0]
    have hk_abs : |k| ≤ ((Q / P : ℕ) : ℤ) := by
      have h1 : |k| * (P : ℤ) < (Q : ℤ) := by
        have : |W| = (P : ℤ) * |k| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hP_pos : (0 : ℤ) < P)]
        linarith
      have hnat : k.natAbs * P < Q := by
        have h1' : (k.natAbs : ℤ) * (P : ℤ) < (Q : ℤ) := by simpa [Int.natCast_natAbs] using h1
        exact_mod_cast h1'
      have hdiv : k.natAbs ≤ Q / P := by
        exact (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
      have : (k.natAbs : ℤ) ≤ ((Q / P : ℕ) : ℤ) := by exact_mod_cast hdiv
      simpa [Int.natCast_natAbs] using this
    have hk_mem : k ∈ Kset := by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      rcases lt_or_gt_of_ne hk_nz with hlt | hgt
      · right; rw [abs_of_neg hlt] at hk_abs; omega
      · left; rw [abs_of_pos hgt] at hk_abs; omega
    have hξ_eq : ξ = ((k * (P : ℤ) : ℤ) : ZMod Q) * ((d : ZMod Q))⁻¹ := by
      have h1 : (W : ZMod Q) = ((k * (P : ℤ) : ℤ) : ZMod Q) := by rw [hk]; push_cast; ring
      rw [h1] at hW_modQ
      calc ξ = ξ * ((d : ZMod Q) * ((d : ZMod Q))⁻¹) := by rw [mul_inv_cancel₀ hd_modQ_nz, mul_one]
        _ = (ξ * (d : ZMod Q)) * ((d : ZMod Q))⁻¹ := by ring
        _ = ((k * (P : ℤ) : ℤ) : ZMod Q) * ((d : ZMod Q))⁻¹ := by rw [← hW_modQ]
    apply hξ_good
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_erase.mpr ⟨hd_nz_int, hd_mem⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, hk_mem, hξ_eq.symm⟩

lemma pluennecke_sub_bound {A : Finset ℤ} {K : ℝ} (hA : A.Nonempty)
    (hdbl : ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) (m n : ℕ) :
    (((m • A - n • A).card : ℝ)) ≤ K ^ (m + n) * (A.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A m n
  have hR : (((m • A - n • A).card : ℝ)) ≤
      (((A - A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A - A).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hdbl
  have hpow : (((A - A).card : ℝ) / (A.card : ℝ)) ^ (m + n) ≤ K ^ (m + n) :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hApos.le) hdiv (m + n)
  exact hR.trans (mul_le_mul_of_nonneg_right hpow hApos.le)

end RichIntegerAP


namespace RichIntegerAP

open Finset Filter
open scoped Pointwise Combinatorics.Additive

private lemma reflect_pair {A : Finset ℤ} {P : ℕ} {φ : ℤ → ZMod P}
    (iso : IsFreiman6Iso A φ) {w x y z : ℤ}
    (hw : w∈A) (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (sum : φ w+φ x=φ y+φ z) : w+x=y+z := by
  have h := (iso w hw x hx w hw w hw w hw w hw y hy z hz w hw w hw w hw w hw).mpr
    (by rw [sum])
  omega

private lemma val_injOn {A : Finset ℤ} {P : ℕ} [NeZero P] {φ : ℤ → ZMod P}
    (iso : IsFreiman6Iso A φ) :
    Set.InjOn (fun x => (φ x).val) (A : Set ℤ) := by
  intro x hx y hy h
  have hh : φ x = φ y := by
    have hc := congrArg (fun n : ℕ => (n : ZMod P)) h
    simpa using hc
  have eq := reflect_pair iso hx hx hy hx (by rw [hh])
  omega

private lemma lift_five {A : Finset ℤ} {P : ℕ} [NeZero P] {φ : ℤ → ZMod P}
    (iso : IsFreiman6Iso A φ) {a d : ℕ} (hd : d ≠ 0)
    (hA : ∀ i : Fin 5, a+i.val*d ∈ A.image (fun x => (φ x).val)) :
    ∃ z k : ℤ, k≠0 ∧ ∀ i : Fin 5, z+(i.val:ℤ)*k∈A := by
  classical
  choose g hg hval using fun i => Finset.mem_image.mp (hA i)
  have cast (i : Fin 5) : φ (g i) = (a:ZMod P)+(i.val:ZMod P)*(d:ZMod P) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod P)) (hval i)
    simpa using hc
  have distinct : g 1 ≠ g 0 := by
    intro e
    have e1 := hval 1
    have e0 := hval 0
    rw [e] at e1
    simp at e0 e1
    omega
  have h2 : g 0+g 2=g 1+g 1 := reflect_pair iso (hg _) (hg _) (hg _) (hg _) (by simp [cast]; ring)
  have h3 : g 1+g 3=g 2+g 2 := reflect_pair iso (hg _) (hg _) (hg _) (hg _) (by simp [cast]; ring)
  have h4 : g 2+g 4=g 3+g 3 := reflect_pair iso (hg _) (hg _) (hg _) (hg _) (by simp [cast]; ring)
  refine ⟨g 0,g 1-g 0, sub_ne_zero.mpr distinct, ?_⟩
  intro i
  have e : g 0+(i.val:ℤ)*(g 1-g 0) = g i := by
    fin_cases i
    · change g 0+0*(g 1-g 0)=g 0
      omega
    · change g 0+1*(g 1-g 0)=g 1
      omega
    · change g 0+2*(g 1-g 0)=g 2
      omega
    · change g 0+3*(g 1-g 0)=g 3
      omega
    · change g 0+4*(g 1-g 0)=g 4
      omega
  rw [e]
  exact hg i

/-- Positive normalized additive energy forces a nonconstant five-term progression. -/
theorem rich_energy_forces_AP5 (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ A : Finset ℤ, N≤A.card →
      c*(A.card:ℝ)^3 ≤ (Finset.addEnergy A A : ℝ) →
      ∃ z d : ℤ, d≠0 ∧ ∀ i : Fin 5, z+(i.val:ℤ)*d ∈ A := by
  classical
  let K : ℝ := 4194304/c^10
  let L : ℝ := 168*K^12
  have hk : 0<K := by dsimp [K]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (exists_of_density_nat_atTop 5 (by decide) (1/L) (by positivity))
  obtain ⟨N,hN⟩ := exists_nat_ge ((56*(M:ℝ))/c)
  refine ⟨N+1, ?_⟩
  intro A hcard energy
  have ne := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨B,subB,neB,large,small⟩ := balog_szemeredi_gowers ne hc energy
  obtain ⟨P,pr,_hu,up,C,φ,subC,_neC,many,iso⟩ := ruzsa_modeling_6 neB
  let : NeZero P := ⟨pr.ne_zero⟩
  let S := C.image (fun x => (φ x).val)
  have same : S.card=C.card := Finset.card_image_of_injOn (val_injOn iso)
  have sub : S⊆Finset.range P := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  have enough : M≤C.card := by
    have largeN : 56*(M:ℝ)≤c*(A.card:ℝ) := by
      have hna : (N:ℝ)≤A.card := by exact_mod_cast (show N≤A.card by omega)
      simpa [mul_comm] using (div_le_iff₀ hc).mp (hN.trans hna)
    have many' : (B.card:ℝ)≤7*(C.card:ℝ) := by exact_mod_cast many
    exact_mod_cast (show (M:ℝ)≤C.card by nlinarith)
  have bigP : M≤P := enough.trans (by
    rw [← same]
    simpa using Finset.card_le_card sub)
  have growth := pluennecke_sub_bound neB (K:=K) small 6 6
  have up' : (P:ℝ)≤24*((6 • B - 6 • B).card:ℝ) := by exact_mod_cast up
  have many' : (B.card:ℝ)≤7*(C.card:ℝ) := by exact_mod_cast many
  have upper : (P:ℝ)≤L*(C.card:ℝ) := calc
    _ ≤ 24*((6 • B - 6 • B).card:ℝ) := up'
    _ ≤ 24*(K^12*(B.card:ℝ)) := by gcongr
    _ ≤ 24*(K^12*(7*(C.card:ℝ))) := by gcongr
    _ = L*(C.card:ℝ) := by dsimp [L]; ring
  have dense : 1/L*(P:ℝ)≤S.card := by
    rw [same,div_mul_eq_mul_div,one_mul,div_le_iff₀ hL]
    simpa [mul_comm] using upper
  obtain ⟨a,d,hd,hits⟩ := hM P bigP S sub dense
  obtain ⟨z,k,hkz,hprog⟩ := lift_five iso hd hits
  exact ⟨z,k,hkz, fun i => subB (subC (hprog i))⟩

end RichIntegerAP

namespace HomothetyProjection
open Finset
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- One linear functional detects every nonzero vector in a prescribed finite set. -/
theorem separates_zero (K : Type*) [Field K] [Infinite K] {U : Type*}
    [AddCommGroup U] [Module K U] (S : Finset U) :
    ∃ L : U →ₗ[K] K, ∀ x∈S, x≠0 → L x≠0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases az : a=0
    · refine ⟨L,?_⟩
      intro x hx nz
      exact hL x ((mem_insert.mp hx).resolve_left (fun eq => nz (eq.trans az))) nz
    obtain ⟨G,hG⟩ := Module.Projective.exists_dual_ne_zero K az
    let T := (insert a S).image (fun x => -(L x)/(G x))
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset T
    refine ⟨L+c • G,?_⟩
    intro x hx nz
    change L x + c * G x≠0
    by_cases gx : G x=0
    · have xa : x≠a := fun eq => hG (eq ▸ gx)
      simpa [gx] using hL x ((mem_insert.mp hx).resolve_left xa) nz
    · intro zero
      have eq : c = -(L x)/(G x) := (eq_div_iff gx).mpr (by linear_combination zero)
      exact hc (eq ▸ mem_image_of_mem _ hx)

end HomothetyProjection

namespace HomothetyProjection
open Finset
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A finite rational vector configuration has an integer model preserving and
reflecting all sums of any prescribed fixed length. Using zero as padding
recovers shorter relations. No global map from the vector space to ℤ is needed. -/
theorem integer_model (A : Finset V) (m : ℕ) :
    ∃ f : V→ℤ, f 0=0 ∧ Set.InjOn f (↑A : Set V) ∧
      ∀ a b : Fin m→V, (∀ i, a i=0 ∨ a i∈A) → (∀ i, b i=0 ∨ b i∈A) →
        (((∑ i,f (a i)) = ∑ i,f (b i)) ↔ ((∑ i,a i) = ∑ i,b i)) := by
  classical
  let X := insert 0 A
  let tuples : Finset (Fin m → ↥X) := univ
  let total := fun t : Fin m→↥X => ∑ i, (t i : V)
  let Y := X ∪ tuples.image total
  let Z := (Y ×ˢ Y).image (fun t => t.1-t.2)
  obtain ⟨L,hh⟩ := separates_zero ℚ Z
  have inj : Set.InjOn L ↑Y := by
    intro x hx y hy eq
    by_contra ne
    have mem : x-y∈Z := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    exact hh _ mem (sub_ne_zero.mpr ne) (by simp [eq])
  let D := ∏ x∈X,(L x).den
  have pos : 0<D := Finset.prod_pos (fun x _ => (L x).den_pos)
  have nonzero : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have integral (x : V) (hx : x∈X) : ∃ z : ℤ, (z:ℚ)=(D:ℚ)*L x := by
    have divides : (L x).den ∣ D := Finset.dvd_prod_of_mem (fun x => (L x).den) hx
    obtain ⟨t,ht⟩ := divides
    refine ⟨(t:ℤ)*(L x).num,?_⟩
    rw [ht, Nat.cast_mul]
    push_cast
    have den : ((L x).den : ℚ) ≠ 0 := by exact_mod_cast (L x).den_ne_zero
    have h : ((L x).num : ℚ) = L x * (L x).den := (div_eq_iff den).mp (L x).num_div_den
    rw [h]
    ring
  let f := fun x : V => if h : x∈X then (integral x h).choose else 0
  have spec {x : V} (hx : x∈X) : (f x : ℚ)=D*L x := by
    dsimp only [f]; rw [dif_pos hx]; exact (integral x hx).choose_spec
  have zero : f 0=0 := by
    have h := spec (show (0:V)∈X from mem_insert_self ..)
    simpa using h
  refine ⟨f,zero,?_,?_⟩
  · intro x hx y hy eq
    have xX : x∈X := mem_insert_of_mem hx
    have yX : y∈X := mem_insert_of_mem hy
    have e := congrArg (fun u : ℤ => (u:ℚ)) eq
    change (f x : ℚ)=(f y : ℚ) at e
    rw [spec xX,spec yX] at e
    exact inj (mem_union_left _ xX) (mem_union_left _ yX) (mul_left_cancel₀ nonzero e)
  · intro a b ha hb
    have mem (t : Fin m→V) (ht : ∀ i,t i=0 ∨ t i∈A) : ∀ i,t i∈X :=
      fun i => mem_insert.mpr (ht i)
    have sumY (t : Fin m→V) (ht : ∀ i,t i=0 ∨ t i∈A) : (∑i,t i)∈Y := by
      apply mem_union_right
      exact mem_image.mpr ⟨fun i => ⟨t i,mem t ht i⟩,mem_univ _,rfl⟩
    have castSum (t : Fin m→V) (ht : ∀ i,t i=0 ∨ t i∈A) :
        ((∑ i,f (t i) : ℤ) : ℚ)=D*L (∑i,t i) := by
      rw [Int.cast_sum,map_sum,Finset.mul_sum]
      exact sum_congr rfl (fun i _ => spec (mem t ht i))
    constructor
    · intro e
      have z := congrArg (fun u : ℤ => (u:ℚ)) e
      change ((∑i,f (a i) : ℤ):ℚ)=((∑i,f (b i) : ℤ):ℚ) at z
      rw [castSum a ha,castSum b hb] at z
      exact inj (sumY a ha) (sumY b hb) (mul_left_cancel₀ nonzero z)
    · intro e
      have z : ((∑i,f (a i) : ℤ):ℚ)=((∑i,f (b i) : ℤ):ℚ) := by rw [castSum a ha,castSum b hb,e]
      exact_mod_cast z

end HomothetyProjection

/-! Counting rich translations by additive energy. -/

namespace TranslationEnergy
open Finset
open scoped Pointwise Combinatorics.Additive Classical

variable {V : Type*} [AddCommGroup V]

private noncomputable def diffs (S : Finset V) (z : V) :=
  (S ×ˢ S).filter (fun p => p.1 - p.2 = z)

private lemma energy_differences (S T D : Finset V)
    (hs : ∀ x∈S, ∀ y∈S, x-y∈D) :
    S.addEnergy T = ∑ z ∈ D, (diffs S z).card * (diffs T z).card := by
  classical
  let Q := ((S ×ˢ S) ×ˢ (T ×ˢ T)).filter (fun p => p.1.1+p.2.1=p.1.2+p.2.2)
  change Q.card = _
  have mapD (q : (V×V)×(V×V)) (hq : q∈Q) : q.1.1-q.1.2∈D := by
    have h := mem_product.mp (mem_product.mp (mem_filter.mp hq).1).1
    exact hs _ h.1 _ h.2
  rw [card_eq_sum_card_fiberwise mapD]
  apply sum_congr rfl
  intro z _
  rw [←card_product]
  apply card_bij (fun q _ => (q.1,q.2.swap))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    simp [Q,diffs] at h ⊢
    grind
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ _ h
    simpa only [Prod.mk.injEq,Prod.swap_prod_mk, and_comm, and_left_comm,and_assoc] using h
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    refine ⟨((a,b),(d,c)),?_,rfl⟩
    simp [Q,diffs] at h ⊢
    grind

theorem mixed_energy (S T : Finset V) :
    (S.addEnergy T)^2 ≤ S.addEnergy S * T.addEnergy T := by
  classical
  let D := (S-S) ∪ (T-T)
  have hs (x) (hx:x∈S) (y) (hy:y∈S) : x-y∈D := mem_union_left _ (sub_mem_sub hx hy)
  have ht (x) (hx:x∈T) (y) (hy:y∈T) : x-y∈D := mem_union_right _ (sub_mem_sub hx hy)
  rw [energy_differences S T D hs,energy_differences S S D hs,energy_differences T T D ht]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq (R:=ℕ) D
    (fun d => (diffs S d).card) (fun d => (diffs T d).card)

theorem energy_le_cube (S : Finset V) : S.addEnergy S ≤ S.card^3 := by
  classical
  change (((S×ˢS)×ˢ(S×ˢS)).filter _).card ≤ _
  have h := card_le_card_of_injOn (t:=S×ˢ(S×ˢS))
    (s:=((S×ˢS)×ˢ(S×ˢS)).filter (fun p => p.1.1+p.2.1=p.1.2+p.2.2))
    (fun q => (q.1.1,q.1.2,q.2.1)) (by simp [Set.MapsTo]; grind)
    (by intro q hq r hr e; simp at hq hr; rcases q with ⟨⟨_,_⟩,_,_⟩; rcases r with ⟨⟨_,_⟩,_,_⟩; simp_all)
  simpa [card_product,pow_succ,mul_assoc] using h

theorem translations_energy (X T C : Finset V) {n : ℕ} (sizeX : X.card≤n) (sizeC : C.card≤n)
    (posN : 0<n) {η : ℝ} (η0 : 0≤η)
    (density : η*(n:ℝ)^2 ≤ ((X×ˢT).filter (fun p => p.1+p.2∈C)).card) :
    η^4*(n:ℝ)^3 ≤ T.addEnergy T := by
  let edges := ((X×ˢT).filter (fun p => p.1+p.2∈C)).card
  have e1 : (edges:ℝ)^2 ≤ (C.card:ℝ) * X.addEnergy T := by
    exact_mod_cast card_sq_le_card_mul_addEnergy X T C
  have e2 : (X.addEnergy T : ℝ)^2 ≤ (X.addEnergy X : ℝ)*T.addEnergy T := by
    exact_mod_cast mixed_energy X T
  have e3 : (X.addEnergy X : ℝ) ≤ (n:ℝ)^3 := by
    exact_mod_cast (energy_le_cube X).trans (Nat.pow_le_pow_left sizeX _)
  have e4 : (edges:ℝ)^2 ≤ (n:ℝ)*X.addEnergy T := e1.trans (by gcongr)
  change η*(n:ℝ)^2 ≤ (edges:ℝ) at density
  have e5 : (η*(n:ℝ)^2)^2 ≤ (n:ℝ)*X.addEnergy T :=
    (pow_le_pow_left₀ (by positivity) density 2).trans e4
  have endBound : ((η*(n:ℝ)^2)^2)^2 ≤ (n:ℝ)^2*((n:ℝ)^3*T.addEnergy T) := by
    calc
      _ ≤ ((n:ℝ)*X.addEnergy T)^2 := pow_le_pow_left₀ (by positivity) e5 2
      _ = (n:ℝ)^2*(X.addEnergy T:ℝ)^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_right e3 (by positivity))) (by positivity)
  have hn : 0<(n:ℝ) := by exact_mod_cast posN
  apply (mul_le_mul_iff_left₀ (pow_pos hn 5)).mp
  linarith only [endBound]

end TranslationEnergy
namespace TranslationEnergy
open Finset
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℚ V]

omit [Module ℚ V] in
private theorem ap5_contradiction {Y : Finset V} {f : V→ℤ}
    (cap : ∀ p q : V, (Y.filter (fun x => x∈line[ℝ,p,q])).card ≤ 4)
    (reflects : ∀ a∈Y, ∀ b∈Y, ∀ c∈Y, ∀ d∈Y, f a+f b=f c+f d → a+b=c+d)
    {z d : ℤ} (nz : d≠0) (ap : ∀ i : Fin 5,z+(i.val:ℤ)*d∈Y.image f) : False := by
  choose v hv he using (fun i => mem_image.mp (ap i))
  have distinct : Function.Injective v := by
    intro i j eq
    have ev := congrArg f eq
    rw [he,he] at ev
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ nz (add_left_cancel ev)
  have next (i j k : Fin 5) (mid : (i.val:ℤ)+k.val=j.val+j.val) :
      v i+v k=v j+v j := by
    apply reflects _ (hv i) _ (hv k) _ (hv j) _ (hv j)
    simp only [he]
    linear_combination mid * d
  have h2 := next 0 1 2 (by decide)
  have h3 := next 1 2 3 (by decide)
  have h4 := next 2 3 4 (by decide)
  have onL (i : Fin 5) : v i∈line[ℝ,v 0,v 1] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(i.val:ℝ),?_⟩
    rw [AffineMap.lineMap_apply_module']
    fin_cases i
    · simp
    · simp
    · change (2:ℝ) • (v 1-v 0)+v 0=v 2
      rw [show (2:ℝ)=1+1 by norm_num,add_smul,one_smul]
      abel_nf at h2 ⊢
      grind
    · change (3:ℝ) • (v 1-v 0)+v 0=v 3
      rw [show (3:ℝ)=1+1+1 by norm_num,add_smul,add_smul,one_smul]
      grind
    · change (4:ℝ) • (v 1-v 0)+v 0=v 4
      rw [show (4:ℝ)=1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
      grind
  have big := card_le_card_of_injOn (s:=(univ : Finset (Fin 5)))
    (t:=Y.filter fun x => x∈line[ℝ,v 0,v 1]) v
    (fun i _ => mem_filter.mpr ⟨hv i,onL i⟩) distinct.injOn
  have bound := cap (v 0) (v 1)
  simp at big
  omega

/-- Sufficiently many rich translations force five collinear offsets. -/
theorem sparse (energyAP : ∀ c : ℝ, 0<c → ∃ M : ℕ, ∀ A : Finset ℤ, M≤A.card →
    c*(A.card:ℝ)^3 ≤ (A.addEnergy A:ℝ) →
    ∃ z d : ℤ, d≠0 ∧ ∀ i : Fin 5, z+(i.val:ℤ)*d∈A)
    (θ : ℝ) (θ0 : 0<θ) : ∃ N : ℕ, ∀ n : ℕ, N≤n →
    ∀ X Z Y : Finset V, X.card≤n → Z.card≤n → Y.card≤n →
      (∀ p q : V, (Y.filter (fun x => x∈line[ℝ,p,q])).card ≤ 4) →
      θ*(n:ℝ) ≤ Y.card →
      (∀ y∈Y, θ*(n:ℝ) ≤ (X.filter (fun x => x+y∈Z)).card) → False := by
  classical
  obtain ⟨M,ap⟩ := energyAP ((θ^2)^4) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge ((M:ℝ)/θ)
  refine ⟨N+1,?_⟩
  intro n hn X Z Y sx sz sy capped dense rich
  let A := X ∪ Z ∪ Y
  have subX : X⊆A := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  have subZ : Z⊆A := fun _ hz => mem_union_left _ (mem_union_right _ hz)
  have subY : Y⊆A := fun _ hy => mem_union_right _ hy
  obtain ⟨f,f0,inj,iso⟩ := HomothetyProjection.integer_model A 2
  have two {a b c d : V} (ha:a=0 ∨ a∈A) (hb:b=0 ∨ b∈A)
      (hc:c=0 ∨ c∈A) (hd:d=0 ∨ d∈A) : f a+f b=f c+f d ↔ a+b=c+d := by
    have h := iso ![a,b] ![c,d] (by intro i; fin_cases i <;> first | exact ha | exact hb)
      (by intro i; fin_cases i <;> first | exact hc | exact hd)
    simpa [Fin.sum_univ_two] using h
  let E := ((X.image f)×ˢ(Y.image f)).filter (fun p => p.1+p.2∈Z.image f)
  let I := (Y ×ˢ X).filter (fun p => p.2+p.1∈Z)
  have count : I.card ≤ E.card := by
    apply card_le_card_of_injOn (fun p => (f p.2,f p.1))
    · rintro ⟨y,x⟩ h
      obtain ⟨hm,hz⟩ := mem_filter.mp h
      obtain ⟨hy,hx⟩ := mem_product.mp hm
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,?_⟩
      have eq := (two (.inr (subX hx)) (.inr (subY hy)) (.inr (subZ hz)) (.inl rfl)).mpr (add_zero _).symm
      exact mem_image.mpr ⟨x+y,hz,by simpa [f0] using eq.symm⟩
    · rintro ⟨y,x⟩ h ⟨y',x'⟩ h' eq
      obtain ⟨hy,hx⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨hy',hx'⟩ := mem_product.mp (mem_filter.mp h').1
      exact Prod.ext (inj (subY hy) (subY hy') (congrArg Prod.snd eq))
        (inj (subX hx) (subX hx') (congrArg Prod.fst eq))
  have fibers : I.card = ∑ y∈Y,(X.filter (fun x => x+y∈Z)).card := by
    rw [card_eq_sum_card_fiberwise (t:=Y) (f:=Prod.fst)
      (fun x (hx:x∈I) => (mem_product.mp (mem_filter.mp hx).1).1)]
    refine sum_congr rfl (fun y hy => ?_)
    apply card_bij (fun p _ => p.2)
    · rintro ⟨v,x⟩ h
      simp [I] at h ⊢
      grind
    · rintro ⟨v,x⟩ h ⟨w,x'⟩ h' eq
      simp [I] at h h' eq ⊢
      grind
    · intro x hx
      exact ⟨(y,x),by simpa [I,hy] using hx,rfl⟩
  have num : θ^2*(n:ℝ)^2 ≤ (I.card:ℝ) := calc
    _ = (θ*(n:ℝ))*(θ*n) := by ring
    _ ≤ (Y.card:ℝ)*(θ*n) := by gcongr
    _ = ∑ _ ∈ Y, θ*n := by simp
    _ ≤ ∑ y ∈ Y, ((X.filter (fun x => x+y∈Z)).card:ℝ) := sum_le_sum rich
    _ = _ := by rw [fibers]; push_cast; rfl
  have cY : (Y.image f).card=Y.card := card_image_of_injOn (inj.mono subY)
  have energ := translations_energy (X.image f) (Y.image f) (Z.image f)
    (card_image_le.trans sx) (card_image_le.trans sz) (show 0<n by omega)
    (sq_nonneg θ) (num.trans (by
      exact_mod_cast (show I.card ≤ _ by convert! count using 2; ext p; simp [E])))
  have large : M≤(Y.image f).card := by
    rw [cY]
    have nN : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
    have := (div_le_iff₀ θ0).mp (hN.trans nN)
    exact_mod_cast (show (M:ℝ) ≤ Y.card by linarith)
  have energ2 : (θ^2)^4*(n:ℝ)^3 ≤ ((Y.image f).addEnergy (Y.image f):ℝ) := by
    convert! energ using 2
    unfold Finset.addEnergy
    congr 1
    ext p
    simp
  have e := ap (Y.image f) large (le_trans (b:=(θ^2)^4*(n:ℝ)^3) (by rw [cY]; gcongr) energ2)
  obtain ⟨z,d,nz,hit⟩ := e
  exact ap5_contradiction capped (fun _ ha _ hb _ hc _ hd =>
    (two (.inr (subY ha)) (.inr (subY hb)) (.inr (subY hc)) (.inr (subY hd))).mp) nz hit
end TranslationEnergy

namespace IntercalateLift

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The third coordinate is one on each original point, so affine
combinations become literal vector combinations in homogeneous coordinates. -/
def homogenize (p : V) : V × ℝ := (p, 1)

private theorem homogenize_lineMap (p q : V) (t : ℝ) :
    homogenize (AffineMap.lineMap p q t) = (1-t) • homogenize p + t • homogenize q := by
  ext1
  · exact AffineMap.lineMap_apply_module _ _ _
  · change 1 = (1-t)*1+t*1
    ring

/-- A point in the pencil through z lifts to a signed representative of
its two endpoints, differing by two copies of the center. -/
def signedPoint (a b : V) (t : ℝ) : V × ℝ :=
  (1-t) • homogenize a - t • homogenize b

theorem plus_center (a b z : V) (t : ℝ) (hz : z = AffineMap.lineMap a b t) :
    signedPoint a b t + homogenize z = (2*(1-t)) • homogenize a := by
  rw [hz, homogenize_lineMap]
  unfold signedPoint
  module

theorem minus_center (a b z : V) (t : ℝ) (hz : z = AffineMap.lineMap a b t) :
    signedPoint a b t - homogenize z = (-2*t) • homogenize b := by
  rw [hz, homogenize_lineMap]
  unfold signedPoint
  module

/-- The direction of the sum of two lifted vertices represents the
intersection of the two crossed chords whenever these lines are distinct. -/
theorem sum_cross_chords (a b c d z : V) (t u : ℝ)
    (h : z = AffineMap.lineMap a b t) (h' : z = AffineMap.lineMap c d u) :
    let s := signedPoint a b t + signedPoint c d u
    s = (2*(1-t)) • homogenize a + (-2*u) • homogenize d ∧
    s = (2*(1-u)) • homogenize c + (-2*t) • homogenize b := by
  dsimp only
  constructor
  · rw [← plus_center a b z t h, ← minus_center c d z u h']
    abel
  · rw [← plus_center c d z u h', ← minus_center a b z t h]
    abel

/-- Recentring a homogeneous sum at any point of its supporting line
produces an ordinary point of that line, even if the last coordinate is zero. -/
private theorem recentered_mem (L : AffineSubspace ℝ V) {a b x : V}
    (ha : a ∈ L) (hb : b ∈ L) (hx : x ∈ L) (r t : ℝ) :
    let s := r • homogenize a + t • homogenize b
    s.1 + (1-s.2) • x ∈ L := by
  change r • a + t • b + (1-(r*1+t*1)) • x ∈ L
  have he : r • a + t • b + (1-(r*1+t*1)) • x =
      (r • (a-x) + t • (b-x)) +ᵥ x := by
    rw [vadd_eq_add]
    module
  rw [he]
  apply L.vadd_mem_of_mem_direction _ hx
  exact L.direction.add_mem (L.direction.smul_mem _ (L.vsub_mem_direction ha hx))
    (L.direction.smul_mem _ (L.vsub_mem_direction hb hx))

/-- The sum represents the actual finite intersection of the crossed chords
(with a nonzero scale under the ordinary distinctness of a Pasch). -/
theorem sum_at_intersection (a b c d z x : V) (t u : ℝ)
    (h : z = AffineMap.lineMap a b t) (h' : z = AffineMap.lineMap c d u)
    (hx : x ∈ line[ℝ,a,d]) (hx' : x ∈ line[ℝ,c,b])
    (lines : line[ℝ,a,d] ≠ line[ℝ,c,b]) :
    let s := signedPoint a b t + signedPoint c d u
    s = s.2 • homogenize x := by
  let s := signedPoint a b t + signedPoint c d u
  change s = s.2 • homogenize x
  have hcross := sum_cross_chords a b c d z t u h h'
  let p := s.1 + (1-s.2) • x
  have hp : p ∈ line[ℝ,a,d] := by
    dsimp only [p,s]
    rw [hcross.1]
    exact recentered_mem _ (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _) hx _ _
  have hp' : p ∈ line[ℝ,c,b] := by
    dsimp only [p,s]
    rw [hcross.2]
    exact recentered_mem _ (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _) hx' _ _
  have he : p = x := by
    by_contra hn
    exact lines ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp hx hn).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp' hx' hn))
  ext1
  · change s.1 = s.2 • x
    dsimp only [p] at he
    linear_combination (norm := module) he
  · exact (mul_one s.2).symm
end IntercalateLift

namespace FiberGraph

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def vertices (M : Finset (α × β × γ)) (z : γ) : Finset (α × β) :=
  (M.filter (fun e => e.2.2 = z)).image (fun e => (e.1, e.2.1))

theorem mem_vertices {M : Finset (α × β × γ)} {z : γ} {a : α} {b : β} :
    (a,b) ∈ vertices M z ↔ (a,b,z) ∈ M := by
  constructor
  · intro he
    obtain ⟨⟨a',b',z'⟩, hh, heq⟩ := Finset.mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨hm,heqz⟩ := Finset.mem_filter.mp hh
    change z' = z at heqz
    subst z
    exact hm
  · intro hm
    exact Finset.mem_image.mpr ⟨(a,b,z),Finset.mem_filter.mpr ⟨hm,rfl⟩,rfl⟩

/-- The partial Latin condition makes the z-fiber a matching on either side. -/
theorem matching_fst (M : Finset (α × β × γ)) (z : γ)
    [SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint M] :
    Set.InjOn Prod.fst (vertices M z : Set (α × β)) := by
  rintro ⟨a,b⟩ hp ⟨a',b'⟩ hq (he : a = a')
  subst a'
  exact Prod.ext rfl (SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint.inj₁
    (mem_vertices.mp hp) (mem_vertices.mp hq))

theorem matching_snd (M : Finset (α × β × γ)) (z : γ)
    [SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint M] :
    Set.InjOn Prod.snd (vertices M z : Set (α × β)) := by
  rintro ⟨a,b⟩ hp ⟨a',b'⟩ hq (he : b = b')
  subst b'
  exact Prod.ext (SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint.inj₀
    (mem_vertices.mp hp) (mem_vertices.mp hq)) rfl

end FiberGraph

namespace IntercalateTranslation

open scoped Classical
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles FiberGraph IntercalateLift

/-- Points from distinct colors are distinct as points of the affine plane. -/
private theorem sep {A B : Finset ℝ²} (h : Disjoint A B) (a : A) (b : B) :
    (a : ℝ²) ≠ (b : ℝ²) := fun he => Finset.disjoint_left.mp h a.property (he ▸ b.property)

private theorem crossed_lines_ne {A B C : Finset ℝ²} (dAB : Disjoint A B)
    (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cap : ∀ p q : ℝ², ((A ∪ B ∪ C).filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4)
    (a c : A) (b d : B) (w : C) (hac : a ≠ c) (hbd : b ≠ d)
    (hw : (w:ℝ²) ∈ line[ℝ,(a:ℝ²),(d:ℝ²)]) :
    line[ℝ,(a:ℝ²),(d:ℝ²)] ≠ line[ℝ,(c:ℝ²),(b:ℝ²)] := by
  classical
  intro he
  let L := line[ℝ,(a:ℝ²),(d:ℝ²)]
  let V := (A ∪ B ∪ C).filter (fun p => p ∈ L)
  have ha : (a:ℝ²) ∈ V := Finset.mem_filter.mpr
    ⟨by simp [a.property],left_mem_affineSpan_pair ..⟩
  have hc : (c:ℝ²) ∈ V := Finset.mem_filter.mpr
    ⟨by simp [c.property],by dsimp [L]; rw [he]; exact left_mem_affineSpan_pair ..⟩
  have hb : (b:ℝ²) ∈ V := Finset.mem_filter.mpr
    ⟨by simp [b.property],by dsimp [L]; rw [he]; exact right_mem_affineSpan_pair ..⟩
  have hd : (d:ℝ²) ∈ V := Finset.mem_filter.mpr
    ⟨by simp [d.property],right_mem_affineSpan_pair ..⟩
  have hww : (w:ℝ²) ∈ V := Finset.mem_filter.mpr ⟨by simp [w.property],hw⟩
  let T : Finset ℝ² := {(a:ℝ²),(c:ℝ²),(b:ℝ²),(d:ℝ²),(w:ℝ²)}
  have hsub : T ⊆ V := by
    simpa only [T,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro ha ⟨hc,hb,hd,hww⟩
  have hcard : T.card = 5 := by
    simp [T, Subtype.coe_ne_coe.mpr hac, Subtype.coe_ne_coe.mpr hbd,
      sep dAB a b, sep dAB a d, sep dAC a w, sep dAB c b,
      sep dAB c d, sep dAC c w, sep dBC b w, sep dBC d w]
  have hc' := (Finset.card_le_card hsub).trans (cap a d)
  omega

end IntercalateTranslation

namespace TwoAnchors
open SimpleGraph.TripartiteFromTriangles
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def Pasch (M : Finset (α × β × γ)) (t s : α × β × γ) : Prop :=
  t.1 ≠ s.1 ∧ t.2.1 ≠ s.2.1 ∧ t.2.2 ≠ s.2.2 ∧
  (s.1,t.2.1,s.2.2) ∈ M ∧ (t.1,s.2.1,s.2.2) ∈ M ∧ (s.1,s.2.1,t.2.2) ∈ M

noncomputable def mates (M : Finset (α × β × γ)) (t : α × β × γ) : Finset (α × β × γ) :=
  Finset.univ.filter (Pasch M t)

private theorem mem_mates {M : Finset (α × β × γ)} {t s : α × β × γ} :
    s ∈ mates M t ↔ Pasch M t s := by simp [mates]

private theorem mate_injA (M : Finset (α × β × γ)) [ExplicitDisjoint M] (t : α × β × γ) :
    Set.InjOn Prod.fst (mates M t : Set (α × β × γ)) := by
  rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hq (he : x=x')
  subst x'
  obtain ⟨_,_,_,hx,_,hy⟩ := mem_mates.mp hp
  obtain ⟨_,_,_,hx',_,hy'⟩ := mem_mates.mp hq
  exact Prod.ext rfl (Prod.ext (ExplicitDisjoint.inj₁ hy hy') (ExplicitDisjoint.inj₂ hx hx'))

private theorem mate_injZ (M : Finset (α × β × γ)) [ExplicitDisjoint M] (t : α × β × γ) :
    Set.InjOn (fun e => e.2.2) (mates M t : Set (α × β × γ)) := by
  rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hq (he : z=z')
  subst z'
  obtain ⟨_,_,_,hx,hy,_⟩ := mem_mates.mp hp
  obtain ⟨_,_,_,hx',hy',_⟩ := mem_mates.mp hq
  exact Prod.ext (ExplicitDisjoint.inj₀ hx hx') (Prod.ext (ExplicitDisjoint.inj₁ hy hy') rfl)

private theorem requests_le (M D : Finset (α × β × γ))
    (config : ∀ e ∈ D, e ∉ M ∧ ∃ x y w,
      (e.1,e.2.1,w) ∈ M ∧ (x,e.2.1,e.2.2) ∈ M ∧
      (e.1,y,e.2.2) ∈ M ∧ (x,y,w) ∈ M) :
    D.card ≤ ∑ t ∈ M, (mates M t).card := by
  classical
  let out (t s : α × β × γ) := (t.1,t.2.1,s.2.2)
  let U (t : α × β × γ) := (mates M t).image (out t)
  have hs : D ⊆ M.biUnion U := by
    rintro ⟨a,b,z⟩ he
    obtain ⟨hh,x,y,w,ht,hx,hy,hw⟩ := config _ he
    apply Finset.mem_biUnion.mpr
    refine ⟨(a,b,w),ht,Finset.mem_image.mpr ⟨(x,y,z),mem_mates.mpr ?_,rfl⟩⟩
    exact ⟨fun e => hh ((show a=x from e).symm ▸ hx),fun e => hh ((show b=y from e).symm ▸ hy),
      fun e => hh ((show w=z from e) ▸ ht),hx,hy,hw⟩
  exact (Finset.card_le_card hs).trans ((Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))

noncomputable def anchorChoices (M : Finset (α × β × γ)) (t : α × β × γ) : Finset (α × γ) :=
  (mates M t).image Prod.fst ×ˢ (mates M t).image (fun e => e.2.2)

noncomputable def anchored (M : Finset (α × β × γ)) (q : α × γ) :=
  M.filter (fun t => q ∈ anchorChoices M t)

theorem anchored_subset (M : Finset (α × β × γ)) (q : α × γ) : anchored M q ⊆ M :=
  Finset.filter_subset _ _

theorem witnesses {M : Finset (α × β × γ)} {q : α × γ} {t : α × β × γ}
    (h : t ∈ anchored M q) :
    t ∈ M ∧ (∃ p, Pasch M t p ∧ p.1 = q.1) ∧ (∃ p, Pasch M t p ∧ p.2.2 = q.2) := by
  simpa only [anchored,Finset.mem_filter,anchorChoices,Finset.mem_product,
    Finset.mem_image,mem_mates] using h

private theorem card_choices (M : Finset (α × β × γ)) [ExplicitDisjoint M] (t : α × β × γ) :
    (anchorChoices M t).card = (mates M t).card^2 := by
  rw [anchorChoices,Finset.card_product,Finset.card_image_of_injOn (mate_injA M t),
    Finset.card_image_of_injOn (mate_injZ M t),sq]

/-- The two anchors are sampled independently. For a triple with h
completions there are h choices of each anchor, not merely h joint choices. -/
theorem independent_anchors (M D : Finset (α × β × γ)) [ExplicitDisjoint M]
    (n : ℕ) (hn : 0 < n) (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) (η : ℝ) (hη : 0 < η) (hd : η*(n:ℝ)^3 ≤ D.card)
    (config : ∀ e ∈ D, e ∉ M ∧ ∃ x y w,
      (e.1,e.2.1,w) ∈ M ∧ (x,e.2.1,e.2.2) ∈ M ∧
      (e.1,y,e.2.2) ∈ M ∧ (x,y,w) ∈ M) :
    ∃ q : α × γ, η^2*(n:ℝ)^2 ≤ (anchored M q).card := by
  classical
  have hM : M.card ≤ n^2 := by
    let f (t : α × β × γ) := (t.1,t.2.1)
    have hi : Set.InjOn f (M : Set (α × β × γ)) := by
      rintro ⟨a,b,c⟩ hp ⟨a',b',c'⟩ hq he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Prod.ext rfl (Prod.ext rfl (ExplicitDisjoint.inj₂ hp hq))
    have hh := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hi
    rw [Finset.card_univ,Fintype.card_prod] at hh
    simpa [sq] using hh.trans (Nat.mul_le_mul ha hb)
  let U (q : α × γ) := M.filter (fun t => q ∈ anchorChoices M t)
  have count : (∑ q, (U q).card) = ∑ t ∈ M, (mates M t).card^2 := by
    simp only [U,Finset.card_filter]
    rw [Finset.sum_comm]
    simp [← card_choices]
  have dpos : 0 < D.card := by exact_mod_cast ((show 0<η*(n:ℝ)^3 by positivity).trans_le hd)
  obtain ⟨e,he⟩ := Finset.card_pos.mp dpos
  have hhD := requests_le M D config
  have cs : D.card ^ 2 ≤ n^2*(∑ q, (U q).card) := by
    rw [count]
    exact (Nat.pow_le_pow_left hhD _).trans ((sq_sum_le_card_mul_sum_sq).trans
      (Nat.mul_le_mul_right _ hM))
  have cs' : (D.card:ℝ)^2 ≤ (n:ℝ)^2*∑ q, ((U q).card:ℝ) := by exact_mod_cast cs
  have htotal : η^2*(n:ℝ)^4 ≤ ∑ q, ((U q).card:ℝ) := by
    apply (le_of_mul_le_mul_left (a := (n:ℝ)^2) · (by positivity))
    calc
      _ = (η*(n:ℝ)^3)^2 := by ring
      _ ≤ (D.card:ℝ)^2 := by gcongr
      _ ≤ _ := cs'
  have hw : (Finset.univ : Finset (α × γ)).card • (η^2*(n:ℝ)^2) ≤ ∑ q, ((U q).card:ℝ) := by
    rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
    calc
      _ ≤ ((n:ℝ)*n)*(η^2*(n:ℝ)^2) := by gcongr
      _ = η^2*(n:ℝ)^4 := by ring
      _ ≤ _ := htotal
  obtain ⟨q,_,hq⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (α × γ)))
    (f := fun _ => η^2*(n:ℝ)^2) (g := fun q => ((U q).card:ℝ))
    ⟨(e.1,e.2.2),Finset.mem_univ _⟩ (by simpa only [Finset.sum_const] using hw)
  exact ⟨q,hq⟩
end TwoAnchors

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles IntercalateLift TwoAnchors

private theorem extend_fiber_weights {ι κ : Type*} (f : ι → κ)
    (P : Finset ι) (h : Set.InjOn f (P : Set ι)) (r : ι → ℝ)
    (hr : ∀ p ∈ P, r p ≠ 0) :
    ∃ R : κ → ℝ, (∀ a, R a ≠ 0) ∧ ∀ p ∈ P, R (f p) = r p := by
  classical
  let existsAt (a : κ) := ∃ p, p ∈ P ∧ f p = a
  let R (a : κ) := if ha : existsAt a then r ha.choose else 1
  refine ⟨R,?_,?_⟩
  · intro a
    by_cases ha : existsAt a
    · simpa [R,ha] using hr _ ha.choose_spec.1
    · simp [R,ha]
  · intro p hp
    have he : existsAt (f p) := ⟨p,hp,rfl⟩
    rw [show R (f p) = r he.choose by simp [R,he]]
    exact congrArg r (h he.choose_spec.1 hp he.choose_spec.2)

/-- One fixed anchor calibrates the two homogeneous coefficients on every
present triple having an opposite Pasch corner above that anchor. -/
theorem anchor_weights {A B C : Finset ℝ²} (dAB : Disjoint A B)
    (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cap : ∀ p q : ℝ², ((A ∪ B ∪ C).filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4)
    (M : Finset (A × B × C)) [ExplicitDisjoint M] (z : C)
    (onLine : ∀ e ∈ M, (e.2.2:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]) :
    ∃ R : A → ℝ, ∃ T : B → ℝ, (∀ a, R a ≠ 0) ∧ (∀ b, T b ≠ 0) ∧
      ∀ t ∈ M, ∀ s, Pasch M t s → s.2.2 = z → ∃ k : ℝ,
      R t.1 • homogenize (t.1:ℝ²) + T t.2.1 • homogenize (t.2.1:ℝ²) =
        k • homogenize (t.2.2:ℝ²) := by
  classical
  let V := FiberGraph.vertices M z
  have param (p : A × B) (hp : p ∈ V) :
      ∃ q : ℝ, AffineMap.lineMap (p.1:ℝ²) (p.2:ℝ²) q = (z:ℝ²) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (onLine (p.1,p.2,z) (FiberGraph.mem_vertices.mp hp))
  let u (p : A × B) := if hp : p ∈ V then (param p hp).choose else 0
  have hu (p : A × B) (hp : p ∈ V) :
      (z:ℝ²) = AffineMap.lineMap (p.1:ℝ²) (p.2:ℝ²) (u p) := by
    simpa only [u,dif_pos hp] using (param p hp).choose_spec.symm
  have nzR (p : A × B) (hp : p ∈ V) : 2*(1-u p) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro h
    have hc := hu p hp
    rw [show u p = 1 by linarith,AffineMap.lineMap_apply_one] at hc
    exact sep dBC _ _ hc.symm
  have nzT (p : A × B) (hp : p ∈ V) : -2*u p ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro h
    have hc := hu p hp
    rw [h,AffineMap.lineMap_apply_zero] at hc
    exact sep dAC _ _ hc.symm
  obtain ⟨R,hR,hr⟩ := extend_fiber_weights Prod.fst V (FiberGraph.matching_fst M z) _ nzR
  obtain ⟨T,hT,ht⟩ := extend_fiber_weights Prod.snd V (FiberGraph.matching_snd M z) _ nzT
  refine ⟨R,T,hR,hT,?_⟩
  rintro ⟨a,b,c⟩ habc ⟨x,y,w⟩ ⟨hax,hby,_,hxb,hay,hxy⟩ (he : w = z)
  subst w
  let p := (a,y)
  let q := (x,b)
  have hp : p ∈ V := FiberGraph.mem_vertices.mpr hay
  have hq : q ∈ V := FiberGraph.mem_vertices.mpr hxb
  have hcross₁ := onLine _ habc
  have hcross₂ := onLine _ hxy
  have hl := crossed_lines_ne dAB dAC dBC cap a x y b c hax hby.symm hcross₁
  have hs := sum_cross_chords _ _ _ _ _ _ _ (hu p hp) (hu q hq)
  have hd := sum_at_intersection _ _ _ _ _ _ _ _ (hu p hp) (hu q hq) hcross₁ hcross₂ hl
  refine ⟨(signedPoint (p.1:ℝ²) (p.2:ℝ²) (u p) + signedPoint (q.1:ℝ²) (q.2:ℝ²) (u q)).2,?_⟩
  change R p.1 • homogenize (p.1:ℝ²) + T q.2 • homogenize (q.2:ℝ²) = _
  rw [hr p hp,ht q hq]
  exact hs.1.symm.trans hd

end IntercalateTranslation

namespace TwoAnchors
open SimpleGraph.TripartiteFromTriangles
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def rot (t : α × β × γ) : β × γ × α := (t.2.1,t.2.2,t.1)

omit [Fintype α] [Fintype β] [Fintype γ] in
private theorem rot_inj : Function.Injective (@rot α β γ) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ he
  obtain ⟨rfl,rfl,rfl⟩ : b = y ∧ c = z ∧ a = x := by simpa [rot] using he
  rfl

noncomputable def rotate (M : Finset (α × β × γ)) := M.image rot

omit [Fintype α] [Fintype β] [Fintype γ] in
theorem rot_mem {M : Finset (α × β × γ)} {a : α} {b : β} {c : γ} :
    (b,c,a) ∈ rotate M ↔ (a,b,c) ∈ M := by
  change rot (a,b,c) ∈ M.image rot ↔ _
  exact ⟨fun he => by
    obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp he
    exact (rot_inj eq) ▸ ht, Finset.mem_image_of_mem _⟩

instance (M : Finset (α × β × γ)) [ExplicitDisjoint M] : ExplicitDisjoint (rotate M) where
  inj₀ _ _ _ _ h h' := ExplicitDisjoint.inj₁ (rot_mem.mp h) (rot_mem.mp h')
  inj₁ _ _ _ _ h h' := ExplicitDisjoint.inj₂ (rot_mem.mp h) (rot_mem.mp h')
  inj₂ _ _ _ _ h h' := ExplicitDisjoint.inj₀ (rot_mem.mp h) (rot_mem.mp h')

theorem pasch_rotate {M : Finset (α × β × γ)} {t s : α × β × γ} (h : Pasch M t s) :
    Pasch (rotate M) (rot t) (rot s) := by
  obtain ⟨ha,hb,hc,h1,h2,h3⟩ := h
  exact ⟨hb,hc,ha,rot_mem.mpr h3,rot_mem.mpr h1,rot_mem.mpr h2⟩
end TwoAnchors

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles IntercalateLift TwoAnchors

private theorem homogeneous_coeff_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : V}
    (hne : a ≠ b) {x y : ℝ} (h : x • homogenize a + y • homogenize b = 0) : y = 0 := by
  have hs := congrArg Prod.snd h
  change x*1+y*1 = 0 at hs
  have hv := congrArg Prod.fst h
  change x • a + y • b = 0 at hv
  by_contra hn
  apply hne
  apply smul_right_injective V (r := y) hn
  change y • a = y • b
  rw [show x = -y by linarith] at hv
  linear_combination (norm := module) -hv

private theorem calibrate_two {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c : V}
    (hne : a ≠ b) {r s h j k l : ℝ} (hs : s ≠ 0)
    (h1 : r • homogenize a + s • homogenize b = k • homogenize c)
    (h2 : h • homogenize b + j • homogenize c = l • homogenize a) :
    j • homogenize c = (-h/s) • (r • homogenize a) + (-h) • homogenize b := by
  have he : (j*r-k*l) • homogenize a + (j*s+k*h) • homogenize b = 0 := by
    linear_combination (norm := module) j • h1 + k • h2
  have hr := homogeneous_coeff_zero hne he
  have hk : (-h/s)*k = j := by field_simp; linarith
  calc
    _ = (-h/s) • (k • homogenize c) := by rw [smul_smul,hk]
    _ = _ := by simp only [← h1,smul_add,smul_smul,show (-h/s)*s = -h by field_simp]

end IntercalateTranslation

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles IntercalateLift TwoAnchors

/-- The two independent anchors turn a positive density of the present
triples into homotheties acting on fixed homogeneous lifts of the point sets. -/
theorem rich_homotheties {A B C : Finset ℝ²} (dAB : Disjoint A B)
    (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cap : ∀ p q : ℝ², ((A ∪ B ∪ C).filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4)
    (M D : Finset (A × B × C)) [ExplicitDisjoint M]
    (onLine : ∀ e ∈ M, (e.2.2:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)])
    (n : ℕ) (hn : 0 < n) (ha : A.card ≤ n) (hb : B.card ≤ n) (hc : C.card ≤ n)
    (η : ℝ) (hη : 0 < η) (hd : η*(n:ℝ)^3 ≤ D.card)
    (config : ∀ e ∈ D, e ∉ M ∧ ∃ x y w,
      (e.1,e.2.1,w) ∈ M ∧ (x,e.2.1,e.2.2) ∈ M ∧
      (e.1,y,e.2.2) ∈ M ∧ (x,y,w) ∈ M) :
    ∃ r : A → ℝ, ∃ h m : B → ℝ, ∃ j : C → ℝ,
      (∀ a, r a ≠ 0) ∧ (∀ b, h b ≠ 0 ∧ m b ≠ 0) ∧ (∀ c, j c ≠ 0) ∧
      ∃ E ⊆ M, η^2*(n:ℝ)^2 ≤ E.card ∧
      ∀ e ∈ E, j e.2.2 • homogenize (e.2.2:ℝ²) =
        m e.2.1 • (r e.1 • homogenize (e.1:ℝ²)) + h e.2.1 • homogenize (e.2.1:ℝ²) := by
  classical
  obtain ⟨⟨x,z⟩,hcount⟩ := independent_anchors M D n hn (by simpa using ha)
    (by simpa using hb) (by simpa using hc) η hη hd config
  obtain ⟨r,s,hr,hs,first⟩ := anchor_weights dAB dAC dBC cap M z onLine
  have cap' (p q : ℝ²) : ((B ∪ C ∪ A).filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4 := by
    simpa [Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using cap p q
  have cyc : ∀ e ∈ rotate M, (e.2.2:ℝ²) ∈ line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] := by
    rintro ⟨b,c,a⟩ he
    have hcol := onLine _ (rot_mem.mp he)
    have heq := affineSpan_pair_eq_of_left_mem_of_ne hcol (sep dBC b c).symm
    change (a:ℝ²) ∈ line[ℝ,(b:ℝ²),(c:ℝ²)]
    rw [Set.pair_comm,heq]
    exact left_mem_affineSpan_pair .. 
  obtain ⟨u,j,hu,hj,second⟩ := anchor_weights dBC dAB.symm dAC.symm cap' (rotate M) x cyc
  refine ⟨r,fun b => -u b,fun b => -u b/s b,j,hr,
    fun b => ⟨neg_ne_zero.mpr (hu b),div_ne_zero (neg_ne_zero.mpr (hu b)) (hs b)⟩,hj,
    _,anchored_subset M (x,z),hcount,?_⟩
  rintro ⟨a,b,c⟩ he
  obtain ⟨ht,⟨p,hp,hpx⟩,q,hq,hqz⟩ := witnesses he
  obtain ⟨k,hk⟩ := first _ ht q hq hqz
  obtain ⟨l,hl⟩ := second (rot (a,b,c)) (rot_mem.mpr ht) (rot p) (pasch_rotate hp) hpx
  exact calibrate_two (sep dAB a b) (hs b) hk hl
end IntercalateTranslation

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry IntercalateLift

theorem projection_line {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c : V}
    {r s j : ℝ} (hj : j ≠ 0)
    (hp : j • homogenize c ∈ line[ℝ,r • homogenize a,s • homogenize b]) :
    c ∈ line[ℝ,a,b] := by
  obtain ⟨k,hk⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [AffineMap.lineMap_apply_module,smul_smul,smul_smul] at hk
  have hs := congrArg Prod.snd hk
  change (1-k)*r*1+k*s*1=j*1 at hs
  have hv := congrArg Prod.fst hk
  change ((1-k)*r) • a + (k*s) • b = j • c at hv
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨k*s/j,?_⟩
  apply smul_right_injective V (r := j) hj
  change j • (AffineMap.lineMap a b (k*s/j)) = j • c
  rw [AffineMap.lineMap_apply_module,smul_add,smul_smul,smul_smul]
  have h1 : j*(k*s/j) = k*s := by field_simp
  have h2 : j*(1-k*s/j) = (1-k)*r := by rw [mul_sub,mul_one,h1]; linarith
  rw [h1,h2,hv]

theorem scale_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (f : ι → V) (hf : Function.Injective f) (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) :
    Function.Injective (fun i => r i • homogenize (f i)) := by
  intro i j he
  have hs := congrArg Prod.snd he
  change r i * 1 = r j * 1 at hs
  have hs' : r i = r j := by linarith
  have hv := congrArg Prod.fst he
  change r i • f i = r j • f j at hv
  rw [hs'] at hv
  exact hf (smul_right_injective V (hr j) hv)

theorem lifted_cap (W : Finset ℝ²) (h : W → ℝ) (hh : ∀ i, h i ≠ 0)
    (hcap : ∀ p q : ℝ², (W.filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4)
    (I : Finset W) (P Q : ℝ² × ℝ)
    (hI : ∀ i ∈ I, h i • homogenize (i:ℝ²) ∈ line[ℝ,P,Q]) :
    I.card ≤ 4 := by
  classical
  by_cases hsmall : I.card ≤ 1
  · omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hi := scale_injective (fun p : W => (p:ℝ²)) Subtype.val_injective h hh
  have hl := affineSpan_pair_eq_of_mem_of_mem_of_ne (hI a ha) (hI b hb) (hi.ne hab)
  have hsub : I.card ≤ (W.filter (fun v => v ∈ line[ℝ,(a:ℝ²),(b:ℝ²)])).card := by
    apply Finset.card_le_card_of_injOn (fun i : W => (i:ℝ²)) _ Subtype.val_injective.injOn
    intro i hmem
    apply Finset.mem_filter.mpr
    refine ⟨i.property,projection_line (r := h a) (s := h b) (hh i) ?_⟩
    rw [hl]
    exact hI i hmem
  exact hsub.trans (hcap a b)
end IntercalateTranslation

namespace IntercalateRich
open SimpleGraph.TripartiteFromTriangles
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

noncomputable def cells (E : Finset (α × β × γ)) (b : β) :=
  E.filter (fun e => e.2.1 = b)

omit [Fintype α] [Fintype β] [Fintype γ] in
theorem cells_mem {E : Finset (α × β × γ)} {b : β} {p : α × β × γ} :
    p ∈ cells E b ↔ p ∈ E ∧ p.2.1 = b := by simp [cells]

theorem cell_inj (M E : Finset (α × β × γ)) [ExplicitDisjoint M] (hE : E ⊆ M) (b : β) :
    Set.InjOn Prod.fst (cells E b : Set (α × β × γ)) := by
  rintro ⟨a,y,c⟩ hp ⟨a',y',c'⟩ hq (he : a = a')
  obtain ⟨hm, (hy : y = b)⟩ := cells_mem.mp hp
  obtain ⟨hn, (hy' : y' = b)⟩ := cells_mem.mp hq
  subst a' y y'
  exact Prod.ext rfl (Prod.ext rfl (ExplicitDisjoint.inj₂ (hE hm) (hE hn)))

theorem rich_cells (M E : Finset (α × β × γ)) [ExplicitDisjoint M] (hE : E ⊆ M)
    (n : ℕ) (hn : 0 < n) (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (δ : ℝ) (hδ : 0 < δ) (he : δ*(n:ℝ)^2 ≤ E.card) :
    ∃ Y : Finset β, δ/2*n ≤ Y.card ∧ ∀ b ∈ Y, δ/2*n ≤ (cells E b).card := by
  classical
  let Y := Finset.univ.filter (fun b => δ/2*n ≤ (cells E b).card)
  refine ⟨Y,?_,fun b hb => (Finset.mem_filter.mp hb).2⟩
  have cap (b : β) : ((cells E b).card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card_of_injOn Prod.fst (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (cell_inj M E hE b)).trans (by simpa using ha)
  have total : (∑ b, ((cells E b).card:ℝ)) = E.card := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (s := E) (t := (Finset.univ : Finset β))
      (f := fun e => e.2.1) (fun _ _ => Finset.mem_univ _ ) |>.symm
  have bound : (∑ b, ((cells E b).card:ℝ)) ≤ Y.card*(n:ℝ) + (Fintype.card β:ℝ)*(δ/2*n) := by
    calc
      _ ≤ ∑ b, ((if b ∈ Y then (n:ℝ) else 0) + δ/2*n) := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases hy : b ∈ Y
        · simpa only [if_pos hy] using (cap b).trans (le_add_of_nonneg_right (by positivity))
        · have hl : ((cells E b).card:ℝ) < δ/2*n := by simpa [Y,not_le] using hy
          simpa only [if_neg hy,zero_add] using hl.le
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [total] at bound
  have hb' : (Fintype.card β:ℝ) ≤ n := by exact_mod_cast hb
  have hh := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ δ/2*n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_contra! h
  nlinarith only [he,bound,hh,mul_lt_mul_of_pos_right h hn']
end IntercalateRich

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry MvPolynomial SimpleGraph.TripartiteFromTriangles IntercalateRich IntercalateLift

abbrev Space := ℝ² × ℝ

def Capped (X : Finset Space) : Prop :=
  ∀ p q : Space, (X.filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4

/-- A set of translation parameters with at most four points per line
cannot support linearly many rich translations between two n-point sets. -/
def SparseTranslations : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ X Z Y : Finset Space, X.card ≤ n → Z.card ≤ n → Y.card ≤ n →
    Capped Y → θ*(n:ℝ) ≤ Y.card →
    (∀ y ∈ Y, θ*(n:ℝ) ≤ (X.filter (fun x => x+y∈Z)).card) → False

private theorem lifted_image_cap (W : Finset ℝ²) (s : Finset W) (h : W → ℝ) (hh : ∀ i, h i ≠ 0)
    (hcap : ∀ p q : ℝ², (W.filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4) :
    Capped (s.image (fun y => h y • homogenize (y:ℝ²))) := by
  classical
  intro p q
  rw [Finset.filter_image]
  apply Finset.card_image_le.trans
  apply lifted_cap W h hh hcap _ p q
  exact fun i hi => (Finset.mem_filter.mp hi).2

/-- Three capped clouds cannot support a linear number of uniformly rich
homotheties with the third cloud as the translations. -/
def RichObstruction : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X Z Y : Finset Space,
      X.card ≤ n → Z.card ≤ n → Y.card ≤ n → Capped X → Capped Z → Capped Y →
      δ*(n:ℝ) ≤ Y.card → ∀ m : Space → ℝ, (∀ y ∈ Y, m y ≠ 0 ∧
        δ*(n:ℝ) ≤ (X.filter (fun x => m y • x + y ∈ Z)).card) → False

end IntercalateTranslation

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry MvPolynomial SimpleGraph.TripartiteFromTriangles IntercalateRich IntercalateLift

/-- Re-index a family of homotheties by its distinct translation vectors. -/
private theorem extend_values {ι V : Type*} (f : ι → V) (hf : Function.Injective f)
    (m : ι → ℝ) : ∃ M : V → ℝ, ∀ i, M (f i) = m i := by
  classical
  let M (p : V) := if h : ∃ i, f i = p then m h.choose else 0
  refine ⟨M,fun i => ?_⟩
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  simpa only [M,dif_pos h] using congrArg m (hf h.choose_spec)

theorem impossible_data (obstruction : RichObstruction)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ A B C : Finset ℝ², Disjoint A B → Disjoint A C → Disjoint B C →
      N ≤ (A ∪ B ∪ C).card →
      (∀ p q : ℝ², ((A ∪ B ∪ C).filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4) →
    ∀ M D : Finset (A × B × C), ExplicitDisjoint M →
      (∀ t ∈ M, (t.2.2:ℝ²) ∈ line[ℝ,(t.1:ℝ²),(t.2.1:ℝ²)]) →
      η*((A∪B∪C).card:ℝ)^3 ≤ D.card →
      (∀ e ∈ D, e ∉ M ∧ ∃ x y w,
        (e.1,e.2.1,w) ∈ M ∧ (x,e.2.1,e.2.2) ∈ M ∧
        (e.1,y,e.2.2) ∈ M ∧ (x,y,w) ∈ M) → False := by
  classical
  let δ := η^2/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := obstruction δ hδ
  refine ⟨max 1 N,?_⟩
  intro A B C dAB dAC dBC hn cap M D hM onLine hd config
  have : ExplicitDisjoint M := hM
  let n := (A∪B∪C).card
  have hA : A ⊆ A∪B∪C := (Finset.subset_union_left).trans Finset.subset_union_left
  have hB : B ⊆ A∪B∪C := (Finset.subset_union_right).trans Finset.subset_union_left
  have hC : C ⊆ A∪B∪C := Finset.subset_union_right
  have hnpos : 0<n := by dsimp [n]; omega
  obtain ⟨r,h,m,j,hr,hm,hj,E,hE,hcount,hentries⟩ :=
    rich_homotheties dAB dAC dBC cap M D onLine n hnpos (Finset.card_le_card hA)
      (Finset.card_le_card hB) (Finset.card_le_card hC) η hη hd config
  obtain ⟨Y,hyr,hyb⟩ := rich_cells M E hE n hnpos (by simpa [n] using Finset.card_le_card hA)
    (by simpa [n] using Finset.card_le_card hB) (η^2) (sq_pos_of_pos hη) hcount
  let Xf (a : A) := r a • homogenize (a:ℝ²)
  let Yf (b : B) := h b • homogenize (b:ℝ²)
  let Zf (c : C) := j c • homogenize (c:ℝ²)
  have xinj : Function.Injective Xf := scale_injective _ Subtype.val_injective r hr
  have yinj : Function.Injective Yf := scale_injective _ Subtype.val_injective h (fun b => (hm b).1)
  obtain ⟨slope,hslope⟩ := extend_values Yf yinj m
  let X := Finset.univ.image Xf
  let T := Y.image Yf
  let Z := Finset.univ.image Zf
  have cap' (W : Finset ℝ²) (hW : W ⊆ A∪B∪C) (p q : ℝ²) :
      (W.filter (fun v => v ∈ line[ℝ,p,q])).card ≤ 4 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hW)).trans (cap p q)
  have cardX : X.card ≤ n := Finset.card_image_le.trans (by simpa [n] using Finset.card_le_card hA)
  have cardZ : Z.card ≤ n := Finset.card_image_le.trans (by simpa [n] using Finset.card_le_card hC)
  have cardT : T.card = Y.card := Finset.card_image_of_injective _ yinj
  have lle : Y.card ≤ n := (Finset.card_le_univ Y).trans (by simpa [n] using Finset.card_le_card hB)
  apply hN n (by dsimp [n]; omega) X Z T cardX cardZ (cardT.le.trans lle)
    (lifted_image_cap A _ r hr (cap' A hA)) (lifted_image_cap C _ j hj (cap' C hC))
    (lifted_image_cap B Y h (fun b => (hm b).1) (cap' B hB)) (by rwa [cardT]) slope
  intro y hy
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  rw [hslope]
  refine ⟨(hm b).2,(hyb b hb).trans ?_⟩
  have hi : Set.InjOn (fun e : A × B × C => Xf e.1) (cells E b : Set (A × B × C)) :=
    xinj.injOn.comp (cell_inj M E hE b) (fun _ _ => Set.mem_univ _)
  exact_mod_cast Finset.card_le_card_of_injOn (fun e : A × B × C => Xf e.1)
    (fun e he => by
      obtain ⟨heE,heb⟩ := cells_mem.mp he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_image.mpr ⟨e.2.2,
        Finset.mem_univ _,?_⟩⟩
      simpa only [Xf,Yf,Zf,heb] using hentries e heE) hi
end IntercalateTranslation

namespace IntercalateTranslation
open scoped Classical

private abbrev WitnessIn := Σ _ : ℝ × Space, Space × Space
private abbrev WitnessOut := Σ _ : (Space × Space) × Space, Space

private def encodePair (s : WitnessIn) : WitnessOut :=
  ⟨(s.2,s.1.1 • s.2.1 + s.1.2),s.1.1 • s.2.2 + s.1.2⟩

private theorem encode_inj {D : Finset WitnessIn}
    (nonDiag : ∀ p ∈ D, p.2.1 ≠ p.2.2) : Set.InjOn encodePair (D : Set WitnessIn) := by
  rintro ⟨⟨m,t⟩,a,b⟩ hp ⟨⟨k,u⟩,a',b'⟩ hq hh
  have ha : a = a' := congrArg (fun e : WitnessOut => e.1.1.1) hh
  have hb : b = b' := congrArg (fun e : WitnessOut => e.1.1.2) hh
  subst a' b'
  have h1 : m • a + t = k • a + u := congrArg (fun e : WitnessOut => e.1.2) hh
  have h2 : m • b + t = k • b + u := congrArg (fun e : WitnessOut => e.2) hh
  have hd : (m-k) • (a-b) = 0 := by linear_combination (norm := module) h1-h2
  have hm := (smul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr (nonDiag _ hp))
  have he : m=k := sub_eq_zero.mp hm
  subst k
  have ht := add_left_cancel h1
  subst u
  rfl

private theorem pair_bound (R : Finset (ℝ × Space)) (X Z : Finset Space) (cap : Capped Z) :
    (∑ f ∈ R, (X.filter (fun x => f.1 • x + f.2 ∈ Z)).offDiag.card) ≤ 4*(X.card*X.card*Z.card) := by
  classical
  let G (f : ℝ × Space) := X.filter (fun x => f.1 • x + f.2 ∈ Z)
  let D : Finset WitnessIn := R.sigma (fun f => (G f).offDiag)
  let P := (X ×ˢ X) ×ˢ Z
  let L (p : (Space × Space) × Space) := line[ℝ,p.2,p.2 + (p.1.2-p.1.1)]
  let C : Finset WitnessOut := P.sigma (fun p => Z.filter (fun y => y ∈ L p))
  have hi : Set.InjOn encodePair (D : Set WitnessIn) := encode_inj
    (fun p hp => (Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp).2).2.2)
  have hm : Set.MapsTo encodePair (D : Set WitnessIn) (C : Set WitnessOut) := by
    rintro ⟨⟨m,t⟩,a,b⟩ he
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp he).2
    obtain ⟨haX,haZ⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbX,hbZ⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haX,hbX⟩,haZ⟩,
      Finset.mem_filter.mpr ⟨hbZ,?_⟩⟩
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨m,?_⟩
    change AffineMap.lineMap (m • a+t) (m • a+t+(b-a)) m = m • b+t
    rw [AffineMap.lineMap_apply_module']
    module
  have hcard := Finset.card_le_card_of_injOn encodePair hm hi
  calc
    _ = D.card := (Finset.card_sigma ..).symm
    _ ≤ C.card := hcard
    _ = ∑ p ∈ P, (Z.filter (fun y => y ∈ L p)).card := Finset.card_sigma ..
    _ ≤ ∑ _ ∈ P, 4 := Finset.sum_le_sum (fun p _ => cap _ _)
    _ = _ := by simp [P,Nat.mul_comm,Nat.mul_left_comm]

/-- Uniform linear bound on rich vector homotheties, using only the at-most-four
points on each target line parallel to a prescribed source chord. -/
theorem card_rich_maps (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ X Z : Finset Space, X.card ≤ n → Z.card ≤ n → Capped Z →
    ∀ R : Finset (ℝ × Space),
      (∀ f ∈ R, δ*(n:ℝ) ≤ (X.filter (fun x => f.1 • x + f.2 ∈ Z)).card) →
      (R.card:ℝ) ≤ C*n := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge (2/δ)
  refine ⟨8/δ^2,by positivity,max 1 N,?_⟩
  intro n hn X Z hX hZ hcap R hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hdn : 2 ≤ δ*(n:ℝ) := by
    have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
    have h := (div_le_iff₀ hδ).mp (hN.trans hNn)
    linarith
  let G (f : ℝ × Space) := X.filter (fun x => f.1 • x + f.2 ∈ Z)
  have hdeg (f : ℝ × Space) (hf : f ∈ R) : (δ*(n:ℝ))^2/2 ≤ (G f).offDiag.card := by
    let d := (G f).card
    have hd : δ*(n:ℝ) ≤ d := hr f hf
    have hd' : (2:ℝ) ≤ d := hdn.trans hd
    have hd0 : 1 ≤ d := by exact_mod_cast (by linarith : (1:ℝ)≤d)
    have hnats : d ≤ d*d := by simpa using Nat.mul_le_mul_left d hd0
    rw [Finset.offDiag_card]
    change _ ≤ ((d*d-d:ℕ):ℝ)
    rw [Nat.cast_sub hnats,Nat.cast_mul]
    nlinarith only [sq_le_sq' (by linarith : -(d:ℝ) ≤ δ*n) hd,
      mul_nonneg (by linarith : 0 ≤ (d:ℝ)-2) (by positivity : 0 ≤ (d:ℝ))]
  have hs : (R.card:ℝ)*((δ*n)^2/2) ≤ 4*(n:ℝ)^3 := by
    calc
      _ = ∑ _ ∈ R, (δ*(n:ℝ))^2/2 := by simp
      _ ≤ ∑ f ∈ R, ((G f).offDiag.card:ℝ) := Finset.sum_le_sum hdeg
      _ ≤ 4*((X.card:ℝ)*X.card*Z.card) := by exact_mod_cast pair_bound R X Z hcap
      _ ≤ 4*((n:ℝ)*n*n) := by gcongr
      _ = _ := by ring
  apply (le_of_mul_le_mul_right (a := (δ*n)^2/2) · (by positivity))
  calc
    _ ≤ _ := hs
    _ = (8/δ^2*n)*((δ*n)^2/2) := by field_simp; ring
end IntercalateTranslation

namespace IntercalateTranslation
open scoped Classical

private theorem swap_rich_sums {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    (n : ℕ) (hn : 0 < n) (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (a e : ℝ) (ha : 0 < a) (he : 0 < e) (hcount : e*(n:ℝ) ≤ Y.card)
    (rich : ∀ y ∈ Y, a*(n:ℝ) ≤ (X.filter (fun x => R x y)).card) :
    let θ := a*e/2
    ∃ S ⊆ X, θ*(n:ℝ) ≤ S.card ∧ ∀ x ∈ S, θ*(n:ℝ) ≤ (Y.filter (fun y => R x y)).card := by
  classical
  let θ := a*e/2
  let d (x : α) := (Y.filter (fun y => R x y)).card
  let S := X.filter (fun x => θ*(n:ℝ) ≤ d x)
  refine ⟨S,Finset.filter_subset _ _,?_,fun x hx => (Finset.mem_filter.mp hx).2⟩
  have swap : ∑ x ∈ X, d x = ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
    simp only [d,Finset.card_filter]
    rw [Finset.sum_comm]
  have low : a*e*(n:ℝ)^2 ≤ ∑ x ∈ X, (d x:ℝ) := by
    calc
      _ = (e*n)*(a*n) := by ring
      _ ≤ (Y.card:ℝ)*(a*n) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = ∑ _ ∈ Y, a*(n:ℝ) := by simp
      _ ≤ ∑ y ∈ Y, ((X.filter (fun x => R x y)).card:ℝ) := Finset.sum_le_sum rich
      _ = _ := by exact_mod_cast swap.symm
  have high : (∑ x ∈ X, (d x:ℝ)) ≤ S.card*(n:ℝ) + X.card*(θ*n) := by
    calc
      _ ≤ ∑ x ∈ X, ((if x ∈ S then (n:ℝ) else 0)+θ*n) := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases hs : x ∈ S
        · have hdn : (d x:ℝ) ≤ n := by exact_mod_cast (Finset.card_filter_le ..).trans hY
          simpa only [if_pos hs] using hdn.trans (le_add_of_nonneg_right (by dsimp [θ]; positivity))
        · have hl : (d x:ℝ) < θ*n := by simpa [S,hx,not_le] using hs
          simpa only [if_neg hs,zero_add] using hl.le
      _ = _ := by simp [Finset.sum_add_distrib,
        Finset.inter_eq_right.mpr (show S ⊆ X from Finset.filter_subset _ _)]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx' : (X.card:ℝ) ≤ n := by exact_mod_cast hX
  have hi := mul_le_mul_of_nonneg_right hx' (show 0 ≤ θ*n by dsimp [θ]; positivity)
  by_contra! hh
  change (S.card:ℝ) < θ*n at hh
  have bad := mul_lt_mul_of_pos_right hh hn'
  dsimp [θ] at hi high bad
  nlinarith only [low,high,hi,bad]

/-- In the equal-slope case the source may be the capped set, even if
the translation parameters lie on long lines. Exchange the two summands. -/
theorem fixed_slope_impossible (trans : SparseTranslations) (α ε : ℝ) (hα : 0<α) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X Z U : Finset Space, X.card ≤ n → Z.card ≤ n →
    Capped X → ε*(n:ℝ) ≤ U.card → ∀ k : ℝ, k ≠ 0 →
      (∀ t ∈ U, α*(n:ℝ) ≤ (X.filter (fun x => k • x + t ∈ Z)).card) → False := by
  classical
  let e := min 1 ε
  have he : 0<e := lt_min (by norm_num) hε
  let θ := α*e/2
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨N,hN⟩ := trans θ hθ
  refine ⟨max 1 N,?_⟩
  intro n hn X Z U hX hZ hc hU k hk rich
  have hn' : 0<n := by omega
  obtain ⟨Y,hYU,hY⟩ := Finset.exists_subset_card_eq (min_le_right n U.card)
  have hYn : Y.card ≤ n := hY.trans_le (min_le_left _ _)
  have hYe : e*(n:ℝ) ≤ Y.card := by
    rw [hY,Nat.cast_min]
    apply le_min
    · simpa using mul_le_mul_of_nonneg_right (min_le_left 1 ε) (by positivity : 0≤(n:ℝ))
    · exact (mul_le_mul_of_nonneg_right (min_le_right 1 ε) (by positivity)).trans hU
  obtain ⟨S,hSX,hSc,hs⟩ := swap_rich_sums X Y (fun x t => k • x+t ∈ Z) n hn' hX hYn
    α e hα he hYe (fun t ht => by
      convert! rich t (hYU ht) using 3; congr)
  let T := S.image (fun x => k • x)
  have hTc : T.card = S.card := Finset.card_image_of_injective _ (smul_right_injective Space hk)
  have hTcap : Capped T := by
    intro p q
    rw [show T = S.image (fun x => k • x) from rfl,Finset.filter_image]
    apply Finset.card_image_le.trans
    apply (Finset.card_le_card (t := X.filter (fun v => v ∈ line[ℝ,k⁻¹ • p,k⁻¹ • q])) ?_).trans (hc _ _)
    intro v hv
    obtain ⟨hvS,hvL⟩ := Finset.mem_filter.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨hSX hvS,?_⟩
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hvL
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨r,?_⟩
    apply smul_right_injective Space hk
    change k • (AffineMap.lineMap (k⁻¹ • p) (k⁻¹ • q) r) = k • v
    rw [← hr,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,smul_add]
    simp only [smul_smul]
    rw [show k*((1-r)*k⁻¹) = 1-r by field_simp, show k*(r*k⁻¹) = r by field_simp]
  apply hN n (by omega) Y Z T hYn hZ (hTc.le.trans ((Finset.card_le_card hSX).trans hX))
    hTcap (by rwa [hTc]) 
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  simpa only [add_comm] using hs x hx
end IntercalateTranslation

namespace IntercalateTranslation
open Finset EuclideanGeometry
open scoped Classical

noncomputable def pairSlope (m : Space → ℝ) (i j : Space) : ℝ := m j/m i
noncomputable def sourceOffset (m : Space → ℝ) (i j : Space) : Space := (m i)⁻¹ • (j-i)
noncomputable def targetOffset (m : Space → ℝ) (i j : Space) : Space := j-pairSlope m i j • i

private lemma conjugate_target {m : Space→ℝ} {i j : Space} (hi : m i≠0) (x : Space) :
    pairSlope m i j • (m i • x+i)+targetOffset m i j = m j • x+j := by
  rw [targetOffset, smul_add,smul_smul,show pairSlope m i j*m i=m j by simp [pairSlope,hi]]
  abel

private lemma conjugate_source {m : Space→ℝ} {i j x y : Space} (hi : m i≠0)
    (same : m i • y+i=m j • x+j) :
    pairSlope m i j • x + sourceOffset m i j = y := by
  apply smul_right_injective Space hi
  change m i • (pairSlope m i j • x + sourceOffset m i j) = m i • y
  rw [smul_add,sourceOffset,smul_smul,smul_smul,
    show m i * pairSlope m i j = m j by rw [mul_comm]; simp [pairSlope,hi],
    mul_inv_cancel₀ hi, one_smul]
  linear_combination (norm := module) -same

theorem conjugate_target_card (X Z : Finset Space) (m : Space→ℝ)
    (i j : Space) (hi : m i≠0) :
    ((X.filter (fun x => m i • x+i∈Z)) ∩ (X.filter (fun x => m j • x+j∈Z))).card ≤
      (Z.filter (fun z => pairSlope m i j • z+targetOffset m i j∈Z)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => m i • x+i)
  · intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2, by
      rw [conjugate_target hi]; exact (Finset.mem_filter.mp hr).2⟩
  · intro x _ y _ eq
    exact smul_right_injective Space hi (add_right_cancel eq)

theorem conjugate_source_card (X Z : Finset Space) (m : Space→ℝ)
    (i j : Space) (hi : m i≠0) (hj : m j≠0) :
    (((X.filter (fun x => m i • x+i∈Z)).image (fun x => m i • x+i)) ∩
      ((X.filter (fun x => m j • x+j∈Z)).image (fun x => m j • x+j))).card ≤
      (X.filter (fun x => pairSlope m i j • x+sourceOffset m i j∈X)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun z => (m j)⁻¹ • (z-j))
  · intro z hz
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hz
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hl
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hr
    have ev : (m j)⁻¹ • (z-j)=x := by rw [← ex,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hj,one_smul]
    change (m j)⁻¹ • (z-j) ∈ X.filter _
    rw [ev]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by
      rw [conjugate_source hi (ey.trans ex.symm)]; exact (Finset.mem_filter.mp hy).1⟩
  · intro z _ w _ h
    exact sub_left_inj.mp (smul_right_injective Space (inv_ne_zero hj) h)

theorem conjugate_fiber_card (Y : Finset Space) (m : Space → ℝ)
    (cap : Capped Y) (nz : ∀i∈Y,m i≠0)
    (ρ : ℝ) (h k : Space) (distinct : ρ≠1) :
    ((Y ×ˢ Y).filter (fun p => pairSlope m p.1 p.2=ρ ∧
      sourceOffset m p.1 p.2=h ∧ targetOffset m p.1 p.2=k)).card ≤ 4 := by
  classical
  let o := (1-ρ)⁻¹ • k
  apply le_trans _ (cap o (o+h))
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨i,j⟩ hp
    obtain ⟨hy,ratio,source,target⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,_hj⟩ := Finset.mem_product.mp hy
    change pairSlope m i j=ρ at ratio
    change (m i)⁻¹ • (j-i)=h at source
    change j-pairSlope m i j • i=k at target
    rw [ratio] at target
    have scaled := congrArg (fun v : Space => m i • v) source
    simp only [smul_smul,mul_inv_cancel₀ (nz i hi),one_smul] at scaled
    refine Finset.mem_filter.mpr ⟨hi,mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ?_⟩
    refine ⟨-(m i)/(1-ρ),?_⟩
    rw [AffineMap.lineMap_apply_module']
    change _=i
    dsimp only [o]
    have rne : 1-ρ≠0 := sub_ne_zero.mpr distinct.symm
    apply smul_right_injective Space rne
    dsimp only
    simp only [add_sub_cancel_left,smul_add,smul_smul,mul_inv_cancel₀ rne,one_smul]
    rw [show (1-ρ)*(-(m i)/(1-ρ))= -m i by field_simp]
    linear_combination (norm := module) -target + scaled
  · rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy eq
    change i=i' at eq
    subst i'
    obtain ⟨_,r,_,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,r',_,h'⟩ := Finset.mem_filter.mp hy
    change j-pairSlope m i j • i=k at h
    change j'-pairSlope m i j' • i=k at h'
    rw [r] at h; rw [r'] at h'
    exact Prod.ext rfl (sub_left_inj.mp (h.trans h'.symm))

end IntercalateTranslation

open Finset
open scoped BigOperators Classical
namespace IntercalateRectangle
theorem intersection_energy {ι α : Type*} [DecidableEq α] (Y : Finset ι) (U : Finset α)
    (R : ι → Finset α) (sub : ∀ i ∈ Y, R i ⊆ U) :
    (∑ i ∈ Y, (R i).card)^2 ≤ U.card *
      ∑ i ∈ Y, ∑ j ∈ Y, ((R i) ∩ (R j)).card := by
  classical
  let b : ι → α → ℕ := fun i x => if x ∈ R i then 1 else 0
  have row (i) (hi : i ∈ Y) : (R i).card = ∑ x ∈ U, b i x := by
    simp [b, ← Finset.sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub i hi)]
  have prod (i j) (hi : i ∈ Y) : ((R i) ∩ (R j)).card =
      ∑ x ∈ U, b i x * b j x := by
    have e : U.filter (fun x => x ∈ R i ∩ R j) = R i ∩ R j := by
      ext x; simp only [mem_filter, mem_inter]; constructor
      · tauto
      · exact fun h => ⟨sub i hi h.1,h⟩
    rw [← e, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro x hx
    by_cases a : x ∈ R i <;> by_cases c : x ∈ R j <;> simp [b,a,c]
  have h₁ : ∑ i ∈ Y, (R i).card = ∑ x ∈ U, ∑ i ∈ Y, b i x :=
    (sum_congr rfl row).trans sum_comm
  rw [h₁]
  apply (sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => ∑ i ∈ Y, b i x)).trans
  apply Nat.mul_le_mul_left
  apply le_of_eq
  calc
    _ = ∑ x ∈ U, ∑ i ∈ Y, ∑ j ∈ Y, b i x * b j x := by
      apply sum_congr rfl; intro x hx
      rw [sq, sum_mul]; apply sum_congr rfl; intro i hi; rw [mul_sum]
    _ = ∑ i ∈ Y, ∑ x ∈ U, ∑ j ∈ Y, b i x * b j x := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro i hi
      rw [sum_comm]; apply sum_congr rfl; intro j hj
      exact (prod i j hi).symm

theorem good_rectangles {ι α β : Type*} [DecidableEq α] [DecidableEq β] (Y : Finset ι) (X : Finset α) (Z : Finset β)
    (D : ι → Finset α) (I : ι → Finset β) (n : ℕ) (hn : 0 < n)
    (δ : ℝ) (hd : 0 < δ) (hX : X.card ≤ n) (hZ : Z.card ≤ n) (hY : Y.card ≤ n)
    (hy : δ*n ≤ Y.card)
    (hs : ∀ i ∈ Y, D i ⊆ X ∧ I i ⊆ Z ∧ δ*n ≤ (D i).card ∧ δ*n ≤ (I i).card) :
    let γ : ℝ := δ^6/2
    γ*(n:ℝ)^2 ≤ ((Y ×ˢ Y).filter (fun p =>
      γ*(n:ℝ) ≤ (D p.1 ∩ D p.2).card ∧ γ*(n:ℝ) ≤ (I p.1 ∩ I p.2).card)).card := by
  classical
  let R := fun i => D i ×ˢ I i
  let P := Y ×ˢ Y
  let γ : ℝ := δ^6/2
  let G := P.filter (fun p => γ*(n:ℝ) ≤ (D p.1 ∩ D p.2).card ∧ γ*(n:ℝ) ≤ (I p.1 ∩ I p.2).card)
  change γ*(n:ℝ)^2 ≤ G.card
  have hr := intersection_energy Y (X ×ˢ Z) R (fun i hi => product_subset_product (hs i hi).1 (hs i hi).2.1)
  let A : ℝ := ∑ i ∈ Y, ((R i).card : ℝ)
  let w (p : ι × ι) : ℝ := ((R p.1 ∩ R p.2).card : ℝ)
  have energy : A^2 ≤ (X.card:ℝ)*Z.card * ∑ p ∈ P, w p := by
    dsimp [A,w,P]; rw [sum_product]; exact_mod_cast (by simpa only [card_product] using hr)
  have hA : δ^3*(n:ℝ)^3 ≤ A := calc
    _ = (δ*n)*(δ*n*(δ*n)) := by ring
    _ ≤ (Y.card:ℝ)*(δ*n*(δ*n)) := by gcongr
    _ = ∑ i ∈ Y, δ*n*(δ*n) := by simp
    _ ≤ A := by
      apply sum_le_sum; intro i hi; dsimp [R]; rw [card_product,Nat.cast_mul]
      exact mul_le_mul (hs i hi).2.2.1 (hs i hi).2.2.2 (by positivity) (by positivity)
  have sum_nonneg : 0 ≤ ∑ p ∈ P, w p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have Elower : δ^6 * (n:ℝ)^4 ≤ ∑ p ∈ P, w p := by
    apply le_of_mul_le_mul_left (a := (n:ℝ)^2) _ (by positivity)
    calc
      _ = (δ^3*(n:ℝ)^3)^2 := by ring
      _ ≤ A^2 := by gcongr
      _ ≤ _ := energy
      _ ≤ _ := by rw [sq]; gcongr <;> exact_mod_cast ‹_›
  have overlap (p : ι × ι) : w p = ((D p.1 ∩ D p.2).card : ℝ) * (I p.1 ∩ I p.2).card := by
    have e : R p.1 ∩ R p.2 = (D p.1 ∩ D p.2) ×ˢ (I p.1 ∩ I p.2) := by
      ext q; simp [R]; tauto
    simp [w,e]
  have bounds (p : ι × ι) (hp : p ∈ P) :
      ((D p.1 ∩ D p.2).card : ℝ) ≤ n ∧ ((I p.1 ∩ I p.2).card : ℝ) ≤ n := by
    have hp' := (mem_product.mp hp).1
    exact ⟨by exact_mod_cast (card_le_card (inter_subset_left.trans (hs _ hp').1)).trans hX,
      by exact_mod_cast (card_le_card (inter_subset_left.trans (hs _ hp').2.1)).trans hZ⟩
  have Eupper : ∑ p ∈ P, w p ≤ (n:ℝ)^2*(γ*(n:ℝ)^2) + (G.card:ℝ)*(n:ℝ)^2 := calc
    _ ≤ ∑ p ∈ P, (γ*(n:ℝ)^2 + if p ∈ G then (n:ℝ)^2 else 0) := by
      apply sum_le_sum; intro p hp; rw [overlap]
      obtain ⟨a,b⟩ := bounds p hp
      split_ifs with hg
      · exact (mul_le_mul a b (by positivity) npos.le).trans (by dsimp [γ]; nlinarith [sq_nonneg (n:ℝ),show 0≤δ^6*(n:ℝ)^2 by positivity])
      · rw [add_zero]; have fail : ¬(γ*(n:ℝ) ≤ (D p.1 ∩ D p.2).card ∧ γ*(n:ℝ) ≤ (I p.1 ∩ I p.2).card) :=
          fun h => hg (mem_filter.mpr ⟨hp,h⟩)
        push_neg at fail
        by_cases hh : γ*(n:ℝ) ≤ (D p.1 ∩ D p.2).card
        · calc
            _ ≤ (n:ℝ)*(γ*n) := mul_le_mul a (fail hh).le (by positivity) npos.le
            _ = _ := by ring
        · calc
            _ ≤ (γ*n)*(n:ℝ) := mul_le_mul (le_of_not_ge hh) b (by positivity) (by dsimp [γ]; positivity)
            _ = _ := by ring
    _ = (P.card:ℝ)*(γ*(n:ℝ)^2) + (G.card:ℝ)*(n:ℝ)^2 := by
      rw [sum_add_distrib]; simp [inter_eq_right.mpr (show G ⊆ P from filter_subset _ _)]
    _ ≤ _ := by
      gcongr; dsimp [P]; rw [card_product,Nat.cast_mul,sq]; gcongr <;> exact_mod_cast hY
  have aux := Elower.trans Eupper
  apply le_of_mul_le_mul_right (a := (n:ℝ)^2) _ (by positivity)
  dsimp [γ] at *; linarith only [aux]
end IntercalateRectangle

open Finset
open scoped Classical
namespace IntercalateRectangle
private theorem rich_fiber {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β)
    (hmap : ∀ p ∈ S, f p ∈ T) (r : ℝ) (hr : (T.card:ℝ)*r < S.card) :
    ∃ v ∈ T, r < ((S.filter (fun p => f p = v)).card:ℝ) := by
  classical
  by_contra! h
  have e := Finset.card_eq_sum_card_fiberwise hmap
  have e' : (S.card:ℝ) = ∑ t ∈ T, ((S.filter (fun p => f p=t)).card : ℝ) := by exact_mod_cast e
  rw [e'] at hr
  exact (not_lt_of_ge ((sum_le_sum h).trans_eq (by simp))) hr

theorem split_pairs {V H K : Type*} [DecidableEq H] [DecidableEq K] (Y : Finset V) (G : Finset (V × V)) (m : V → ℝ)
    (source : V × V → H) (target : V × V → K) (T : Finset K)
    (n : ℕ) (hn : 0<n) (γ C : ℝ) (hγ : 0<γ) (hC : 0<C)
    (hY : Y.card ≤ n) (hG : G ⊆ Y ×ˢ Y) (hg : γ*(n:ℝ)^2 ≤ G.card)
    (ht : (T.card:ℝ) ≤ C*n) (hmap : ∀ p ∈ G, target p ∈ T)
    (hf : ∀ k ∈ T, ∀ h : H,
      ((G.filter (fun p => m p.1 ≠ m p.2 ∧ target p = k ∧ source p = h)).card) ≤ 4) :
    (∃ i ∈ Y, γ/4*(n:ℝ) ≤ (Y.filter (fun j => m j = m i)).card) ∨
    ∃ k ∈ T,
      let S := G.filter (fun p => m p.1 ≠ m p.2 ∧ target p = k)
      γ/(16*C)*(n:ℝ) ≤ (S.image source).card := by
  classical
  let A := G.filter (fun p => m p.1 = m p.2)
  let B := G.filter (fun p => m p.1 ≠ m p.2)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have half : γ/2*(n:ℝ)^2 ≤ A.card ∨ γ/2*(n:ℝ)^2 ≤ B.card := by
    have s : (A.card:ℝ)+B.card = G.card := by exact_mod_cast G.card_filter_add_card_filter_not (fun p => m p.1=m p.2)
    by_contra! e; linarith [e.1,e.2]
  rcases half with ha|hb
  · left
    have tr : (Y.card:ℝ)*(γ/4*n) < A.card := calc
      _ ≤ (n:ℝ)*(γ/4*n) := by gcongr
      _ < γ/2*(n:ℝ)^2 := by nlinarith only [mul_pos hγ (sq_pos_of_pos hn')]
      _ ≤ _ := ha
    obtain ⟨i,hi,hh⟩ := rich_fiber A Y Prod.fst
      (fun p hp => (mem_product.mp (hG (mem_filter.mp hp).1)).1) _ tr
    refine ⟨i,hi,hh.le.trans ?_⟩
    exact_mod_cast card_le_card_of_injOn Prod.snd (fun p hp => by
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      obtain ⟨hp,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (hG hp)).2, eq.symm.trans (congrArg m e)⟩)
      (fun a ha b hb he => Prod.ext ((show a.1 = i from (mem_filter.mp ha).2).trans (show b.1 = i from (mem_filter.mp hb).2).symm) he)
  · right
    have tr : (T.card:ℝ)*(γ/(4*C)*n) < B.card := calc
      _ ≤ (C*n)*(γ/(4*C)*n) := by gcongr
      _ = γ/4*(n:ℝ)^2 := by field_simp <;> ring
      _ < γ/2*(n:ℝ)^2 := by nlinarith only [mul_pos hγ (sq_pos_of_pos hn')]
      _ ≤ _ := hb
    obtain ⟨k,hk,hh⟩ := rich_fiber B T target (fun p hp => hmap _ (mem_filter.mp hp).1) _ tr
    refine ⟨k,hk,?_⟩
    let S := G.filter (fun p => m p.1 ≠ m p.2 ∧ target p = k)
    have eq : B.filter (fun p => target p = k) = S := by ext; simp [S,B,and_assoc]
    rw [eq] at hh
    have bound : S.card ≤ (S.image source).card*4 := by
      rw [card_eq_sum_card_fiberwise (f := source) (t := S.image source) (fun p hp => mem_image_of_mem _ hp)]
      calc
        _ ≤ ∑ h ∈ S.image source, 4 := by
          apply sum_le_sum; intro h hh
          simpa [S,filter_filter,and_assoc] using hf k hk h
        _ = _ := by simp
    have bound' : (S.card:ℝ) ≤ ((S.image source).card:ℝ)*4 := by exact_mod_cast bound
    change γ/(16*C)*n ≤ ((S.image source).card:ℝ)
    have ee : γ/(4*C)*n = 4*(γ/(16*C)*n) := by ring
    rw [ee] at hh; linarith
end IntercalateRectangle

namespace IntercalateTranslation
open Finset EuclideanGeometry
open scoped Classical
theorem of_sparse (trans : SparseTranslations) : RichObstruction := by
  classical
  intro δ hδ
  let γ : ℝ := δ^6/2
  have hγ : 0<γ := by dsimp [γ]; positivity
  obtain ⟨C,hC,N₀,hN₀⟩ := card_rich_maps γ hγ
  obtain ⟨N₁,hN₁⟩ := fixed_slope_impossible trans δ (γ/4) hδ (by positivity)
  obtain ⟨N₂,hN₂⟩ := fixed_slope_impossible trans γ (γ/(16*C)) hγ (by positivity)
  refine ⟨max 1 (max N₀ (max N₁ N₂)),?_⟩
  intro n hn X Z Y hX hZ hY capX capZ capY hy m rich
  have nz (i) (hi : i ∈ Y) := (rich i hi).1
  let D (i : Space) := X.filter (fun x => m i • x+i ∈ Z)
  let I (i : Space) := (D i).image (fun x => m i • x+i)
  have dom (i) (hi : i∈Y) : D i ⊆ X ∧ I i ⊆ Z ∧ δ*n ≤ (D i).card ∧ δ*n ≤ (I i).card := by
    refine ⟨filter_subset _ _,?_,(rich i hi).2,?_⟩
    · intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact (mem_filter.mp hx).2
    · have inj : Function.Injective (fun x : Space => m i • x+i) :=
        fun _ _ h => smul_right_injective Space (nz i hi) (add_right_cancel h)
      simpa [I,card_image_of_injective _ inj] using (rich i hi).2
  let G := (Y ×ˢ Y).filter (fun p => γ*n ≤ (D p.1 ∩ D p.2).card ∧ γ*n ≤ (I p.1 ∩ I p.2).card)
  let s (p : Space × Space) := sourceOffset m p.1 p.2
  let k (p : Space × Space) := (pairSlope m p.1 p.2,targetOffset m p.1 p.2)
  let B := G.filter (fun p => m p.1 ≠ m p.2)
  let T := G.image k
  have hg : γ*(n:ℝ)^2 ≤ G.card :=
    IntercalateRectangle.good_rectangles Y X Z D I n (by omega) δ hδ hX hZ hY hy dom
  have inY (p) (hp : p∈G) := mem_product.mp (mem_filter.mp hp).1
  have ht := hN₀ n (by omega) Z Z hZ hZ capZ T (by
    intro f hf; obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
    exact ((mem_filter.mp hp).2.1).trans (by exact_mod_cast conjugate_target_card X Z m p.1 p.2 (nz _ (inY p hp).1)))
  have fibers (v : ℝ × Space) (_hv : v∈T) (u : Space) :
      (G.filter (fun p => m p.1 ≠ m p.2 ∧ k p=v ∧ s p=u)).card ≤ 4 := by
    by_cases ev : v.1 = 1
    · have empty : G.filter (fun p => m p.1 ≠ m p.2 ∧ k p=v ∧ s p=u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp; obtain ⟨hp,neq,kv,_⟩ := mem_filter.mp hp
        have rat : m p.2 / m p.1 = 1 := (congrArg Prod.fst kv).trans ev
        exact neq ((div_eq_one_iff_eq (nz _ (inY p hp).1)).mp rat).symm
      simp [empty]
    · apply le_trans _ (conjugate_fiber_card Y m capY nz v.1 u v.2 ev)
      apply card_le_card
      intro p hp; obtain ⟨hp,_,kv,su⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,congrArg Prod.fst kv,su,congrArg Prod.snd kv⟩
  obtain same|new := IntercalateRectangle.split_pairs Y G m s k T n (by omega) γ C hγ hC hY
    (filter_subset _ _) hg ht (fun _ hp => mem_image_of_mem _ hp) fibers
  · obtain ⟨i,hi,count⟩ := same
    apply hN₁ n (by omega) X Z _ hX hZ capX count (m i) (nz i hi)
    intro j hj; obtain ⟨hj,e⟩ := mem_filter.mp hj; rw [←e]; exact (rich j hj).2
  · obtain ⟨v,hv,count⟩ := new
    obtain ⟨p,hp,ep⟩ := mem_image.mp hv
    have knz : v.1 ≠ 0 := by
      rw [←ep]; exact div_ne_zero (nz _ (inY p hp).2) (nz _ (inY p hp).1)
    apply hN₂ n (by omega) X X _ hX hX capX count v.1 knz
    intro u hu; obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    obtain ⟨hq,_,kv⟩ := mem_filter.mp hq
    have ev : (k q).1=v.1 := congrArg Prod.fst kv
    rw [←ev]
    exact ((mem_filter.mp hq).2.2).trans (by exact_mod_cast (conjugate_source_card X Z m q.1 q.2 (nz _ (inY q hq).1) (nz _ (inY q hq).2)))
end IntercalateTranslation

namespace IntercalateTranslation
open scoped Classical
open EuclideanGeometry MvPolynomial

private theorem curve_step_of_obstruction (h : RichObstruction) :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H2 := by
  intro η hη
  obtain ⟨N,hN⟩ := impossible_data h η hη
  refine ⟨0,1,by norm_num,N,?_⟩
  intro A B C hab hac hbc hn cap M D hM hl hd hw
  exact (hN A B C hab hac hbc hn
    (OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.line_cap cap)
    M D hM hl hd hw).elim

end IntercalateTranslation

theorem OMA.priorGeometricPasch : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H2 := by
  apply IntercalateTranslation.curve_step_of_obstruction
  apply IntercalateTranslation.of_sparse
  intro θ hθ
  obtain ⟨N,hN⟩ := TranslationEnergy.sparse (V := IntercalateTranslation.Space)
    RichIntegerAP.rich_energy_forces_AP5 θ hθ
  refine ⟨N,?_⟩
  intro n hn X Z Y hX hZ hY cap card rich
  apply hN n hn X Z Y hX hZ hY
  · intro p q
    convert! cap p q using 3 <;> congr
  · exact card
  · intro y hy
    convert! rich y hy using 3 <;> congr

namespace OMA.CollinearRows
open Finset EuclideanGeometry MvPolynomial
open scoped Classical

/-- The converse to the reduction's Menelaus calculation. -/
lemma transversal {a b c x y z : ℝ²} {u v w : ℝ} (hxy : x≠y)
    (hx : x = AffineMap.lineMap b c u) (hy : y = AffineMap.lineMap a c v)
    (hz : z = AffineMap.lineMap a b w) (h : w*u*(1-v)+(1-w)*(1-u)*v=0) : z ∈ line[ℝ,x,y] := by
  by_contra off
  have ne := OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3.noncollinear_det_ne_zero hxy off
  apply ne
  have factor : (y 0-x 0)*(z 1-x 1)-(y 1-x 1)*(z 0-x 0) =
      (w*u*(1-v)+(1-w)*(1-u)*v)*((b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)) := by
    rw [hx,hy,hz]
    simp [AffineMap.lineMap_apply_module]
    ring
  rw [factor,h,zero_mul]

/-- Reassemble the heavy rows into a dense set of genuine geometric Pasch
configurations and apply the independently proved collinear branch. -/
theorem fromClosedCollinear
    (closed : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H1) :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3.H2 := by
  classical
  intro η hη
  obtain ⟨d,s,hs,N,finish⟩ := closed (η^2/2) (by positivity)
  refine ⟨d,s,hs,N,?_⟩
  intro W1 W2 W3 h12 h13 h23 hN cap P dense data
  let n := (W1∪W2∪W3).card
  choose z w hw0 hw1 hzw S row choices using fun e:P=>data e e.2
  let T := (univ:Finset P).sigma S
  let collapse : (Σ _ : P, W3) ↪ (W1 × W2 × W3) :=
    ⟨fun e=>(e.1.1.1,e.1.1.2,e.2),by
      rintro ⟨e,c⟩ ⟨e',c'⟩ same
      have e1 : e.1.1=e'.1.1 := congrArg (fun t : W1×W2×W3 => t.1) same
      have e2 : e.1.2=e'.1.2 := congrArg (fun t : W1×W2×W3 => t.2.1) same
      have h1 : e=e' := Subtype.ext (Prod.ext e1 e2)
      have h2 : c=c' := congrArg (fun t : W1×W2×W3 => t.2.2) same
      subst e'; subst c'; rfl⟩
  have total : (η/2)*n*(P.card:ℝ) ≤ ((T.map collapse).card:ℝ) := by
    rw [card_map]
    dsimp only [T]
    rw [card_sigma,Nat.cast_sum]
    calc
      _ = ∑ _e : P, (η/2)*(n:ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun e _=>row e)
  have cube : (η^2/2)*(n:ℝ)^3 ≤ ((T.map collapse).card:ℝ) := by
    have lower := mul_le_mul_of_nonneg_left dense (show 0 ≤ (η/2)*(n:ℝ) by positivity)
    change (η/2)*n*(η*(n:ℝ)^2) ≤ (η/2)*n*P.card at lower
    nlinarith [lower.trans total]
  apply finish W1 W2 W3 h12 h13 h23 hN cap (T.map collapse) cube
  intro e he
  obtain ⟨⟨b,c⟩,inside,rfl⟩ := mem_map.mp he
  have hc : c∈S b := (mem_sigma.mp inside).2
  obtain ⟨off,x,y,u,v,hu0,hu1,hv0,hv1,hx,hy,eq⟩ := choices b c hc
  have xy : (x:ℝ²) ≠ (y:ℝ²) := fun h=>disjoint_left.mp h12 (h ▸ x.2) y.2
  refine ⟨off,x,y,z b,?_,?_,?_,transversal xy hx hy (hzw b) eq⟩
  · rw [hx]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [hy]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [hzw]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

end OMA.CollinearRows

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3.H2 :=
  OMA.CollinearRows.fromClosedCollinear
    (OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.main OMA.priorPaschSelector OMA.priorGeometricPasch)
