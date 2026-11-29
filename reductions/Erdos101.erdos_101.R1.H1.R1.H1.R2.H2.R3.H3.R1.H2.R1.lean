import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1
import Mathlib

/-! Select a line family with fixed patterns and injective secant maps in each role. -/

open scoped BigOperators
namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1

open Finset EuclideanGeometry

/-- Two maps with fibers of size at most two admit a common three-coloring
whose color classes are injective for each map. -/
theorem two_fiber_coloring {α β γ : Type*} (S : Finset α) (f : α → β) (g : α → γ)
    [DecidableEq β] [DecidableEq γ]
    (hf : ∀ b, (S.filter fun a => f a = b).card ≤ 2)
    (hg : ∀ c, (S.filter fun a => g a = c).card ≤ 2) :
    ∃ col : α → Fin 3, ∀ x ∈ S, ∀ y ∈ S,
      (f x = f y ∨ g x = g y) → col x = col y → x = y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x U hx ih =>
    have hfu b : (U.filter fun a => f a = b).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (subset_insert x U))).trans (hf b)
    have hgu b : (U.filter fun a => g a = b).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (subset_insert x U))).trans (hg b)
    obtain ⟨col,hcol⟩ := ih hfu hgu
    let left := U.filter fun y => f y = f x
    let right := U.filter fun y => g y = g x
    have hl : left.card ≤ 1 := by
      have hh := hf (f x)
      rw [filter_insert, if_pos rfl, card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)] at hh
      change left.card + 1 ≤ 2 at hh
      omega
    have hr : right.card ≤ 1 := by
      have hh := hg (g x)
      rw [filter_insert, if_pos rfl, card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)] at hh
      change right.card + 1 ≤ 2 at hh
      omega
    let forbidden := (left ∪ right).image col
    have hforbidden : forbidden.card ≤ 2 :=
      card_image_le.trans ((card_union_le left right).trans (by omega))
    have hne : (univ \ forbidden).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
      change 0 < 3 - forbidden.card
      omega
    obtain ⟨new,hnew⟩ := hne
    have hnot := (mem_sdiff.mp hnew).2
    let next := Function.update col x new
    have differ (y : α) (hy : y ∈ U) (hfy : f y = f x ∨ g y = g x) :
        next y ≠ next x := by
      have hym : y ∈ left ∪ right := by
        rcases hfy with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
      have hyx : y ≠ x := fun e => hx (e ▸ hy)
      intro he
      simp only [next, Function.update_of_ne hyx, Function.update_self] at he
      exact hnot (mem_image.mpr ⟨y,hym,he⟩)
    refine ⟨next,?_⟩
    intro a ha b hb hab hsame
    rcases mem_insert.mp ha with hax | haU
    · subst a
      rcases mem_insert.mp hb with hbx | hbU
      · exact hbx.symm
      · exact (differ b hbU (hab.imp Eq.symm Eq.symm) hsame.symm).elim
    · rcases mem_insert.mp hb with hbx | hbU
      · subst b
        exact (differ a haU hab hsame).elim
      · have hax : a ≠ x := fun e => hx (e ▸ haU)
        have hbx : b ≠ x := fun e => hx (e ▸ hbU)
        exact hcol a haU b hbU hab
          (by simpa only [next, Function.update_of_ne hax, Function.update_of_ne hbx] using hsame)

/-- One pattern and one common color per role suffice for a large subfamily.
The labels are common across the selected lines, so the loss is multiplicative
in the number of roles, independent of the number of vertices. -/
theorem select_lines {α β γ σ ι ℒ : Type*} [Fintype σ] [Nonempty σ] [Fintype ι]
    [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (G : Finset ℒ) (point : ℒ → ι → α) (pattern : α → σ)
    (f : α → β) (g : α → γ)
    (hpoint : ∀ L ∈ G, ∀ i, point L i ∈ S)
    (hf : ∀ b, (S.filter fun a => f a = b).card ≤ 2)
    (hg : ∀ c, (S.filter fun a => g a = c).card ≤ 2) :
    ∃ (G' : Finset ℒ) (pat : ι → σ), G' ⊆ G ∧
      G.card ≤ (Fintype.card σ * 3) ^ Fintype.card ι * G'.card ∧
      (∀ L ∈ G', ∀ i, pattern (point L i) = pat i) ∧
      (∀ i, ∀ L ∈ G', ∀ M ∈ G',
        (f (point L i) = f (point M i) ∨ g (point L i) = g (point M i)) →
        point L i = point M i) := by
  classical
  obtain ⟨col,hcol⟩ := two_fiber_coloring S f g hf hg
  let tag (L : ℒ) (i : ι) := (pattern (point L i), col (point L i))
  let fibers (t : ι → σ × Fin 3) := G.filter fun L => tag L = t
  obtain ⟨t,_,hmax⟩ := exists_max_image univ (fun t => (fibers t).card) univ_nonempty
  have hsum : G.card = ∑ t ∈ univ, (fibers t).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  refine ⟨fibers t, fun i => (t i).1, filter_subset _ _, ?_, ?_, ?_⟩
  · rw [hsum]
    simpa [Fintype.card_fun, Fintype.card_prod, smul_eq_mul] using
      sum_le_card_nsmul univ (fun u => (fibers u).card) _ hmax
  · intro L hL i
    exact congrArg Prod.fst (congrFun (mem_filter.mp hL).2 i)
  · intro i L hL M hM hfg
    obtain ⟨hL,heL⟩ := mem_filter.mp hL
    obtain ⟨hM,heM⟩ := mem_filter.mp hM
    have he := congrArg Prod.snd (congrFun (heL.trans heM.symm) i)
    exact hcol _ (hpoint L hL i) _ (hpoint M hM i) hfg he


open scoped Classical

private def mate₁ (j : Fin 3) : Fin 4 := ![2,1,1] j
private def mate₂ (j : Fin 3) : Fin 4 := ![3,3,2] j

private theorem pairing_codes :
    ∀ a b c e : Fin 4, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      ∃ j : Fin 3, (({a,b} : Finset _) = {0,j.succ} ∧ ({c,e} : Finset _) = {mate₁ j,mate₂ j}) ∨
        (({c,e} : Finset _) = {0,j.succ} ∧ ({a,b} : Finset _) = {mate₁ j,mate₂ j}) := by
  decide +kernel

private theorem same_index_span (A : Fin 4 → ℝ²) {i j u v : Fin 4}
    (h : ({i,j} : Finset _) = {u,v}) : line[ℝ,A i,A j] = line[ℝ,A u,A v] := by
  classical
  have h' : ({A i,A j} : Finset _) = {A u,A v} := by
    simpa [Finset.image_insert, Finset.image_singleton] using congrArg (Finset.image A) h
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    congrArg (fun a : Finset ℝ² => affineSpan ℝ (a : Set ℝ²)) h'

private theorem left_right_different {B : Finset ℝ²} {p a b c e : ℝ²}
    (hpB : p ∉ B) (hp : p ∈ line[ℝ,a,b]) (hq : p ∈ line[ℝ,c,e])
    (hne : line[ℝ,a,b] ≠ line[ℝ,c,e])
    {w : ℝ²} (hwB : w ∈ B) (hwL : w ∈ line[ℝ,a,b]) (hwR : w ∈ line[ℝ,c,e]) : False := by
  have hwp : w ≠ p := fun h => hpB (h ▸ hwB)
  exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hwL hp hwp).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hwR hq hwp))

/-- The colors identify the four anchor points. The choice of two disjoint
secants is then encoded by the mate of color zero, one of three possibilities. -/
theorem choose_anchor_data (B W : Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
    (p : ℝ²) (i : Fin 4) (hpB : p ∉ B) (hWB : W ⊆ B) (hcard : W.card = 4)
    (hcolor : ∀ j : Fin 4, ∃ a ∈ W, χ a = (i,j))
    (hsec : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ e ∈ W,
      a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,e]) :
    ∃ (A : Fin 4 → ℝ²) (j : Fin 3),
      (∀ k, A k ∈ W ∧ χ (A k) = (i,k)) ∧
      (∀ a ∈ W, (χ a).1 = i) ∧
      line[ℝ,A 0,A j.succ] ≠ line[ℝ,A (mate₁ j),A (mate₂ j)] ∧
      p ∈ line[ℝ,A 0,A j.succ] ∧ p ∈ line[ℝ,A (mate₁ j),A (mate₂ j)] := by
  classical
  choose A hA hAc using hcolor
  have hAinj : Function.Injective A := by
    intro u v h
    exact Prod.mk.inj (by rw [← hAc u, ← hAc v, h] : (i,u) = (i,v)) |>.2
  have hAll : univ.image A = W := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hA j
    · rw [card_image_of_injective _ hAinj, card_univ, hcard, Fintype.card_fin]
  have hpre (a : ℝ²) (ha : a ∈ W) : ∃ k, A k = a := by
    rw [← hAll] at ha
    obtain ⟨k,_,hk⟩ := mem_image.mp ha
    exact ⟨k,hk⟩
  have hrow (a : ℝ²) (ha : a ∈ W) : (χ a).1 = i := by
    obtain ⟨j,rfl⟩ := hpre a ha
    rw [hAc]
  obtain ⟨u,hu,v,hv,z,hz,w,hw,huv,hzw,hneq,hp₁,hp₂⟩ := hsec
  obtain ⟨a,rfl⟩ := hpre u hu
  obtain ⟨b,rfl⟩ := hpre v hv
  obtain ⟨c,rfl⟩ := hpre z hz
  obtain ⟨e,rfl⟩ := hpre w hw
  have hcross {x y : Fin 4} (hx : A x ∈ line[ℝ,A a,A b]) (hy : A y ∈ line[ℝ,A c,A e]) :
      x ≠ y := by
    rintro rfl
    exact left_right_different hpB hp₁ hp₂ hneq (hWB (hA _)) hx hy
  obtain ⟨j,hj | hj⟩ := pairing_codes a b c e
    (fun he => huv (congrArg A he))
    (hcross (left_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _))
    (hcross (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _))
    (hcross (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _))
    (hcross (right_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _))
    (fun he => hzw (congrArg A he))
  · refine ⟨A,j,fun k => ⟨hA k,hAc k⟩,hrow,?_⟩
    rw [← same_index_span A hj.1, ← same_index_span A hj.2]
    exact ⟨hneq,hp₁,hp₂⟩
  · refine ⟨A,j,fun k => ⟨hA k,hAc k⟩,hrow,?_⟩
    rw [← same_index_span A hj.1, ← same_index_span A hj.2]
    exact ⟨hneq.symm,hp₂,hp₁⟩

private theorem points_on_line_le (T : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hT (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hU hp)).2
  exact ⟨r, hr.symm⟩

/-- An anchor secant has at most two eligible nonanchor vertices. -/
theorem secant_fibers_le_two {T B X : Finset ℝ²} (hB : B ⊆ T) (hX : X ⊆ T \ B)
    (hT : NonCollinearFor 5 (T : Set ℝ²)) (f : ℝ² → AffineSubspace ℝ ℝ²)
    (hf : ∀ p ∈ X, p ∈ f p ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ f p = line[ℝ,a,b]) :
    ∀ L, (X.filter (fun p => f p = L)).card ≤ 2 := by
  classical
  intro L
  let F := X.filter (fun p => f p = L)
  change F.card ≤ 2
  by_contra! h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨hpX,hpL⟩ := mem_filter.mp hp
  obtain ⟨_,a,ha,b,hb,hab,he⟩ := hf p hpX
  have hdu : (insert a (insert b F)).card = F.card + 2 := by
    have haF : a ∉ F := fun haF => (mem_sdiff.mp (hX (mem_filter.mp haF).1)).2 ha
    have hbF : b ∉ F := fun hbF => (mem_sdiff.mp (hX (mem_filter.mp hbF).1)).2 hb
    rw [card_insert_of_notMem (show a ∉ insert b F by simp [hab,haF]),
      card_insert_of_notMem hbF]
  have hsub : insert a (insert b F) ⊆ T.filter fun z => z ∈ line[ℝ,a,b] := by
    intro z hz
    rcases mem_insert.mp hz with e | hz
    · subst z
      exact mem_filter.mpr ⟨hB ha,left_mem_affineSpan_pair _ _ _⟩
    rcases mem_insert.mp hz with e | hz
    · subst z
      exact mem_filter.mpr ⟨hB hb,right_mem_affineSpan_pair _ _ _⟩
    obtain ⟨hzX,hzL⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_sdiff.mp (hX hzX)).1,by
      rw [← he, hpL, ← hzL]
      exact (hf z hzX).1⟩
  have hbound := (card_le_card hsub).trans (points_on_line_le T hT a b)
  omega


private noncomputable def secant₁ (A : Fin 4 → ℝ²) (j : Fin 3) : AffineSubspace ℝ ℝ² :=
  line[ℝ,A 0,A j.succ]

private noncomputable def secant₂ (A : Fin 4 → ℝ²) (j : Fin 3) : AffineSubspace ℝ ℝ² :=
  line[ℝ,A (mate₁ j),A (mate₂ j)]

/-- A finite line family can choose a common colored matching and injective
assignments for both secants in each role at a loss of at most 9^4. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (_hBT : B ⊆ T)
    (_hT : NonCollinearFor 5 (T : Set ℝ²)) (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
    (G : Finset (AffineSubspace ℝ ℝ²)) (point : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
    (_hpoint : ∀ L ∈ G, ∀ i, point L i ∈ T \ B ∧ ∀ j, ∃ a ∈ W (point L i), χ a = (i,j))
    (_hW : ∀ p ∈ T \ B, W p ⊆ B ∧ (W p).card = 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ e ∈ W p,
        a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,e]),
    ∃ (G' : Finset (AffineSubspace ℝ ℝ²)) (A : ℝ² → Fin 4 → ℝ²) (J : Fin 4 → Fin 3),
      G' ⊆ G ∧ G.card ≤ 6561 * G'.card ∧
      (∀ L ∈ G', ∀ i,
        let p := point L i
        (∀ j, A p j ∈ W p ∧ A p j ∈ B ∧ χ (A p j) = (i,j)) ∧
        secant₁ (A p) (J i) ≠ secant₂ (A p) (J i) ∧
        p ∈ secant₁ (A p) (J i) ∧ p ∈ secant₂ (A p) (J i)) ∧
      (∀ i, ∀ L ∈ G', ∀ M ∈ G',
        (secant₁ (A (point L i)) (J i) = secant₁ (A (point M i)) (J i) ∨
          secant₂ (A (point L i)) (J i) = secant₂ (A (point M i)) (J i)) →
        point L i = point M i)

/-- The remaining geometric step concerns only the retained line family,
with fixed anchor matchings and no collisions of supporting secants in a role. -/
def H2 : Prop :=
  ∀ C K : ℕ, 1 ≤ C → 1 ≤ K → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
    NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (D : Finset (AffineSubspace ℝ ℝ²))
      (point : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (A : ℝ² → Fin 4 → ℝ²) (J : Fin 4 → Fin 3),
    n ^ 2 ≤ K * D.card →
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      3 ≤ (V.filter fun p => p ∈ L).card ∧ Function.Injective (point L) ∧
      (∀ i, let p := point L i
        p ∈ T \ B ∧ p ∈ L ∧ (∀ j, A p j ∈ B ∧ χ (A p j) = (i,j)) ∧
        secant₁ (A p) (J i) ≠ secant₂ (A p) (J i) ∧
        p ∈ secant₁ (A p) (J i) ∧ p ∈ secant₂ (A p) (J i)) ∧
      (∀ i k, i ≠ k → ∀ a b j, A (point L k) j ∉
        line[ℝ,A (point L i) a,A (point L i) b])) →
    (∀ i, ∀ L ∈ D, ∀ M ∈ D,
      (secant₁ (A (point L i)) (J i) = secant₁ (A (point M i)) (J i) ∨
        secant₂ (A (point L i)) (J i) = secant₂ (A (point M i)) (J i)) →
      point L i = point M i) →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      c * (n : ℝ) ≤ (V.filter fun p => MvPolynomial.eval (fun i => p i) P = 0).card

theorem extracted_matching : H1 := by
  classical
  intro T B hBT hT W χ G point hpoint hW
  let X := G.biUnion (fun L => univ.image (point L))
  have hx (L : AffineSubspace ℝ ℝ²) (hL : L ∈ G) (i : Fin 4) : point L i ∈ X :=
    mem_biUnion.mpr ⟨L,hL,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hX (p : ℝ²) (hp : p ∈ X) : p ∈ T \ B ∧
      ∃ i : Fin 4, ∀ j, ∃ a ∈ W p, χ a = (i,j) := by
    obtain ⟨L,hL,hmem⟩ := mem_biUnion.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
    exact ⟨(hpoint L hL i).1,i,(hpoint L hL i).2⟩
  have data (p : ℝ²) (hp : p ∈ X) : ∃ (D : (Fin 4 → ℝ²) × Fin 3),
      (∀ j, D.1 j ∈ W p ∧ D.1 j ∈ B) ∧ Function.Injective D.1 ∧
      (∀ i : Fin 4, (∀ j, ∃ a ∈ W p, χ a = (i,j)) → ∀ j, χ (D.1 j) = (i,j)) ∧
      secant₁ D.1 D.2 ≠ secant₂ D.1 D.2 ∧ p ∈ secant₁ D.1 D.2 ∧ p ∈ secant₂ D.1 D.2 := by
    obtain ⟨hpTB,i,hi⟩ := hX p hp
    obtain ⟨hWB,hcard,hsec⟩ := hW p hpTB
    obtain ⟨A,j,hA,hrow,hpair⟩ := choose_anchor_data B (W p) χ p i
      (mem_sdiff.mp hpTB).2 hWB hcard hi hsec
    refine ⟨(A,j),fun k => ⟨(hA k).1,hWB (hA k).1⟩, ?_, ?_, hpair⟩
    · intro k l he
      exact (Prod.mk.inj ((hA k).2.symm.trans ((congrArg χ he).trans (hA l).2))).2
    · intro i' h' k
      obtain ⟨a,ha,hχ⟩ := h' 0
      have hir : i' = i := (congrArg Prod.fst hχ).symm.trans (hrow a ha)
      exact hir ▸ (hA k).2
  let D (p : ℝ²) : (Fin 4 → ℝ²) × Fin 3 :=
    if hp : p ∈ X then (data p hp).choose else (fun _ => 0,0)
  have hD (p : ℝ²) (hp : p ∈ X) :
      (∀ j, (D p).1 j ∈ W p ∧ (D p).1 j ∈ B) ∧ Function.Injective (D p).1 ∧
      (∀ i : Fin 4, (∀ j, ∃ a ∈ W p, χ a = (i,j)) → ∀ j, χ ((D p).1 j) = (i,j)) ∧
      secant₁ (D p).1 (D p).2 ≠ secant₂ (D p).1 (D p).2 ∧
      p ∈ secant₁ (D p).1 (D p).2 ∧ p ∈ secant₂ (D p).1 (D p).2 := by
    simpa only [D,dif_pos hp] using (data p hp).choose_spec
  let f (p : ℝ²) := secant₁ (D p).1 (D p).2
  let g (p : ℝ²) := secant₂ (D p).1 (D p).2
  have hXsub : X ⊆ T \ B := fun p hp => (hX p hp).1
  have hf : ∀ L, (X.filter fun p => f p = L).card ≤ 2 := by
    apply secant_fibers_le_two hBT hXsub hT f
    intro p hp
    obtain ⟨hB,hinj,_,_,hsec,_⟩ := hD p hp
    exact ⟨hsec,(D p).1 0,(hB _).2, (D p).1 (D p).2.succ,(hB _).2,
      fun h => Fin.succ_ne_zero _ ((hinj h).symm),rfl⟩
  have hg : ∀ L, (X.filter fun p => g p = L).card ≤ 2 := by
    apply secant_fibers_le_two hBT hXsub hT g
    intro p hp
    obtain ⟨hB,hinj,_,_,_,hsec⟩ := hD p hp
    have hmate : ∀ j : Fin 3, mate₁ j ≠ mate₂ j := by decide
    exact ⟨hsec,(D p).1 (mate₁ (D p).2),(hB _).2, (D p).1 (mate₂ (D p).2),(hB _).2,
      fun h => hmate _ (hinj h),rfl⟩
  obtain ⟨G',J,hGG',hcard,hPat,hInj⟩ :=
    select_lines X G point (fun p => (D p).2) f g hx hf hg
  refine ⟨G',fun p => (D p).1,J,hGG',by simpa using hcard,?_ ,?_⟩
  · intro L hL i
    have hLi := hpoint L (hGG' hL) i
    have hDi := hD (point L i) (hx L (hGG' hL) i)
    have hEq := hPat L hL i
    refine ⟨fun j => ⟨(hDi.1 j).1,(hDi.1 j).2,hDi.2.2.1 i hLi.2 j⟩,?_⟩
    rw [← hEq]
    exact hDi.2.2.2
  · intro i L hL M hM h
    apply hInj i L hL M hM
    simpa only [f, g, hPat L hL i, hPat M hM i] using h



theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1.H2 := by
  classical
  intro select structural s C hs hC
  let K := 3 * s * 6561
  have hspos : 0 < s := by omega
  obtain ⟨d,c,hc,N,hN⟩ := structural C K hC (Nat.succ_le_of_lt (by dsimp [K]; positivity))
  refine ⟨d,c,hc,N,?_⟩
  intro n hn T V B Vhi hTn hBV hVT _ hNC hBC _ _ W χ G Ghi hGiG _ _ _ hGhi _ _ hW hThree hG
  let point (L : AffineSubspace ℝ ℝ²) (i : Fin 4) :=
    if hL : L ∈ Ghi then (Classical.choose (hG L (hGiG hL)).2.2.2) i else 0
  have hp (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ghi) :
      Function.Injective (point L) ∧ ∀ i,
        point L i ∈ T ∧ point L i ∈ L ∧ ∀ j, ∃ a ∈ W (point L i), χ a = (i,j) := by
    have h := (hG L (hGiG hL)).2.2.2
    exact ⟨by simpa only [point, dif_pos hL] using h.choose.injective,
      by simpa only [point, dif_pos hL] using h.choose_spec⟩
  have out (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ghi) (i : Fin 4) : point L i ∈ T \ B := by
    have hi := (hp L hL).2 i
    exact mem_sdiff.mpr ⟨hi.1,(hG L (hGiG hL)).2.1 _ hi.1 hi.2.1⟩
  obtain ⟨D,A,J,hD,hcard,hA,hinj⟩ := select T B (hBV.trans hVT) hNC W χ Ghi point
    (fun L hL i => ⟨out L hL i,((hp L hL).2 i).2.2⟩)
    (fun p hp => hW _ (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have enough : n ^ 2 ≤ K * D.card := by
    calc
      n ^ 2 ≤ 2 * n ^ 2 := by omega
      _ ≤ 3 * s * Ghi.card := hGhi
      _ ≤ 3 * s * (6561 * D.card) := Nat.mul_le_mul_left _ hcard
      _ = K * D.card := by dsimp [K]; ring
  apply hN n hn T V B hTn hBV hVT hNC hBC χ D point A J enough _ hinj
  intro L hL
  have hLD := hD hL
  have hLG := hGiG hLD
  have hPL := hp L hLD
  refine ⟨(hG L hLG).1, hThree L hLG, hPL.1, ?_, ?_⟩
  · intro i
    obtain ⟨hAi,hdiff,hf,hg⟩ := hA L hL i
    exact ⟨out L hLD i,(hPL.2 i).2.1,fun j => (hAi j).2,hdiff,hf,hg⟩
  · intro i k hik a b j
    have hi := hPL.2 i
    have hk := hPL.2 k
    exact (hG L hLG).2.2.1 _ hi.1 hi.2.1 _ hk.1 hk.2.1
      (fun h => hik (hPL.1 h)) _ ((hA L hL i).1 a).1 _ ((hA L hL i).1 b).1
      _ ((hA L hL k).1 j).1

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1
