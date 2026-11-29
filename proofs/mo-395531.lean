import OMAStatements.S_mo_395531
import Mathlib

/-!
Proof of mo-395531 (common basis property), the answer is yes.

For a set T of indices let X T be the intersection of the V j, j in T, and Y T the sum of the
X T' over the T' strictly containing T. Subspaces spanned by subsets of one basis are closed under
intersection and satisfy A ⊓ (sum of C_s) ≤ sum of (A ⊓ C_s); with the given common bases this
gives D1 (A = X T) and D2 (A = W i) below. For each T choose a set B_T inside X T, linearly
independent modulo Y T, spanning X T modulo Y T, and such that B_T ∩ W i spans W i ⊓ X T modulo
Y T for every i (built along the chain by extending independent sets). The union B of the B_T is
linearly independent (add the B_T by nondecreasing size of T and use D1), X T is spanned by
B ∩ X T, and W i ⊓ X T is spanned by B ∩ W i (downward induction on T, modular law and D2).
Finally B is extended to a basis of the whole space.
-/

namespace OMA.P_mo_395531

open Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- `U` is spanned by a subset of the basis `b`. -/
def Coord {κ : Type*} (b : Module.Basis κ K E) (U : Submodule K E) : Prop :=
  ∃ S : Set κ, U = span K (b '' S)

lemma Coord.iInf_finset {κ σ : Type*} (b : Module.Basis κ K E) (T : Finset σ)
    (C : σ → Submodule K E) (hC : ∀ s ∈ T, Coord b (C s)) : Coord b (⨅ s ∈ T, C s) := by
  classical
  choose! S hS using hC
  refine ⟨⋂ s ∈ T, S s, ?_⟩
  ext x
  simp only [Submodule.mem_iInf, Module.Basis.mem_span_image, Set.subset_iInter_iff]
  constructor
  · intro h s hs
    have := h s hs
    rw [hS s hs, Module.Basis.mem_span_image] at this
    exact this
  · intro h s hs
    rw [hS s hs, Module.Basis.mem_span_image]
    exact h s hs

lemma Coord.distrib {κ σ : Type*} (b : Module.Basis κ K E) (A : Submodule K E)
    (C : σ → Submodule K E) (I : Set σ) (hA : Coord b A) (hC : ∀ s ∈ I, Coord b (C s)) :
    A ⊓ ⨆ s ∈ I, C s ≤ ⨆ s ∈ I, A ⊓ C s := by
  obtain ⟨SA, rfl⟩ := hA
  choose! S hS using hC
  have h1 : ⨆ s ∈ I, C s = span K (b '' ⋃ s ∈ I, S s) := by
    rw [Set.image_iUnion₂, Submodule.span_iUnion₂]
    exact iSup_congr fun s => iSup_congr fun hs => hS s hs
  rintro x ⟨hxA, hxC⟩
  rw [SetLike.mem_coe] at hxA hxC
  rw [h1] at hxC
  rw [Module.Basis.mem_span_image] at hxA hxC
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hkA := hxA hk
  have hkC := hxC hk
  simp only [Set.mem_iUnion] at hkC
  obtain ⟨s, hs, hks⟩ := hkC
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨subset_span ⟨k, hkA, rfl⟩, ?_⟩)
  rw [SetLike.mem_coe, hS s hs]
  exact subset_span ⟨k, hks, rfl⟩

lemma ext_step (Y Z : Submodule K E) (s : Set E) (hs : LinearIndepOn K Y.mkQ s)
    (hsZ : s ⊆ Z) :
    ∃ B : Set E, B ⊆ Z ∧ s ⊆ B ∧ LinearIndepOn K Y.mkQ B ∧ Z ≤ span K B ⊔ Y := by
  obtain ⟨B, hBZ, hsB, hspan, hB⟩ := exists_linearIndepOn_extension hs hsZ
  refine ⟨B, hBZ, hsB, hB, fun x hx => ?_⟩
  have h1 : Y.mkQ x ∈ span K (Y.mkQ '' B) := hspan ⟨x, hx, rfl⟩
  rw [← Submodule.map_span] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have h2 : x - y ∈ Y := (Submodule.Quotient.eq Y).mp hyx.symm
  have h3 : x = y + (x - y) := by abel
  rw [h3]
  exact Submodule.add_mem_sup hy h2

lemma flag {ι : Type*} [LinearOrder ι] [Fintype ι] (Y Z : Submodule K E)
    (W : ι → Submodule K E) (hW : Monotone W) :
    ∃ B : Set E, B ⊆ Z ∧ LinearIndepOn K Y.mkQ B ∧ Z ≤ span K B ⊔ Y ∧
      ∀ i, W i ⊓ Z ≤ span K (B ∩ W i) ⊔ Y := by
  classical
  have key : ∀ s : Finset ι, ∃ B : Set E, B ⊆ Z ∧ (∀ a, (∀ x ∈ s, x < a) → B ⊆ W a) ∧
      LinearIndepOn K Y.mkQ B ∧ ∀ i ∈ s, W i ⊓ Z ≤ span K (B ∩ W i) ⊔ Y := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      exact ⟨∅, Set.empty_subset _, fun _ _ => Set.empty_subset _, linearIndepOn_empty _ _,
        by simp⟩
    | insert a s ha ih =>
      obtain ⟨B, hBZ, hBW, hB, hspan⟩ := ih
      obtain ⟨B', hB'Z, hBB', hB', hspan'⟩ :=
        ext_step Y (W a ⊓ Z) B hB (fun x hx => ⟨hBW a ha hx, hBZ hx⟩)
      refine ⟨B', fun x hx => (hB'Z hx).2,
        fun a' ha' x hx => hW (ha' a (Finset.mem_insert_self a s)).le (hB'Z hx).1, hB',
        fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hspan'.trans (sup_le_sup_right (span_mono (Set.subset_inter le_rfl fun x hx => (hB'Z hx).1)) _)
      · exact (hspan i hi).trans
          (sup_le_sup_right (span_mono (Set.inter_subset_inter_left _ hBB')) _)
  obtain ⟨B, hBZ, -, hB, hspan⟩ := key Finset.univ
  obtain ⟨B', hB'Z, hBB', hB', hspan'⟩ := ext_step Y Z B hB hBZ
  exact ⟨B', hB'Z, hB', hspan', fun i => (hspan i (Finset.mem_univ i)).trans
    (sup_le_sup_right (span_mono (Set.inter_subset_inter_left _ hBB')) _)⟩

/-- The intersection of the `V j`, `j ∈ T`. -/
def X {p : ℕ} (V : Fin p → Submodule K E) (T : Finset (Fin p)) : Submodule K E :=
  ⨅ j ∈ T, V j

lemma X_anti {p : ℕ} (V : Fin p → Submodule K E) {T T' : Finset (Fin p)} (h : T ⊆ T') :
    X V T' ≤ X V T :=
  le_iInf₂ fun j hj => iInf₂_le j (h hj)

lemma X_union {p : ℕ} (V : Fin p → Submodule K E) (T T' : Finset (Fin p)) :
    X V T ⊓ X V T' = X V (T ∪ T') := by
  classical
  unfold X
  rw [Finset.iInf_union]

theorem core {p : ℕ} {ι : Type*} [LinearOrder ι] [Fintype ι]
    (V : Fin p → Submodule K E) (W : ι → Submodule K E) (hW : Monotone W)
    (D1 : ∀ (T : Finset (Fin p)) (I : Set (Finset (Fin p))),
      X V T ⊓ ⨆ T' ∈ I, X V T' ≤ ⨆ T' ∈ I, X V T ⊓ X V T')
    (D2 : ∀ (i : ι) (I : Set (Finset (Fin p))),
      W i ⊓ ⨆ T' ∈ I, X V T' ≤ ⨆ T' ∈ I, W i ⊓ X V T') :
    ∃ B : Set E, LinearIndepOn K id B ∧ (∀ j, V j ≤ span K (B ∩ V j)) ∧
      ∀ i, W i ≤ span K (B ∩ W i) := by
  classical
  let Y : Finset (Fin p) → Submodule K E :=
    fun T => ⨆ T' ∈ {T' : Finset (Fin p) | T ⊂ T'}, X V T'
  have hflag := fun T => flag (Y T) (X V T) W hW
  choose Bf hBX hBli hBspan hBW using hflag
  have hBid : ∀ T, LinearIndepOn K id (Bf T) := fun T => (hBli T).of_comp
  have hBdisj : ∀ T, Disjoint (span K (Bf T)) (Y T) := by
    intro T
    have := Submodule.range_ker_disjoint (f := (Y T).mkQ) (v := ((↑) : Bf T → E)) (hBli T)
    simpa using this
  have hli : ∀ 𝒜 : Finset (Finset (Fin p)), LinearIndepOn K id (⋃ T ∈ 𝒜, Bf T) := by
    intro 𝒜
    refine Finset.induction_on_min_value (f := Finset.card)
      (motive := fun 𝒜 => LinearIndepOn K id (⋃ T ∈ 𝒜, Bf T)) 𝒜 (by simp) ?_
    · intro T 𝒜 hT hmin ih
      rw [Finset.set_biUnion_insert]
      refine (hBid T).id_union ih ?_
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have h1 : x ∈ X V T := span_le.mpr (hBX T) hx1
      have h2 : x ∈ ⨆ T' ∈ (𝒜 : Set (Finset (Fin p))), X V T' := by
        refine (span_le.mpr ?_) hx2
        intro y hy
        simp only [Set.mem_iUnion] at hy
        obtain ⟨T', hT', hy⟩ := hy
        exact Submodule.mem_iSup_of_mem T'
          (Submodule.mem_iSup_of_mem (Finset.mem_coe.mpr hT') (hBX T' hy))
      have h4 : x ∈ ⨆ T' ∈ (𝒜 : Set (Finset (Fin p))), X V T ⊓ X V T' := D1 T _ ⟨h1, h2⟩
      have h3 : x ∈ Y T := by
        have h5 : (⨆ T' ∈ (𝒜 : Set (Finset (Fin p))), X V T ⊓ X V T') ≤ Y T := by
          refine iSup₂_le fun T' hT' => ?_
          rw [X_union]
          have hlt : T ⊂ T ∪ T' := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_union_left, fun heq => ?_⟩
            have hsub : T' ⊆ T := by
              rw [heq]; exact Finset.subset_union_right
            have := Finset.eq_of_subset_of_card_le hsub (hmin T' (Finset.mem_coe.mp hT'))
            exact hT (this ▸ Finset.mem_coe.mp hT')
          exact le_iSup₂_of_le (T ∪ T') hlt le_rfl
        exact h5 h4
      exact (Submodule.disjoint_def.mp (hBdisj T)) x hx1 h3
  let B : Set E := ⋃ T, Bf T
  have hBsub : ∀ T, Bf T ⊆ B := fun T => Set.subset_iUnion Bf T
  have hX : ∀ T, X V T ≤ span K (B ∩ X V T) := by
    intro T
    induction T using WellFoundedGT.induction with
    | _ T ih =>
      refine (hBspan T).trans (sup_le (span_mono (Set.subset_inter (hBsub T) (hBX T))) ?_)
      exact iSup₂_le fun T' hT' =>
        (ih T' hT').trans (span_mono (Set.inter_subset_inter_right _ fun x hx => X_anti V hT'.subset hx))
  have hWX : ∀ i T, W i ⊓ X V T ≤ span K (B ∩ W i) := by
    intro i T
    induction T using WellFoundedGT.induction with
    | _ T ih =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hBW T i hx)
      have hyW : y ∈ W i := span_le.mpr (fun u hu => hu.2) hy
      have hy' : y ∈ span K (B ∩ W i) := span_mono (Set.inter_subset_inter_left _ (hBsub T)) hy
      have hzW : z ∈ W i := by
        have := (W i).sub_mem hx.1 hyW
        simpa using this
      have hz' : z ∈ ⨆ T' ∈ {T' : Finset (Fin p) | T ⊂ T'}, W i ⊓ X V T' := D2 i _ ⟨hzW, hz⟩
      exact Submodule.add_mem _ hy' ((iSup₂_le fun T' hT' => ih T' hT') hz')
  refine ⟨B, ?_, fun j => ?_, fun i => ?_⟩
  · have := hli Finset.univ
    simpa [B] using this
  · have := hX {j}
    simpa [X] using this
  · have := hWX i ∅
    simpa [X] using this

end OMA.P_mo_395531

open OMA.P_mo_395531

theorem OMA.solution : type_of% @OMA.S_mo_395531.main := by
  intro F _ n p q hq V W hVW hW
  classical
  have hc : ∀ i : Fin q, ∃ b : Module.Basis (Fin n) F (Fin n → F),
      Coord b (W i) ∧ ∀ T, Coord b (X V T) := by
    intro i
    obtain ⟨b, hb⟩ := hVW i
    exact ⟨b, hb _ (Set.mem_insert _ _), fun T => Coord.iInf_finset b T V
      (fun j _ => hb _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩))⟩
  have D1 : ∀ (T : Finset (Fin p)) (I : Set (Finset (Fin p))),
      X V T ⊓ ⨆ T' ∈ I, X V T' ≤ ⨆ T' ∈ I, X V T ⊓ X V T' := by
    intro T I
    obtain ⟨b, -, hb⟩ := hc ⟨0, hq⟩
    exact Coord.distrib b _ _ I (hb T) (fun T' _ => hb T')
  have D2 : ∀ (i : Fin q) (I : Set (Finset (Fin p))),
      W i ⊓ ⨆ T' ∈ I, X V T' ≤ ⨆ T' ∈ I, W i ⊓ X V T' := by
    intro i I
    obtain ⟨b, hbW, hb⟩ := hc i
    exact Coord.distrib b _ _ I hbW (fun T' _ => hb T')
  obtain ⟨B, hB, hBV, hBW⟩ := core V W hW.monotone D1 D2
  let b0 := Module.Basis.extend hB
  let e := b0.indexEquiv (Pi.basisFun F (Fin n))
  let b := b0.reindex e
  refine ⟨b, ?_⟩
  have key : ∀ U : Submodule F (Fin n → F), U ≤ Submodule.span F (B ∩ U) →
      ∃ S : Set (Fin n), U = Submodule.span F (b '' S) := by
    intro U hU
    refine ⟨{k | b k ∈ U}, le_antisymm (hU.trans (Submodule.span_mono ?_))
      (Submodule.span_le.mpr ?_)⟩
    · rintro x ⟨hxB, hxU⟩
      have hx' : x ∈ hB.extend (Set.subset_univ B) := Module.Basis.subset_extend hB hxB
      have hbx : b (e ⟨x, hx'⟩) = x := by
        simp [b, b0, Module.Basis.coe_extend]
      exact ⟨e ⟨x, hx'⟩, show b (e ⟨x, hx'⟩) ∈ U by rw [hbx]; exact hxU, hbx⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact hk
  rintro U (⟨j, rfl⟩ | ⟨i, rfl⟩)
  · exact key _ (hBV j)
  · exact key _ (hBW i)
