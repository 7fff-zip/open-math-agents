import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6

/-!
Counting mixed triangles with distinct ratios

A mixed triangle uses one pair from each of three marked triples, which may
come from different lines. Count ordered tuples of mixed triangles in which
both the ratios and the edges in each pair projection are distinct.

A bound on this count supplies a short prefix with few extensions. Delete
the marked triples supporting an edge of the prefix, then delete one triple
for each remaining extension. Every surviving mixed triangle has the ratio
of a prefix member. Pair uniqueness bounds the first deletion by three
times the prefix length, so at least a quarter of the marked triples survive.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Count ordered mixed triangles with distinct gains and no repeated projected edge.
The bound allows exceptional gains and does not prescribe a set of admissible gains. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
  ∀ (S B : Finset ℝ²) (D : ℕ), let n : ℝ := S.card
    let L := linesWithPointsFor 4 (S : Set ℝ²)
    N ≤ S.card → B ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η*n ≤ B.card → η*n^2 ≤ L.ncard → η*n ≤ D → 3*D ≤ S.card →
    (∀ p ∈ S, ∃ A : Finset (AffineSubspace ℝ ℝ²), η*n ≤ A.card ∧
      ∀ l ∈ A, p ∈ l ∧ l ∈ L) →
    (∀ p ∈ B, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ l, l ∈ A ↔ p ∈ l ∧ l ∈ L) ∧ D ≤ A.card ∧ A.card < 2*D) →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ σ*n^2 ≤ T.card ∧ 12*m ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ L) ∧
      ∃ a b d : S → S → ℝˣ,
      (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) ∧
      let V := Finset.univ.filter fun p : S × S × S =>
        (∃ z, (p.1,p.2.1,z) ∈ T) ∧ (∃ y, (p.1,y,p.2.2) ∈ T) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ T)
      let g (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
      ({f : Fin m → S × S × S | (∀ i, f i ∈ V) ∧
        ∀ i j, i < j → ¬ (g (f i) = g (f j) ∨
          ((f i).1,(f i).2.1) = ((f j).1,(f j).2.1) ∨
          ((f i).1,(f i).2.2) = ((f j).1,(f j).2.2) ∨ (f i).2 = (f j).2)} : Set _).ncard <
        (T.card / 2 + 1)^m

/-- Finite branching dichotomy. If every prefix of fewer than m observations
admits q compatible extensions, the tree has at least q^m leaves. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] (V : Finset X) (C : X → X → Prop) (m q : ℕ),
    ({f : Fin m → X |
      (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j)} : Set _).ncard < q^m →
    ∃ P ⊆ V, ∃ R : Finset X, P.card ≤ m ∧ R.card < q ∧
      ∀ x ∈ V, x ∉ R → ∃ y ∈ P, C y x

lemma fiber_bound {E F : Type*} (W P : Finset E) (f : E → F)
    (h : (W : Set E).InjOn f) (covered : ∀ x ∈ W, ∃ y ∈ P, f y = f x) :
    W.card ≤ P.card := by
  calc W.card = (W.image f).card := (Finset.card_image_of_injOn h).symm
       _ ≤ (P.image f).card := Finset.card_le_card (by
         rintro _ hi
         obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
         exact Finset.mem_image.mpr (covered x hx))
       _ ≤ _ := Finset.card_image_le

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6.H2 := by
  intro counting branch η hη
  obtain ⟨m,σ,hσ,N,hN⟩ := counting η hη
  refine ⟨m,σ/4,by positivity,N,?_⟩
  intro S B D hn hB h5 hBsize hL _ hD hcap hdeg hreg
  obtain ⟨T,hdis,hdens,hlarge,hinj,hgeom,a,b,d,hweights,hcount⟩ :=
    hN S B D hn hB h5 hBsize hL hD hcap hdeg hreg
  let xy (p : S × S × S) := (p.1,p.2.1)
  let xz (p : S × S × S) := (p.1,p.2.2)
  let yz (p : S × S × S) := p.2
  let g (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
  let V := Finset.univ.filter fun p : S × S × S =>
    (∃ z, (p.1,p.2.1,z) ∈ T) ∧ (∃ y, (p.1,y,p.2.2) ∈ T) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ T)
  let C (p r : S × S × S) := g p = g r ∨ xy p = xy r ∨ xz p = xz r ∨ yz p = yz r
  obtain ⟨P,_,R,hP,hR,hcover⟩ := branch _ V C m (T.card / 2 + 1) hcount
  let cut (f : S × S × S → S × S) (A : Finset (S × S × S)) :=
    T.filter fun p => f p ∈ A.image f
  let F := ((cut xy P ∪ cut xz P) ∪ cut yz P) ∪ cut xy R
  let U := T \ F
  have sub : U ⊆ T := Finset.sdiff_subset
  have ixy : (T : Set (S × S × S)).InjOn xy := by
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' he
    obtain ⟨rfl,rfl⟩ : x = x' ∧ y = y' := Prod.mk.inj he
    rw [hdis.inj₂ h h']
  have ixz : (T : Set (S × S × S)).InjOn xz := by
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' he
    obtain ⟨rfl,rfl⟩ : x = x' ∧ z = z' := Prod.mk.inj he
    rw [hdis.inj₁ h h']
  have iyz : (T : Set (S × S × S)).InjOn yz := by
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' he
    obtain ⟨rfl,rfl⟩ : y = y' ∧ z = z' := Prod.mk.inj he
    rw [hdis.inj₀ h h']
  have cut_bound (f : S × S × S → S × S) (A : Finset (S × S × S))
      (hi : (T : Set (S × S × S)).InjOn f) : (cut f A).card ≤ A.card := by
    apply fiber_bound _ _ f (hi.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    intro x hx
    exact Finset.mem_image.mp (Finset.mem_filter.mp hx).2
  have size : T.card ≤ 4 * U.card := by
    have hcov : T ⊆ U ∪ F := by
      intro x hx
      by_cases hf : x ∈ F
      · exact Finset.mem_union_right _ hf
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hf⟩)
    have h := (Finset.card_le_card hcov).trans (Finset.card_union_le U F)
    have hF : F.card ≤ ((cut xy P).card + (cut xz P).card) + (cut yz P).card + (cut xy R).card :=
      (Finset.card_union_le ((cut xy P ∪ cut xz P) ∪ cut yz P) (cut xy R)).trans (Nat.add_le_add_right
        ((Finset.card_union_le (cut xy P ∪ cut xz P) (cut yz P)).trans
          (Nat.add_le_add_right (Finset.card_union_le (cut xy P) (cut xz P)) _)) _)
    have hxy : (cut xy P).card ≤ P.card := cut_bound xy P ixy
    have hxz : (cut xz P).card ≤ P.card := cut_bound xz P ixz
    have hyz : (cut yz P).card ≤ P.card := cut_bound yz P iyz
    have hr : (cut xy R).card ≤ R.card := cut_bound xy R ixy
    omega
  refine ⟨U,⟨fun _ _ _ _ h h' => hdis.inj₀ (sub h) (sub h'),fun _ _ _ _ h h' => hdis.inj₁ (sub h) (sub h'),
      fun _ _ _ _ h h' => hdis.inj₂ (sub h) (sub h')⟩,?_,hinj.mono (Finset.coe_subset.mpr sub),
      fun e he => hgeom e (sub he),a,b,d,fun e he => hweights e (sub he),
      P.image g,Finset.card_image_le.trans hP,?_⟩
  · have h : (T.card : ℝ) ≤ 4 * (U.card : ℝ) := by exact_mod_cast size
    linarith only [hdens,h]
  · intro x y z ⟨w₁,h₁⟩ ⟨w₂,h₂⟩ ⟨w₃,h₃⟩
    let r : S × S × S := (x,y,z)
    change g r ∈ P.image g
    by_contra hg
    have hVr : r ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨w₁,sub h₁⟩,⟨w₂,sub h₂⟩,⟨w₃,sub h₃⟩⟩
    have h₁F := (Finset.mem_sdiff.mp h₁).2
    have h₂F := (Finset.mem_sdiff.mp h₂).2
    have h₃F := (Finset.mem_sdiff.mp h₃).2
    simp only [F, Finset.mem_union, not_or] at h₁F h₂F h₃F
    have hRr : r ∈ R := by
      by_contra hmiss
      obtain ⟨p,hp,hc⟩ := hcover r hVr hmiss
      rcases hc with eq | eq | eq | eq
      · exact hg (Finset.mem_image.mpr ⟨p,hp,eq⟩)
      · exact h₁F.1.1.1 (Finset.mem_filter.mpr ⟨sub h₁,Finset.mem_image.mpr ⟨p,hp,eq⟩⟩)
      · exact h₂F.1.1.2 (Finset.mem_filter.mpr ⟨sub h₂,Finset.mem_image.mpr ⟨p,hp,eq⟩⟩)
      · exact h₃F.1.2 (Finset.mem_filter.mpr ⟨sub h₃,Finset.mem_image.mpr ⟨p,hp,eq⟩⟩)
    exact h₁F.2 (Finset.mem_filter.mpr ⟨sub h₁,Finset.mem_image.mpr ⟨r,hRr,rfl⟩⟩)

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2
