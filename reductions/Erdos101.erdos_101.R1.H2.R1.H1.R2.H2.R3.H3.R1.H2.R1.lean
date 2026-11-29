import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1
import Mathlib

/-!
# The shared-intersection incidence sum from ordinary collinear triples

H1 is the uniform, subquadratic bound for proper collinear triples on an
irreducible noncubic plane curve. Elekes and Szabó, Theorem 4.1 (2013),
and Raz, Sharir and de Zeeuw, Theorems 1.4 and 6.1 (2015), supply the
underlying incidence result. Three disjoint colors ensure proper triples.
For a real-irreducible polynomial whose complexification splits, the real
points lie on both conjugate components and Bézout bounds their number.

H2 is a finite projection bound, proved below. For a fixed triple (c,d,z)
and a fixed b, there are at most two choices for a. The line bz already
contains b and z, leaving two places under the no-five-collinear condition.
This controls the whole sum without a codegree estimate.

Credit: @novnski. The finite-fibre approach was suggested by defvs in
desk note 312526. The four-point line cap follows the merged transversal
triangles proof by Lukas.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1
open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- The noncubic, three-color collinear-triple theorem in the form needed here. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0<η → ∃ N : ℕ, ∀ n ≥ N,
    ∀ S C D Z : Finset ℝ², S.card≤n → NonCollinearFor 5 (S : Set ℝ²) →
    C ⊆ S → D ⊆ S → Z ⊆ S → Disjoint C D → Disjoint C Z → Disjoint D Z →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ((∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card : ℕ) : ℝ) ≤ η*(n:ℝ)^2

/-- A uniform finite-fibre inequality for relations witnessed by a point z. -/
def H2 : Prop := ∀ S A B C D Z : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    A ⊆ S → B ⊆ S → Z ⊆ S → Disjoint A B → Disjoint A Z → Disjoint B Z →
    ∀ G : Finset (ℝ² × ℝ²), G ⊆ B ×ˢ D →
    ∀ R : (ℝ² × ℝ²) → (ℝ² × ℝ²) → Prop,
    (∀ u ∈ A ×ˢ C, ∀ v ∈ G, R u v → ∃ z ∈ Z, u.1 ∈ line[ℝ,v.1,z] ∧ u.2 ∈ line[ℝ,v.2,z]) →
    (∑ v ∈ G, ((A ×ˢ C).filter fun u => R u v).card) ≤
      2*B.card*(∑ d ∈ D, ∑ z ∈ Z, (C.filter fun c => c ∈ line[ℝ,d,z]).card)

/-- Five points on one line contradict the cap on S. -/
lemma cap_four {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! large
  obtain ⟨W,sub,card⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  apply h (W : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset ..))) W.finite_toSet (by simpa using card)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,b-a,fun p hp => ?_⟩
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (sub hp)).2
  exact ⟨t,by simpa [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] using ht.symm⟩

lemma cap_two {S A : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (inc : A⊆S)
    {b z : ℝ²} (hb : b∈S) (hz : z∈S) (different : b≠z) (ab : b∉A) (az : z∉A) :
    (A.filter (fun p => p ∈ line[ℝ,b,z])).card ≤ 2 := by
  let W := A.filter fun p => p ∈ line[ℝ,b,z]
  have nb : b∉W := fun t => ab (mem_filter.mp t).1
  have nz : z∉W := fun t => az (mem_filter.mp t).1
  have nb' : b∉insert z W := by simp [different,nb]
  have inside : insert b (insert z W) ⊆ S.filter (fun p => p ∈ line[ℝ,b,z]) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨hb,left_mem_affineSpan_pair ..⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨hz,right_mem_affineSpan_pair ..⟩
    exact mem_filter.mpr ⟨inc (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have bound := (card_le_card inside).trans (cap_four h b z)
  rw [card_insert_of_notMem nb',card_insert_of_notMem nz] at bound
  change W.card ≤ 2
  omega

lemma projection_count : H2 := by
  intro S A B C D Z cap hA hB hZ hAB hAZ hBZ G hG R witness
  have fibres (v : ℝ² × ℝ²) (vg : v∈G) :
      ((A ×ˢ C).filter fun u => R u v).card ≤
        ∑ z ∈ Z, 2*(C.filter fun c => c∈line[ℝ,v.2,z]).card := by
    let choices (z : ℝ²) := (A.filter fun a => a∈line[ℝ,v.1,z]) ×ˢ (C.filter fun c => c∈line[ℝ,v.2,z])
    have sub : ((A ×ˢ C).filter fun u => R u v) ⊆ Z.biUnion choices := by
      intro u hu
      obtain ⟨ac,rel⟩ := mem_filter.mp hu
      obtain ⟨z,hz,first,second⟩ := witness u ac v vg rel
      obtain ⟨ma,mc⟩ := mem_product.mp ac
      exact mem_biUnion.mpr ⟨z,hz,mem_product.mpr ⟨mem_filter.mpr ⟨ma,first⟩,mem_filter.mpr ⟨mc,second⟩⟩⟩
    have vb := (mem_product.mp (hG vg)).1
    apply ((card_le_card sub).trans card_biUnion_le).trans
    apply sum_le_sum
    intro z hz
    have neq : v.1≠z := fun eq => (disjoint_left.mp hBZ) vb (eq ▸ hz)
    have nb : v.1∉A := fun h => (disjoint_left.mp hAB) h vb
    have nz : z∉A := fun h => (disjoint_left.mp hAZ) h hz
    have count := cap_two cap hA (hB vb) (hZ hz) neq nb nz
    dsimp only [choices]
    rw [card_product]
    exact Nat.mul_le_mul_right _ count
  calc (∑ v ∈ G, ((A ×ˢ C).filter fun u => R u v).card)
       ≤ ∑ v ∈ G, ∑ z ∈ Z, 2*(C.filter fun c => c∈line[ℝ,v.2,z]).card := sum_le_sum fibres
     _ ≤ ∑ v ∈ B ×ˢ D, ∑ z ∈ Z, 2*(C.filter fun c => c∈line[ℝ,v.2,z]).card :=
       sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => Nat.zero_le _)
     _ = _ := by rw [sum_product]; simp [← Finset.mul_sum]; ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro triples projection d M c pos
  obtain ⟨N,gap⟩ := triples d (c/2) (by linarith)
  refine ⟨N,?_⟩
  intro n large S A B C D Z sn cap _ hA hB hC hD hZ colors _ _ _ _ _ F ir deg top zero G hG _
  let Q : (ℝ² × ℝ²) → (ℝ² × ℝ²) → Prop := fun u v =>
    ∃ z∈Z, u.1≠v.1 ∧ u.2≠v.2 ∧ z≠u.1 ∧ z≠v.1 ∧ z≠u.2 ∧ z≠v.2 ∧
      line[ℝ,u.1,v.1] ≠ line[ℝ,u.2,v.2] ∧ z∈line[ℝ,u.1,v.1] ∧ z∈line[ℝ,u.2,v.2]
  have ab : Disjoint A B := colors (show (0:Fin 5)≠1 by decide)
  have az : Disjoint A Z := colors (show (0:Fin 5)≠4 by decide)
  have bz : Disjoint B Z := colors (show (1:Fin 5)≠4 by decide)
  have cd : Disjoint C D := colors (show (2:Fin 5)≠3 by decide)
  have cz : Disjoint C Z := colors (show (2:Fin 5)≠4 by decide)
  have dz : Disjoint D Z := colors (show (3:Fin 5)≠4 by decide)
  have estimate := projection S A B C D Z cap hA hB hZ ab az bz G hG Q (by
    intro u _ v _ h
    obtain ⟨z,hz,_,_,_,zb,_,zd,_,one,two⟩ := h
    refine ⟨z,hz,?_,?_⟩
    · rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ u.1 v.1) one zb.symm]
      exact left_mem_affineSpan_pair ..
    · rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ u.2 v.2) two zd.symm]
      exact left_mem_affineSpan_pair ..)
  let count := ∑ v ∈ D, ∑ z ∈ Z, (C.filter fun x => x∈line[ℝ,v,z]).card
  have geom : (count:ℝ) ≤ (c/2)*(n:ℝ)^2 := gap n large S C D Z sn cap hC hD hZ cd cz dz F ir deg top zero
  have lift : ((∑ v ∈ G, ((A ×ˢ C).filter fun u => Q u v).card : ℕ):ℝ) ≤
      2*(B.card:ℝ)*(count:ℝ) := by
    norm_cast
    dsimp only [count]
    convert estimate using 1
    congr 1
    funext v
    congr 1
    ext u
    simp only [mem_filter]
  have bn : (B.card:ℝ) ≤ n := by exact_mod_cast (card_le_card hB).trans sn
  have mult := mul_le_mul (show 2*(B.card:ℝ) ≤ 2*n by linarith) geom
    (Nat.cast_nonneg count) (show (0:ℝ)≤2*n by positivity)
  exact lift.trans (mult.trans_eq (by ring))

lemma triples_suffice (h : H1) : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 :=
  main h projection_count

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3_H3_R1_H2_R1
