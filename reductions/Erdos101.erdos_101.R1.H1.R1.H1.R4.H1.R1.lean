import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

/-!
Sample points with replacement and form the square interpolation matrix
for the monomials of bidegree at most (d,d). The geometric question is
whether quadratically many four-point lines force this matrix to be
singular with probability bounded away from zero.

The second step is a distributional linear algebra estimate. In a singular
sample some row belongs to the span of the other rows. After fixing the
other rows their span lies in a hyperplane, so a union bound over the
choice of the row gives the factor equal to the dimension.

To apply an unweighted point sample to prescribed lines, first delete all
points on small pencils and the lines they meet. A curve capturing points
in the surviving set then meets many prescribed lines.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Positive density of singular interpolation samples from the point set. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → 12 * δ < 1 → ∃ d : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      let I := Fin (d+1) × Fin (d+1)
      α * (S.card : ℝ)^(Fintype.card I) ≤
        (Finset.univ.filter (fun u : I → ↥S =>
          (Matrix.of (fun i (j : I) =>
            (u i).val 0 ^ j.1.val * (u i).val 1 ^ j.2.val)).det = 0)).card

/-- A singular iid sample from a finite list of vectors forces mass on a
single linear hyperplane. Repeated vectors are allowed. -/
def H2 : Prop :=
  ∀ (I X : Type) [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]
    (v : X → I → ℝ) (α : ℝ), 0 < α →
    α * (Fintype.card X : ℝ)^(Fintype.card I) ≤
      (Finset.univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)).card →
    ∃ w : I → ℝ, w ≠ 0 ∧
      (α / Fintype.card I) * Fintype.card X ≤
        (Finset.univ.filter (fun x : X => ∑ j, w j * v x j = 0)).card

lemma polynomial_of_weights {d : ℕ} (w : Fin (d+1) × Fin (d+1) → ℝ) (hw : w ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ 2*d ∧
      ∀ p : ℝ², eval (fun i => p i) G = ∑ j, w j * (p 0 ^ j.1.val * p 1 ^ j.2.val) := by
  classical
  let e (j : Fin (d+1) × Fin (d+1)) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![j.1.val, j.2.val]
  have h0 (j) : e j 0 = j.1.val := by simp [e]
  have h1 (j) : e j 1 = j.2.val := by simp [e]
  have hinj : Function.Injective e := by
    intro j k h
    apply Prod.ext <;> apply Fin.ext
    · simpa only [h0] using congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    · simpa only [h1] using congrArg (fun a : Fin 2 →₀ ℕ => a 1) h
  let G : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (e j) (w j)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext j
    have hc := congrArg (coeff (e j)) hz
    simpa [G, coeff_sum, hinj.eq_iff] using hc
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le (e j) (w j)).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp only [id_eq, h0, h1]
    have := j.1.isLt
    have := j.2.isLt
    omega
  · intro p
    dsimp [G]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, h0, h1]

/-- Delete all small pencils at once. Each surviving line keeps all four
points, and every surviving point is popular in the original family. -/
lemma prune {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {δ : ℝ}
    (hδ : 0 < δ) (hn : 0 < S.card) (hdense : δ * (S.card : ℝ)^2 ≤ A.card)
    (hr : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ W ⊆ S, (δ/2) * S.card ≤ W.card ∧
      (δ/2) * (W.card : ℝ)^2 ≤ (linesWithPointsFor 4 (W : Set ℝ²)).ncard ∧
      ∀ p ∈ W, (δ/2) * S.card ≤ (A.filter (fun L => p ∈ L)).card := by
  classical
  let pencil (p : ℝ²) := A.filter (fun L => p ∈ L)
  let t := δ/2 * (S.card : ℝ)
  let W := S.filter (fun p => t ≤ (pencil p).card)
  let D := S \ W
  let B := D.biUnion pencil
  let C := A \ B
  have hWS : W ⊆ S := Finset.filter_subset ..
  have hD : (D.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S) (t := W))
  have hsmall (p) (hp : p ∈ D) : ((pencil p).card : ℝ) ≤ t := by
    obtain ⟨hS, hW⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_ge (fun h => hW (Finset.mem_filter.mpr ⟨hS,h⟩))
  have hB : (B.card : ℝ) ≤ (δ/2) * (S.card : ℝ)^2 := calc
    _ ≤ ∑ p ∈ D, ((pencil p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ D, t := Finset.sum_le_sum hsmall
    _ = (D.card : ℝ) * t := by simp
    _ ≤ (S.card : ℝ) * t := mul_le_mul_of_nonneg_right hD (by dsimp [t]; positivity)
    _ = _ := by dsimp [t]; ring
  have hcover : A ⊆ C ∪ B := by
    intro L hL
    by_cases hb : L ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL,hb⟩)
  have hcount : (A.card : ℝ) ≤ C.card + (B.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
  have hc : (δ/2) * (S.card : ℝ)^2 ≤ C.card := by linarith
  have hrC (L) (hL : L ∈ C) : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
    obtain ⟨hA,hB'⟩ := Finset.mem_sdiff.mp hL
    apply OMA.R_Erdos101_erdos_101_R1.mem_after_restriction hWS (hr L hA)
    intro p hp hpL
    by_contra hpW
    exact hB' (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_sdiff.mpr ⟨hp,hpW⟩, Finset.mem_filter.mpr ⟨hA,hpL⟩⟩)
  have hcap : C.card ≤ W.card * S.card :=
    OMA.R_Erdos101_erdos_101_R1_H1_R1.lines_meeting_points hWS
      (fun L hL => hr L (Finset.mem_sdiff.mp hL).1) (fun L hL => by
        obtain ⟨⟨p,hp,q,_,_,he⟩,_⟩ := hrC L hL
        exact ⟨p,hp,he ▸ left_mem_affineSpan_pair ℝ p q⟩)
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have hmass : t ≤ W.card := by
    apply le_of_mul_le_mul_right (a := (S.card : ℝ)) _ hn'
    calc
      _ = (δ/2) * (S.card : ℝ)^2 := by dsimp [t]; ring
      _ ≤ C.card := hc
      _ ≤ _ := by exact_mod_cast hcap
  refine ⟨W,hWS,hmass,?_,fun p hp => (Finset.mem_filter.mp hp).2⟩
  have hsize : (W.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hWS
  have hsub : (C : Set (AffineSubspace ℝ ℝ²)) ⊆ linesWithPointsFor 4 (W : Set ℝ²) := fun _ h => hrC _ h
  calc
    _ ≤ (δ/2) * (S.card : ℝ)^2 := by gcongr
    _ ≤ C.card := hc
    _ ≤ _ := by exact_mod_cast (show C.card ≤ _ by
                  rw [← Set.ncard_coe_finset]
                  exact Set.ncard_le_ncard hsub (OMA.R_Erdos101_erdos_101_R1.four_lines_finite W))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.H1 := by
  classical
  intro hsing hlin δ hδ
  by_cases hlarge : 1 ≤ 12*δ
  · refine ⟨0, 1, zero_lt_one, 1, ?_⟩
    intro S hn _ A hdense hr
    exfalso
    have hpair : 12 * (A.card : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ)-1) := by
      exact_mod_cast OMA.R_Erdos101_erdos_101_R1.pair_bound hr
    have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hlarge (sq_nonneg (S.card : ℝ))]
  obtain ⟨d,α,hα,N,hN⟩ := hsing (δ/2) (by positivity) (by linarith)
  let I := Fin (d+1) × Fin (d+1)
  let β := α / (Fintype.card I : ℝ)
  have hβ : 0 < β := div_pos hα (by exact_mod_cast Fintype.card_pos (α := I))
  obtain ⟨M,hM⟩ := exists_nat_gt ((N : ℝ)/(δ/2))
  refine ⟨2*d, β * (δ/2)^2 / 4, by positivity, max 1 M, ?_⟩
  intro S hn hnc A hdense hr
  obtain ⟨W,hWS,hW,hden,hpencil⟩ := prune hδ (by omega) hdense hr
  have hM' : (M : ℝ) ≤ S.card := by exact_mod_cast (show M ≤ S.card by omega)
  have hNW : N ≤ W.card := by
    have h := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hM
    have h' := mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ δ/2)
    exact_mod_cast (show (N : ℝ) ≤ W.card by linarith)
  have hncW : NonCollinearFor 5 (W : Set ℝ²) :=
    fun T ht => hnc T (ht.trans (by exact hWS))
  let v (p : ↥W) (j : I) := p.val 0 ^ j.1.val * p.val 1 ^ j.2.val
  have hs := hN W hNW hncW hden
  obtain ⟨w,hw,hm⟩ := hlin I (↥W) v α hα (by simpa [I,v] using hs)
  obtain ⟨G,hG,hdeg,hev⟩ := polynomial_of_weights w hw
  let Z := W.filter (fun p => eval (fun i => p i) G = 0)
  have hz : β * W.card ≤ (Z.card : ℝ) := by
    have he : (Finset.univ.filter (fun p : ↥W => ∑ j, w j * v p j = 0)).card = Z.card := by
      apply Finset.card_bij (fun p _ => p.val)
      · intro p hp
        exact Finset.mem_filter.mpr ⟨p.property, (hev p.val).trans (Finset.mem_filter.mp hp).2⟩
      · intro p _ q _ h
        exact Subtype.ext h
      · intro p hp
        obtain ⟨hpW,hpG⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨p,hpW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hev p).symm.trans hpG⟩, rfl⟩
    simpa only [he,Fintype.card_coe] using hm
  let B := A.filter (fun L => ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G = 0)
  have hZS : Z ⊆ S := (Finset.filter_subset ..).trans hWS
  have hinc := OMA.R_Erdos101_erdos_101_R1_H1_R1.marked_incidence_bound hZS
    (B := B) (fun L hL => hr L (Finset.mem_filter.mp hL).1)
  have hlow : (Z.card : ℝ) * (δ/2*S.card) ≤ 4*(B.card : ℝ) := calc
    _ = ∑ _p ∈ Z, δ/2*(S.card : ℝ) := by simp
    _ ≤ ∑ p ∈ Z, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply (hpencil p (Finset.mem_filter.mp hp).1).trans
      exact_mod_cast Finset.card_le_card (show A.filter (fun L => p ∈ L) ⊆ B.filter (fun L => p ∈ L) by
        intro L hL
        obtain ⟨hA,hpL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA,p,hZS hp,hpL,(Finset.mem_filter.mp hp).2⟩,hpL⟩)
    _ ≤ _ := by exact_mod_cast hinc
  refine ⟨G,hG,hdeg,?_⟩
  change β * (δ/2)^2 / 4 * (S.card : ℝ)^2 ≤ (B.card : ℝ)
  have hz' := (mul_le_mul_of_nonneg_left hW hβ.le).trans hz
  nlinarith only [hlow, mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ δ/2*(S.card : ℝ))]

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R1
