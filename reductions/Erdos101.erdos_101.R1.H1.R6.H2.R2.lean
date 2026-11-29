import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6

/-! A projective chart at the line through two anchors makes two pencils parallel.
Taking successive transversals of the two coordinate fibers and the radial pencil
produces a partial permutation with distinct radial lines.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Send two anchors to the horizontal and vertical points at infinity and a
third to the origin. Their first two pencils become three-point fibers.
The line removed from the source contains at most four points. It spoils at
most four lines of any surviving pencil. Discard from the common neighbors
the rays from the third anchor through those exceptional points. -/
def H1 : Prop :=
  ∀ τ δ : ℝ, 0 < τ → 0 < δ → τ < 1 / 3 → ∃ N : ℕ,
    ∀ S T B W : Finset ℝ², N ≤ S.card → T ⊆ S → B ⊆ S → W ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → ¬ Collinear ℝ (B : Set ℝ²) →
      τ * S.card ≤ T.card → δ * S.card ≤ W.card →
      (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²),
        let f (p : ℝ²) := (φ (1,p)).1⁻¹ • (φ (1,p)).2
        ∃ U P V : Finset ℝ², P ⊆ T ∧ (∀ p ∈ P, (φ (1,p)).1 ≠ 0) ∧
          S.card ≤ 2 * U.card ∧ NonCollinearFor 5 (U : Set ℝ²) ∧
          P.image f ⊆ U ∧ τ / 2 * U.card ≤ (P.image f).card ∧
          (∀ p ∈ P.image f, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ / 2 * U.card ≤ A.card ∧
            ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
          (∀ i : Fin 2, ∀ t : ℝ, (U.filter (fun u => u i = t)).card ≤ 3) ∧
          V ⊆ U ∧ δ / 2 * U.card ≤ V.card ∧
          ∀ v ∈ V, (∀ i : Fin 2, (U.filter (fun u => u i = v i)).card = 3) ∧
            v ≠ 0 ∧ line[ℝ,0,v] ∈ linesWithPointsFor 4 (U : Set ℝ²)

/-- The residual incidence problem in Cartesian coordinates. A positive
fraction of the points simultaneously occupy full three-point rows and
columns and four-point lines through a single fixed origin. Each of the three pencils takes distinct values on the selected points. -/
def H2 : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U Q V : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      Q ⊆ U → α * U.card ≤ Q.card →
      (∀ p ∈ Q, ∃ A : Finset (AffineSubspace ℝ ℝ²), α * U.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      (∀ i : Fin 2, ∀ t : ℝ, (U.filter (fun u => u i = t)).card ≤ 3) →
      (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (V : Set ℝ²)) →
      Set.InjOn (fun p : ℝ² => line[ℝ,0,p]) (V : Set ℝ²) →
      V ⊆ U → β * U.card ≤ V.card →
      (∀ v ∈ V, (∀ i : Fin 2, (U.filter (fun u => u i = v i)).card = 3) ∧
        v ≠ 0 ∧ line[ℝ,0,v] ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        c * U.card ≤ (Q.filter (fun p => eval (fun i => p i) G = 0)).card

/-- Homogenize to degree e, substitute the invertible linear chart, and
dehomogenize. These operations preserve nonvanishing and the degree bound. -/
def H3 : Prop :=
  ∀ (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) (e : ℕ) (G : MvPolynomial (Fin 2) ℝ),
    G ≠ 0 → G.totalDegree ≤ e →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
      ∀ p : ℝ², (φ (1,p)).1 ≠ 0 →
        eval (fun i => ((φ (1,p)).1⁻¹ • (φ (1,p)).2) i) G = 0 →
        eval (fun i => p i) F = 0

-- Linear equation of a collinear set, as in the first six-anchor reduction.
lemma linear_poly_of_collinear {A : Set ℝ²} (hcol : Collinear ℝ A) :
    ∃ L : MvPolynomial (Fin 2) ℝ, L ≠ 0 ∧ L.totalDegree ≤ 1 ∧
      ∀ p ∈ A, eval (fun i => p i) L = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p0, v, hp0⟩ := hcol
  by_cases hv : v = 0
  · refine ⟨X (0 : Fin 2) - C (p0 0), ?_, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (eval (fun i : Fin 2 => if i = 0 then p0 0 + 1 else 0)) h0
      simp at h1
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp
    · intro p hp
      obtain ⟨r, rfl⟩ := hp0 p hp
      simp [hv]
  · let L : MvPolynomial (Fin 2) ℝ :=
      C (-v 1) * X (0 : Fin 2) + C (v 0) * X (1 : Fin 2) + C (v 1 * p0 0 - v 0 * p0 1)
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> [exact h.1; exact h.2]
    have hLne : L ≠ 0 := by
      intro h0
      have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
        rcases hvne with h0' | h1'
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0') (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
      let q : Fin 2 → ℝ := ![p0 0 - v 1, p0 1 + v 0]
      have hq := congrArg (eval q) h0
      simp only [L, map_add, map_mul, map_zero, eval_C, eval_X, q, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hq
      nlinarith
    have hLdeg : L.totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simp)
      · exact (totalDegree_mul _ _).trans (by simp)
    refine ⟨L, hLne, hLdeg, ?_⟩
    intro p hp
    obtain ⟨r, rfl⟩ := hp0 p hp
    simp only [L, map_add, map_mul, eval_C, eval_X, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

lemma fiber_section {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (n : ℕ)
    (bound : ∀ t ∈ A.image f, (A.filter (fun a => f a = t)).card ≤ n) :
    ∃ B ⊆ A, Set.InjOn f (B : Set α) ∧ A.card ≤ n * B.card := by
  have surj : Set.SurjOn f (A : Set α) (A.image f : Finset β) := by
    intro t ht
    exact mem_image.mp ht
  obtain ⟨B,hB,inj,img⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  refine ⟨B,hB,inj,?_⟩
  simpa [← img,card_image_of_injOn inj] using card_le_mul_card_image A n bound

lemma three_sections (U V : Finset ℝ²) (sub : V ⊆ U)
    (cap : ∀ i : Fin 2, ∀ t : ℝ, (U.filter (fun u => u i = t)).card ≤ 3)
    (rays : ∀ v ∈ V, line[ℝ,0,v] ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∃ D ⊆ V, V.card ≤ 36 * D.card ∧
      (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (D : Set ℝ²)) ∧
      Set.InjOn (fun p : ℝ² => line[ℝ,0,p]) (D : Set ℝ²) := by
  have coord (A : Finset ℝ²) (hA : A ⊆ U) (i : Fin 2) :=
    fiber_section A (fun p => p i) 3 (fun t _ =>
      (card_le_card (filter_subset_filter _ hA)).trans (cap i t))
  obtain ⟨X,hX,ix,nx⟩ := coord V sub 0
  obtain ⟨Y,hY,iy,ny⟩ := coord X (Subset.trans hX sub) 1
  have yy : Y ⊆ V := Subset.trans hY hX
  obtain ⟨D,hD,idr,nd⟩ := fiber_section Y (fun p : ℝ² => line[ℝ,0,p]) 4 (by
    intro L hL
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hL
    rw [← R_Erdos101_erdos_101_R1.four_points (rays v (yy hv))]
    apply card_le_card
    intro u hu
    obtain ⟨hu,eqn⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨sub (yy hu),eqn ▸ right_mem_affineSpan_pair ℝ 0 u⟩)
  refine ⟨D,Subset.trans hD yy,by omega,?_,idr⟩
  intro i
  fin_cases i
  · exact ix.mono (show D ⊆ X from Subset.trans hD hY)
  · exact iy.mono hD

lemma sparse_pencil {S T : Finset ℝ²} {τ : ℝ} (hτ : 0 < τ) (hS : 0 < S.card)
    (hTS : T ⊆ S) (many : τ * S.card ≤ T.card)
    (stars : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    τ < 1 / 3 := by
  have sr : (0 : ℝ) < S.card := by exact_mod_cast hS
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < T.card by
    exact_mod_cast (mul_pos hτ sr).trans_le many)
  obtain ⟨A,hA,inc⟩ := stars p hp
  have b := R_Erdos101_erdos_101_R1.pencil_bound (fun L hl => (inc L hl).2) (hTS hp)
  rw [filter_true_of_mem (fun L hl => (inc L hl).1)] at b
  have strict : 3 * A.card < S.card := by omega
  have br : (3:ℝ) * A.card < S.card := by exact_mod_cast strict
  by_contra! large
  linarith [mul_le_mul_of_nonneg_right large sr.le]

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R6.H2 := by
  intro chart capture pull τ hτ k hk
  let m := Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ 1)
  let b := (2*k)*(4*k)^m
  have hb : 0 < b := by dsimp [b]; positivity
  have br : (0:ℝ) < b := by exact_mod_cast hb
  let δ := 1 / (b:ℝ)
  have hd : 0 < δ := one_div_pos.mpr br
  by_cases small : τ < 1 / 3
  · obtain ⟨N,hn⟩ := chart τ δ hτ hd small
    obtain ⟨e,c,hc,M,hm⟩ := capture (τ/2) (δ/72) (by positivity) (by positivity)
    refine ⟨1,e,c/2,by positivity,max N (2*M),?_⟩
    intro S T hsize hTS hS hT stars anchored
    obtain ⟨as,hsizeA,marks,det,W,hWS,hW,links⟩ := anchored
    have hB : as.toFinset ⊆ S := by
      intro a ha
      exact hTS (marks a (List.mem_toFinset.mp ha))
    have noncol : ¬ Collinear ℝ (as.toFinset : Set ℝ²) := by
      intro col
      obtain ⟨L,nz,deg,van⟩ := linear_poly_of_collinear col
      exact nz (det L deg (fun a ha => van a (List.mem_toFinset.mpr ha)))
    have lineW : S.card ≤ b * W.card := by simpa [b,m,hsizeA] using hW
    have denW : δ * S.card ≤ W.card := by
      have wr : (S.card:ℝ) ≤ (b:ℝ) * W.card := by exact_mod_cast lineW
      dsimp [δ]
      rw [one_div_mul_eq_div, div_le_iff₀ br]
      simpa [mul_comm] using wr
    obtain ⟨φ,U,P,V,hPT,hpole,usize,unc,hQU,hQ,rich,cap,hVU,hV,fibers⟩ :=
      hn S T as.toFinset W ((le_max_left _ _).trans hsize) hTS hB hWS hS noncol hT denW
        (fun a ha => links a (List.mem_toFinset.mp ha)) stars
    let f (p : ℝ²) := (φ (1,p)).1⁻¹ • (φ (1,p)).2
    have msize : 2*M ≤ S.card := (le_max_right _ _).trans hsize
    obtain ⟨D,hDV,nd,coords,radial⟩ := three_sections U V hVU cap
      (fun v hv => (fibers v hv).2.2)
    have dr : (V.card:ℝ) ≤ 36 * D.card := by exact_mod_cast nd
    have mass : δ / 72 * U.card ≤ D.card := by linarith
    obtain ⟨G,nz,deg,many⟩ := hm U (P.image f) D (by omega) unc hQU hQ rich
      cap coords radial (Subset.trans hDV hVU) mass (fun v hv => fibers v (hDV hv))
    obtain ⟨F,hF,degr,van⟩ := pull φ e G nz deg
    let Z := T.filter (fun p => eval (fun i => p i) F = 0)
    have sub : (P.image f).filter (fun p => eval (fun i => p i) G = 0) ⊆ Z.image f := by
      intro q hq
      obtain ⟨hq,hzero⟩ := mem_filter.mp hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hPT hp,van p (hpole p hp) hzero⟩,rfl⟩
    have count := (card_le_card sub).trans card_image_le
    have zcount : c * U.card ≤ Z.card := many.trans (by exact_mod_cast count)
    have sizes : (S.card : ℝ) ≤ 2 * U.card := by exact_mod_cast usize
    refine ⟨F,hF,degr,?_⟩
    change c / 2 * S.card ≤ Z.card
    nlinarith [mul_le_mul_of_nonneg_left sizes hc.le]
  · refine ⟨1,1,1,by norm_num,1,?_⟩
    intro S T hsize hTS _ hT stars _
    exact (small (sparse_pencil hτ hsize hTS hT stars)).elim

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2
