import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8

/-! Count singular monomial evaluation matrices on points in one of four
ordered vertical strips. Concentration on a hyperplane in the monomial
coordinates yields a polynomial vanishing on the corresponding marked points. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

/-- Localize a quadratic family of marked secants in four ordered vertical strips.
Cut the x-order into a bounded number of blocks. Pairs in a common block
account for few lines since a pair determines its line. Pigeonhole the four
remaining block indices and the index of a marked point. Tied x-coordinates
occur with multiplicity at most four. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (S T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) →
      ∃ (B : Fin 4 → Finset ℝ²) (j : Fin 4) (E : Finset (ℝ × ℝ)),
        (∀ i, B i ⊆ S) ∧ B j ⊆ T ∧
        (∀ i k, i < k → ∀ p ∈ B i, ∀ q ∈ B k, p 0 < q 0) ∧
        ε * (S.card : ℝ)^2 ≤ E.card ∧
        ∀ e ∈ E, ∀ i, ∃ p ∈ B i, p 1 = e.1 * p 0 + e.2

/-- For four separated point sets with many common transversals, count
singular interpolation matrices in a designated set. Each tuple is tested
independently using the rectangular monomial basis of bidegree at most d. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (B : Fin 4 → Finset ℝ²) (E : Finset (ℝ × ℝ)),
      N ≤ n → (∀ i, (B i).card ≤ n) →
      NonCollinearFor 5 (⋃ i, (B i : Set ℝ²)) →
      (∀ i k, i < k → ∀ p ∈ B i, ∀ q ∈ B k, p 0 < q 0) →
      ε * (n : ℝ)^2 ≤ E.card →
      (∀ e ∈ E, ∀ i, ∃ p ∈ B i, p 1 = e.1 * p 0 + e.2) →
      ∀ j : Fin 4,
        let I := Fin (d+1) × Fin (d+1)
        β * (n : ℝ)^(Fintype.card I) ≤
          (Finset.univ.filter fun q : I → ↥(B j) =>
            Matrix.det (fun i (k : I) => (q i).val 0 ^ k.1.val * (q i).val 1 ^ k.2.val) = 0).card

/-- A finite vector configuration with many singular ordered samples
has a heavy linear hyperplane. Counting by the first dependent row gives
the factor equal to the number of rows. -/
def H3 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Finset ℝ²) (v : ℝ² → I → ℝ) (n : ℕ) (β : ℝ),
    U.card ≤ n → 0 < β →
    β * (n : ℝ)^(Fintype.card I) ≤
      (Finset.univ.filter fun q : I → ↥U => Matrix.det (fun i => v (q i).val) = 0).card →
    ∃ a : I → ℝ, a ≠ 0 ∧ β * n ≤ (Fintype.card I : ℝ) *
      (U.filter fun p => (∑ k, a k * v p k) = 0).card

lemma marked_secants (S T : Finset ℝ²) (D : ℕ) (hTS : T ⊆ S)
    (hdeg : ∀ p ∈ T, D ≤ ((R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
      (fun L => p ∈ L)).card) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), T.card * D ≤ 4 * A.card ∧
      ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
  let allLines := (R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset
  let A := allLines.filter fun L => ∃ p ∈ T, p ∈ L
  have spec L (hL : L ∈ A) := Finset.mem_filter.mp hL
  have rich L (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset.mp (spec L hL).1
  refine ⟨A, ?_, fun L hL => ⟨rich L hL, (spec L hL).2⟩⟩
  calc
    T.card * D = ∑ _p ∈ T, D := by simp
    _ ≤ ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card := by
      refine Finset.sum_le_sum fun p hp => (hdeg p hp).trans (Finset.card_le_card ?_)
      intro L hL
      obtain ⟨hm, hinc⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, p, hp, hinc⟩, hinc⟩
    _ = ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
    _ ≤ ∑ _L ∈ A, 4 := by
      refine Finset.sum_le_sum fun L hL => ?_
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans_eq
        (R_Erdos101_erdos_101_R1.four_points (rich L hL))
    _ = 4 * A.card := by simp [Nat.mul_comm]

lemma polynomial_of_weights (d : ℕ) (a : Fin (d+1) × Fin (d+1) → ℝ) (ha : a ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2*d ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        ∑ k, a k * (p 0 ^ k.1.val * p 1 ^ k.2.val) := by
  let exponent (k : Fin (d+1) × Fin (d+1)) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![k.1.val, k.2.val]
  have hinj : Function.Injective exponent := by
    intro k l h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    exact Prod.ext (Fin.ext (congrFun he 0)) (Fin.ext (congrFun he 1))
  let F := ∑ k, monomial (exponent k) (a k)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    apply ha
    funext k
    have hc := congrArg (coeff (exponent k)) h
    simpa [F, coeff_sum, coeff_monomial, hinj.eq_iff] using hc
  · apply totalDegree_finsetSum_le
    intro k _
    apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    change k.1.val + k.2.val ≤ 2*d
    omega
  · intro p
    dsimp only [F]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    rfl

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R8.H2 := by
  intro localize countSingular concentrate τ η hτ hη
  obtain ⟨ε, hε, M, strips⟩ := localize (η*τ/4) (by positivity)
  obtain ⟨d, β, hβ, N, count⟩ := countSingular ε hε
  let I := Fin (d+1) × Fin (d+1)
  have hdim : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨2*d, β / Fintype.card I, div_pos hβ hdim, max M N, ?_⟩
  intro S T x y D hN hTS hS _ _ _ _ _ hT hD _ degrees _ _
  obtain ⟨A, hmass, hA⟩ := marked_secants S T D hTS (fun p hp => (degrees p hp).1)
  have hdense : (η*τ/4)*(S.card : ℝ)^2 ≤ A.card := by
    have h := mul_le_mul hT hD (mul_nonneg hτ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hfour : (T.card : ℝ)*D ≤ 4*A.card := by exact_mod_cast hmass
    nlinarith only [h, hfour]
  obtain ⟨B, j, E, hBS, hj, horder, hE, hmeet⟩ :=
    strips S T A ((le_max_left ..).trans hN) hTS hS hdense hA
  have hcap : NonCollinearFor 5 (⋃ i, (B i : Set ℝ²)) :=
    NonCollinearFor.subset (Set.iUnion_subset fun i => Finset.coe_subset.mpr (hBS i)) hS
  have hcount := count S.card B E ((le_max_right ..).trans hN)
    (fun i => Finset.card_le_card (hBS i)) hcap horder hE hmeet j
  let v (p : ℝ²) (k : I) := p 0 ^ k.1.val * p 1 ^ k.2.val
  obtain ⟨a, ha, hmany⟩ := concentrate I (B j) v S.card β (Finset.card_le_card (hBS j)) hβ hcount
  obtain ⟨F, hF, hd, heval⟩ := polynomial_of_weights d a ha
  refine ⟨F, hF, hd, ?_⟩
  have hsub : (B j).filter (fun p => (∑ k, a k * v p k) = 0) ⊆
      T.filter (fun p => eval (fun i => p i) F = 0) := by
    intro p hp
    obtain ⟨hpB, hz⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hj hpB, (heval p).trans hz⟩
  have hc := Finset.card_le_card hsub
  rw [div_mul_eq_mul_div, div_le_iff₀ hdim, mul_comm _ (Fintype.card I : ℝ)]
  exact hmany.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hdim.le)

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2
