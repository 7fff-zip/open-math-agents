import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4

/-! Reduce marked curve capture to singularity of random bivariate interpolation matrices. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Sample a square interpolation matrix with one independent marked point
per row and one column per monomial of bidegree at most (d,d).
The geometric step asks for positive probability of a singular sample. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S' W : Finset ℝ², N ≤ S'.card → W ⊆ S' → NonCollinearFor 5 (S' : Set ℝ²) →
      η * (S'.card : ℝ) ≤ W.card →
      (0 : ℝ²) ∈ S' →
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ S' →
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ S' →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
        line[ℝ, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), p] ∈
          linesWithPointsFor 4 (S' : Set ℝ²) ∧
        line[ℝ, (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), p] ∈
          linesWithPointsFor 4 (S' : Set ℝ²)) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
      let I := Fin (d + 1) × Fin (d + 1)
      δ * (W.card : ℝ) ^ (Fintype.card I) ≤
        ((Finset.univ.filter fun t : I → W =>
          Matrix.det (fun i j : I => (t i).val 0 ^ (j.1 : ℕ) * (t i).val 1 ^ (j.2 : ℕ)) = 0).card : ℝ)

/-- Fractional hyperplane incidence bound. Expose the rows in sequence.
At the first failure of independence, the new row lies in a proper
span of the earlier rows. A union bound over row positions gives
the stated loss, even when several points give the same row. -/
def H2 : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (W : Finset X), W.Nonempty → ∀ (v : X → I → ℝ) (δ : ℝ), 0 < δ →
    δ * (W.card : ℝ) ^ (Fintype.card I) ≤
      ((Finset.univ.filter fun t : I → W => Matrix.det (fun i j : I => v (t i) j) = 0).card : ℝ) →
    ∃ a : I → ℝ, a ≠ 0 ∧
      δ / (Fintype.card I : ℝ) * W.card ≤
        ((W.filter fun p => ∑ j, a j * v p j = 0).card : ℝ)

lemma interpolate_box (d : ℕ) (a : Fin (d+1) × Fin (d+1) → ℝ) (ha : a ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2*d ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        ∑ j, a j * (p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)) := by
  let e (j : Fin (d+1) × Fin (d+1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 (j.1 : ℕ) + Finsupp.single 1 (j.2 : ℕ)
  have e0 (j) : e j 0 = (j.1 : ℕ) := by simp [e]
  have e1 (j) : e j 1 = (j.2 : ℕ) := by simp [e]
  have inj : Function.Injective e := by
    intro i j hij
    exact Prod.ext (Fin.ext (by simpa only [e0] using DFunLike.congr_fun hij 0))
      (Fin.ext (by simpa only [e1] using DFunLike.congr_fun hij 1))
  let F : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (e j) (a j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hz
    apply ha
    funext j
    have h : coeff (e j) F = a j := by
      rw [show F = _ from rfl, coeff_sum, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        rw [coeff_monomial, if_neg (fun h => hkj (inj h))]
      · simp
    simpa [hz] using h.symm
  · apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro j _
    apply (totalDegree_monomial_le _ _).trans
    change (e j).sum (fun _ n => n) ≤ 2*d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, e0, e1]
    have := j.1.isLt
    have := j.2.isLt
    omega
  · intro p
    dsimp only [F]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, e0, e1]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4.H2 := by
  intro hsing hrows η hη
  obtain ⟨d, δ, hδ, N, hs⟩ := hsing η hη
  let I := Fin (d+1) × Fin (d+1)
  let m : ℝ := Fintype.card I
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast Fintype.card_pos (α := I)
  refine ⟨2*d, δ / m * η, mul_pos (div_pos hδ hm) hη, N, ?_⟩
  intro S W hN hWS hnc hW ho hx hy hf hstars
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, ho⟩
  have hwpos : 0 < (W.card : ℝ) := lt_of_lt_of_le (mul_pos hη hpos) hW
  let v (p : ℝ²) (j : I) := p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)
  obtain ⟨a, ha, hmasses⟩ := hrows I ℝ² W (Finset.card_pos.mp (by exact_mod_cast hwpos))
    v δ hδ (hs S W hN hWS hnc hW ho hx hy hf hstars)
  obtain ⟨F, hF, hdeg, hev⟩ := interpolate_box d a ha
  refine Or.inr ⟨F, hF, hdeg, ?_⟩
  simp_rw [hev]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hW (div_pos hδ hm).le).trans hmasses

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3
