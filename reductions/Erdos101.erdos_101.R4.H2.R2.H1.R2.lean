import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2

/-! A local interpolation criterion for capturing four-point lines on an algebraic curve. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

/-- Sample an ordered tuple of rainbow lines with replacement. In a positive
fraction of tuples every transversal of incident points has dependent rows
in the bivariate monomial evaluation matrix. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k : ℕ, 2 ≤ k ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 W : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V → W ⊆ V1 →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V0 →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V0 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      (η ^ 4 / 2) * (V.card : ℝ) ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ A) →
        let I := Fin k × Fin k
        ρ * (A.card : ℝ) ^ (k * k) ≤
          (Finset.univ.filter (fun t : I → ↥A =>
            ∀ p : I → ℝ², (∀ i, p i ∈ V ∧ p i ∈ (t i).val) →
              ¬ LinearIndependent ℝ (fun i (j : Fin k × Fin k) =>
                (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))).card

/-- A counting bound for independent representatives in a finite-dimensional
vector space. Expose one label at a time and greedily extend an independent
family of representatives. At the first failed extension all choices for
that label belong to a hyperplane through the previous representatives.
Summing the failure probabilities over the coordinates gives the factor
equal to the dimension. -/
def H2 : Prop :=
  ∀ (ι α β : Type) [DecidableEq ι] [Fintype ι] [Nonempty ι] (B : Finset α)
    (allowed : α → β → Prop) (v : β → ι → ℝ) (ρ : ℝ), 0 < ρ →
    ρ * (B.card : ℝ) ^ Fintype.card ι ≤
      (Finset.univ.filter (fun t : ι → ↥B =>
        ∀ p : ι → β, (∀ i, allowed (t i).val (p i)) →
          ¬ LinearIndependent ℝ (fun i => v (p i)))).card →
    ∃ w : ι → ℝ, w ≠ 0 ∧
      (ρ / Fintype.card ι) * B.card ≤
        (B.filter (fun b => ∀ p, allowed b p → ∑ j, w j * v p j = 0)).card

lemma realize_coefficients {k : ℕ} (w : Fin k × Fin k → ℝ) (hw : w ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * (k - 1) ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        ∑ j, w j * (p 0 ^ j.1.val * p 1 ^ j.2.val) := by
  classical
  let e (j : Fin k × Fin k) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![j.1.val, j.2.val]
  have he (j : Fin k × Fin k) : e j 0 = j.1.val ∧ e j 1 = j.2.val := by
    simp [e]
  have hinj : Function.Injective e := by
    intro j l h
    apply Prod.ext <;> apply Fin.ext
    · simp only [← (he j).1, ← (he l).1, h]
    · simp only [← (he j).2, ← (he l).2, h]
  let F : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (e j) (w j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext j
    have h := congrArg (coeff (e j)) hz
    simpa [F, coeff_sum, coeff_monomial, hinj.eq_iff] using h
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Fin.sum_univ_two, id_eq, (he j).1, (he j).2]
    have h₀ := j.1.isLt
    have h₁ := j.2.isLt
    omega
  · intro p
    simp only [F, map_sum, eval_monomial]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, (he j).1, (he j).2]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2.H1 := by
  intro hgeom hcount η hη
  obtain ⟨k, hk, ρ, hρ, N, hsample⟩ := hgeom η hη
  have hkpos : 0 < k := by omega
  let _ : NeZero k := ⟨by omega⟩
  let I := Fin k × Fin k
  have hdim : Fintype.card I = k * k := by simp [I]
  have hscale : 0 < ρ / (k * k : ℕ) := by positivity
  refine ⟨2 * (k - 1), (ρ / (k * k : ℕ)) * η, mul_pos hscale hη, N, ?_⟩
  intro V V0 V1 V2 V3 W hN hnc h0 h1 h2 h3 hW hd01 hd02 hd03 hd12 hd13 hd23
    ha hb hc hs0 hs1 hs2 hs3 hsW A hA hrain hdeg hw
  have hbad := hsample V V0 V1 V2 V3 W hN hnc h0 h1 h2 h3 hW hd01 hd02 hd03 hd12 hd13 hd23
    ha hb hc hs0 hs1 hs2 hs3 hsW A hA hrain hdeg hw
  let allowed (L : AffineSubspace ℝ ℝ²) (p : ℝ²) := p ∈ V ∧ p ∈ L
  let v (p : ℝ²) (j : I) := p 0 ^ j.1.val * p 1 ^ j.2.val
  obtain ⟨w, hw0, hmany⟩ := hcount I _ _ A allowed v ρ hρ (by simpa only [hdim] using hbad)
  obtain ⟨F, hF, hdF, heval⟩ := realize_coefficients w hw0
  refine ⟨F, hF, hdF, ?_⟩
  rw [hdim] at hmany
  calc
    ρ / (k * k : ℕ) * η * (V.card : ℝ) ^ 2 =
        ρ / (k * k : ℕ) * (η * (V.card : ℝ) ^ 2) := by ring
    _ ≤ ρ / (k * k : ℕ) * A.card := mul_le_mul_of_nonneg_left hA hscale.le
    _ ≤ _ := hmany.trans (by
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right A (by
        intro L _ hL p hp hpL
        rw [heval]
        exact hL p ⟨hp, hpL⟩)))

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2
