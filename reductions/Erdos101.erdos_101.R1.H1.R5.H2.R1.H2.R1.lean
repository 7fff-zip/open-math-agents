import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1

/-! Localization of marked four-point secants to separated x-coordinate blocks. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1

open scoped Classical

/- Cut the x-order into a bounded number of nearly equal blocks. Each pair
in a common block spoils at most one line. Pigeonhole the remaining marked
quadruples by their four block indices, keeping the marked block first. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ X T : Finset ℝ, ∀ f : ℝ → ℝ, N ≤ X.card → T ⊆ X →
      τ * X.card ≤ T.card →
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) →
      (∀ x ∈ T, ∃ M : Finset (ℝ × ℝ), τ * X.card ≤ M.card ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          4 ≤ (X.filter (fun u => f u = mb.1 * u + mb.2)).card) →
      ∃ S : Fin 4 → Finset ℝ, S 0 ⊆ T ∧ (∀ i, S i ⊆ X) ∧
        (∀ i j, i ≠ j →
          (∀ x ∈ S i, ∀ y ∈ S j, x < y) ∨ (∀ x ∈ S j, ∀ y ∈ S i, x < y)) ∧
        δ * (X.card : ℝ)^2 ≤
          (((S 0 ×ˢ S 1).filter (fun ab => ∃ m b : ℝ,
            f ab.1 = m * ab.1 + b ∧ f ab.2 = m * ab.2 + b ∧
            (∃ x ∈ S 2, f x = m * x + b) ∧ (∃ y ∈ S 3, f y = m * y + b))).card : ℝ)

/- The inverse problem for four separated graphs. A positive density of
joins from the first graph to the second meet both remaining graphs.
Only the union of the four graphs enters the five-point exclusion. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 2 ≤ d ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ S : Fin 4 → Finset ℝ, ∀ f : ℝ → ℝ,
      (∀ i, (S i).card ≤ n) →
      (∀ i j, i ≠ j →
        (∀ x ∈ S i, ∀ y ∈ S j, x < y) ∨ (∀ x ∈ S j, ∀ y ∈ S i, x < y)) →
      (∀ m b : ℝ, ((Finset.univ.biUnion S).filter (fun x => f x = m * x + b)).card ≤ 4) →
      δ * (n : ℝ)^2 ≤
        (((S 0 ×ˢ S 1).filter (fun ab => ∃ m b : ℝ,
          f ab.1 = m * ab.1 + b ∧ f ab.2 = m * ab.2 + b ∧
          (∃ x ∈ S 2, f x = m * x + b) ∧ (∃ y ∈ S 3, f y = m * y + b))).card : ℝ) →
      ∃ Q R P : Polynomial ℝ, (Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0) ∧
        Q.natDegree + 2 ≤ d ∧ R.natDegree + 1 ≤ d ∧ P.natDegree ≤ d ∧
        c * n ≤ (((S 0).filter (fun x =>
          Q.eval x * (f x)^2 + R.eval x * f x + P.eval x = 0)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1.H2 := by
  intro hloc hinv τ hτ
  obtain ⟨δ, hδ, M, hM⟩ := hloc τ hτ
  obtain ⟨d, hd, c, hc, N, hN⟩ := hinv δ hδ
  refine ⟨d, hd, c, hc, max M N, ?_⟩
  intro X T f hsize hTX hdens hline hstars
  obtain ⟨S, hmarked, hsub, hsep, hpairs⟩ :=
    hM X T f ((le_max_left _ _).trans hsize) hTX hdens hline hstars
  have hunion : Finset.univ.biUnion S ⊆ X := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi
  obtain ⟨Q, R, P, hne, hQ, hR, hP, hmany⟩ :=
    hN X.card ((le_max_right _ _).trans hsize) S f
      (fun i => Finset.card_le_card (hsub i)) hsep
      (fun m b => (Finset.card_le_card (Finset.filter_subset_filter _ hunion)).trans (hline m b))
      hpairs
  refine ⟨Q, R, P, hne, hQ, hR, hP, hmany.trans ?_⟩
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.filter_subset_filter _ hmarked)

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1
