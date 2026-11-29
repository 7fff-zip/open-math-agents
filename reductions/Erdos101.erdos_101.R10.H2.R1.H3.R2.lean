import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2

open scoped Classical

/-- Project from the pole and rotate the plane to make all abscissas distinct.
Write a nonvertical line as the pair of its slope and intercept. -/
def H1 : Prop :=
  ∀ U C : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
    (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
    ∃ S L : Finset (ℝ × ℝ), S.card = U.card ∧ L.card = C.card ∧
      Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
      (∀ a b : ℝ, (S.filter (fun p => p.2 = a * p.1 + b)).card ≤ 4) ∧
      ∀ l ∈ L, (S.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4

/-- Partition the ordered abscissas into equally sized consecutive blocks.
Each line with a repeated block uses a distinct within-block pair. With enough
blocks these cost at most half the density. Pigeonhole the surviving lines
by their four block indices. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S L : Finset (ℝ × ℝ), N ≤ S.card → Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) →
      (∀ l ∈ L, (S.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      ε * (S.card : ℝ) ^ 2 ≤ L.card →
      ∃ B : Fin 4 → Finset (ℝ × ℝ), ∃ T : Finset (ℝ × ℝ),
        (∀ i, B i ⊆ S) ∧
        (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p.1 < q.1) ∧
        T ⊆ L ∧ δ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∀ l ∈ T, ∀ i, ∃ p ∈ B i, p.2 = l.1 * p.1 + l.2

/-- Sparse common transversals of four horizontally separated point sets:
a line is counted only if it meets every set. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
    Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) →
    (∀ a b : ℝ, (S.filter (fun p => p.2 = a * p.1 + b)).card ≤ 4) →
    ∀ B : Fin 4 → Finset (ℝ × ℝ), (∀ i, B i ⊆ S) →
      (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p.1 < q.1) →
      ∀ T : Finset (ℝ × ℝ),
        (∀ l ∈ T, ∀ i, ∃ p ∈ B i, p.2 = l.1 * p.1 + l.2) →
        (T.card : ℝ) < δ * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10_H2_R1.H3 := by
  intro chart extract sparse η c hη _
  obtain ⟨δ, hδ, M, hM⟩ := extract η hη
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro U C W D hsize sphere cap four _ _ _ _ _ _ _ _ _
  obtain ⟨S, L, hS, hL, inj, capS, fourL⟩ := chart U C sphere cap four
  rw [← hS] at hsize ⊢
  rw [← hL]
  by_contra! dense
  obtain ⟨B, T, sub, ordered, _, many, meets⟩ :=
    hM S L ((le_max_left M N).trans hsize) inj fourL dense
  exact (hN S ((le_max_right M N).trans hsize) inj capS B sub ordered T meets).not_ge many

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2
