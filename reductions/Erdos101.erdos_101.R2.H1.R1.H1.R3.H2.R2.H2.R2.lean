import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2

/-!
# Disjoint point-set union, incidence lower sum, and Cauchy-Schwarz bound (R2) for Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2

We reduce `Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2` into three hypotheses (`H1`, `H2` proved; `H3` open):
- `H1`: Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`.
- `H2`: Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`.
- `H3`: `Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2` equipped with `H1` and `H2`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`. -/
def H1 : Prop :=
  ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card

/-- Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`. -/
def H2 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i

/-- Open core equipped with `H1` and `H2`. -/
def H3 : Prop :=
 (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card) →
 (∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i) →
 (
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  (5 ≤ W.card → (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
  (linesWithPointsFor 2 (W : Set ℝ²)).ncard) →
  B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
  ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
  ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
  p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
  ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
  ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
  ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
  line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
  line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
  line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
  line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
  ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
  (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
  ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
  (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
  (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
  (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
  t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
  t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))
 )

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
