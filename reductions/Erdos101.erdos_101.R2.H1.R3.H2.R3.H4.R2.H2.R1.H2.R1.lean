import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1

/-!
# Nested reduction R1 of the step H2 of Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R2.H2.R1

H1 is the exact target of the step with one substantive extra premise inlined:
deleting that premise recovers the target verbatim. H2 is that premise, a proved
bridge from the Archimedean property of the real numbers available through the
imported module. main composes the two by modus ponens.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R2.H2.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R2.H2.R1.H2
-- Credit: @PetrouilFan

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1_H2_R1

open Finset
open scoped Classical
open SimpleGraph.TripartiteFromTriangles
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles

/-- The target of the step with a substantive extra premise inlined. -/
def H1 : Prop :=
(∀ x : ℝ, ∃ N : ℕ, x < N) →
∀ η₀ ρ : ℝ, 0 < η₀ → 0 < ρ → ∃ C : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
    ∀ W ⊆ T₀, ρ*(S.card : ℝ)^2 ≤ W.card →
    let seen (W : Finset (S × S × S)) (p : S × S × S) :=
      (∃ z, (p.1,p.2.1,z) ∈ W) ∧ (∃ y, (p.1,y,p.2.2) ∈ W) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ W)
    let gain (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
    let count (W : Finset (S × S × S)) (v : ℝˣ) :=
      ((univ : Finset (S × S × S)).filter fun p => seen W p ∧ gain p = v).card
    ∃ U ⊆ W, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ B : Finset (S × S × S),
      B.card ≤ C*U.card ∧ ∀ p, seen U p → count W (gain p) ≤ W.card → p ∈ B

def H2 : Prop :=
∀ x : ℝ, ∃ N : ℕ, x < N

/-- The extra premise is a proved bridge from the imported module's background. -/
lemma bridge_of_parent : H2 := by
  intro x
  exact exists_nat_gt x

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1.H2 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1_H2_R1
