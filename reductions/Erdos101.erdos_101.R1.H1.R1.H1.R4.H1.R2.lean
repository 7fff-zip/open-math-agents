import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Mark one configuration point per line. In a positive proportion of samples
with replacement, the marked points fail the square bidegree interpolation test.
The sample size is exactly the number of monomials in the test. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ f : AffineSubspace ℝ ℝ² → ℝ², (∀ L ∈ A, f L ∈ S ∧ f L ∈ L) ∧
      let J := Fin (d+1) × Fin (d+1)
      ρ * (A.card : ℝ)^((d+1)^2) ≤
        ((Finset.univ.filter (fun t : J → ↥A =>
          Matrix.det (fun i j : J =>
            (f (t i) 0)^(j.1.val) * (f (t i) 1)^(j.2.val)) = 0)).card : ℝ)

/-- Sampling bound for arbitrary indexed points, including repetitions.
Until the sampled rows span the monomial space, their span lies in a proper
hyperplane. A row that fails to increase the rank therefore lands on the
curve given by a nonzero normal vector. A union bound over row positions
gives the loss of the number of monomials. -/
def H2 : Prop :=
  ∀ (d : ℕ) (ρ : ℝ), 0 < ρ →
    ∀ (I : Type) (A : Finset I) (f : I → ℝ²), A.Nonempty →
      let J := Fin (d+1) × Fin (d+1)
      ρ * (A.card : ℝ)^((d+1)^2) ≤
        ((Finset.univ.filter (fun t : J → ↥A =>
          Matrix.det (fun i j : J =>
            (f (t i) 0)^(j.1.val) * (f (t i) 1)^(j.2.val)) = 0)).card : ℝ) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ 2*d ∧
        (ρ / ((d:ℝ)+1)^2) * A.card ≤
          (A.filter (fun a => eval (fun i => f a i) G = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.H1 := by
  classical
  intro hgeom hsamp δ hδ
  obtain ⟨d,ρ,hρ,N,hN⟩ := hgeom δ hδ
  let c := ρ / ((d:ℝ)+1)^2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨2*d,c*δ,mul_pos hc hδ,max N 1,?_⟩
  intro S hn hcap A hA hr
  obtain ⟨f,hf,ht⟩ := hN S (by omega) hcap A hA hr
  have hnpos : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hApos : 0 < (A.card:ℝ) := lt_of_lt_of_le (mul_pos hδ (pow_pos hnpos 2)) hA
  obtain ⟨G,hG,hdeg,hcount⟩ := hsamp d ρ hρ _ A f
    (Finset.card_pos.mp (by exact_mod_cast hApos)) ht
  refine ⟨G,hG,hdeg,?_⟩
  calc
    c*δ*(S.card:ℝ)^2 = c*(δ*(S.card:ℝ)^2) := mul_assoc .. 
    _ ≤ c*A.card := mul_le_mul_of_nonneg_left hA hc.le
    _ ≤ _ := hcount
    _ ≤ _ := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro L hL
      obtain ⟨hLA,hzero⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLA,f L,(hf L hLA).1,(hf L hLA).2,hzero⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R2
