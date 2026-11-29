import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1

/-! A reduction of four-point line sparsity to common secants across a planar cut. -/
namespace OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2

open EuclideanGeometry
open scoped Classical

/-- Project generically and sweep a cut through the point order. Each middle
pair occurs at most once, so at most n k tuples have middle ranks at distance
at most k. The longer intervals contribute to many cuts. Five-freeness makes
the supporting lines of the selected tuples distinct. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      let sec (T : Finset ℝ²) := T.offDiag.image
        (fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²))
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      η * (S.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ), η ^ 2 / 16 * (S.card : ℝ) ^ 2 ≤
        ((sec (S.filter (fun p => f p < t)) ∩
          sec (S.filter (fun p => t < f p))).card : ℝ)

/-- The secant sets of two strictly separated half-plane samples have
subquadratic overlap when their ambient sample has no five collinear. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (S : Finset ℝ²), N ≤ S.card →
      let sec (T : Finset ℝ²) := T.offDiag.image
        (fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²))
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      ∀ (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
        ((sec (S.filter (fun p => f p < t)) ∩
          sec (S.filter (fun p => t < f p))).card : ℝ) < ε * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R1.H3 := by
  intro extract sparse η c hη _hc
  obtain ⟨N, hN⟩ := sparse (η ^ 2 / 16) (by positivity)
  refine ⟨N, ?_⟩
  intro S Q W D hn _χ _deg hfive _hgp hord huniq _ _ _ _ _ _ _ _ _ _ _
  by_contra! hdense
  obtain ⟨f, t, hcut⟩ := extract η hη S Q hfive hord huniq hdense
  exact (not_lt_of_ge hcut) (hN S hn hfive f t)

end OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2
