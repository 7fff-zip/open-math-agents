import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2

-- Reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4 of step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2
-- Credit: @Dolcruz

/-!
# Bézout Line-Curve Intersection Cap Reduction for Off-Component Four-Point Lines (`R1.H2.R2.H2.R2.H2.R4`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2.H2` by isolating Bézout's theorem for lines
and plane algebraic curves:

1. `H1` (Bézout line-curve intersection cap): any line `line[ℝ, a, b]` (`a ≠ b`) not contained
   in the zero locus `{G = 0}` of a real bivariate polynomial `G` intersects `{G = 0}` in at most
   `G.totalDegree` points of any finite set `S`.
2. `H2` (Degree-capped off-component incidence bound): the same incidence bound for four-point
   lines `A` avoiding every irreducible component `G ∈ C`, where every `L ∈ A` is equipped with
   the explicit combinatorial cap `(S.filter (fun p => p ∈ L ∧ eval p G = 0)).card ≤ G.totalDegree`
   for every `G ∈ C` and the resulting exclusion of components of degree `≤ 3` from containing all
   four points of `S ∩ L`.

Given `H1`, `H2` is logically equivalent to the parent step while completely separating the
polynomial algebra (univariate pullback and root counting) from the combinatorial incidence bound.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

private lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

/-- Bézout line-curve intersection cap: a line not contained in `{G = 0}` meets `{G = 0} ∩ S`
in at most `G.totalDegree` points. -/
def H1 : Prop :=
  ∀ (G : MvPolynomial (Fin 2) ℝ) (S : Finset ℝ²) (a b : ℝ²),
    a ≠ b → (∃ p : ℝ², p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G ≠ 0) →
    (S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0)).card ≤ G.totalDegree

/-- Off-component four-point line incidence bound equipped with the Bézout per-component
intersection cap and degree-3 single-component exclusion. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∀ G ∈ C, (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) ∧
              (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) G = 0)).card ≤ G.totalDegree ∧
              (G.totalDegree ≤ 3 → ¬ ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0))) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2.H2 := by
  intro hbezout hbound d ε hε
  obtain ⟨N, hN⟩ := hbound d ε hε
  refine ⟨N, fun n hn S hSn hcap C hCcard hCprop hCcov A hA => ?_⟩
  refine hN n hn S hSn hcap C hCcard hCprop hCcov A fun L hL => ?_
  obtain ⟨hL4, hLavoid⟩ := hA L hL
  refine ⟨hL4, fun G hG => ?_⟩
  have havoid := hLavoid G hG
  have h4 : (S.filter (fun p => p ∈ L)).card = 4 := four_points_card hL4
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL4
  have hcapG : (S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0)).card ≤
      G.totalDegree := hbezout G S a b hab havoid
  refine ⟨havoid, hcapG, fun hdeg3 hall => ?_⟩
  have hfeq : S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0) =
      S.filter (fun p => p ∈ line[ℝ, a, b]) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hall p h.1 h.2⟩⟩
  rw [hfeq, h4] at hcapG
  omega

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4
