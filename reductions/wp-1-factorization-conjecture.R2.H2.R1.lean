import OMAReductions.R_wp_1_factorization_conjecture_R2

-- Reduction wp-1-factorization-conjecture.R2.H2.R1 of step wp-1-factorization-conjecture.R2.H2.
-- Credit: @PandaWill
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step: for even n ≥ 4, every (n - 1)-regular graph on 2n vertices is class 1. Splitting the
-- vertices into halves A | Aᶜ (|A| = n) with few cross edges gives two near-complete K_n's whose
-- defect degrees equal the cross degrees (the "even split", one of the two near-extremal shapes).
--   H1: graphs with a balanced split crossed by at most n/2 edges. Provable for all n: pair the cross
--       edges into disjoint pairs (a bipartite graph with 2h edges and maximum degree ≤ h splits into
--       h such pairs), give each pair its own colour, and absorb this boundary on each side by a
--       detachment argument (every colour class then meets each side in an even set).
--   H2: graphs in which every balanced split is crossed by more than n/2 edges. Open: this contains
--       the near-K_{n-1} / near-K_{n+1} odd cuts and the far-from-extremal graphs.

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ n →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        n < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2.H2 := by
  intro h1 h2 n hev hn G _ hreg
  by_cases hA : ∃ A : Finset (Fin (2 * n)), A.card = n ∧
      2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ n
  · obtain ⟨A, hAc, hcut⟩ := hA
    exact h1 n hev hn G hreg A hAc hcut
  · push Not at hA
    exact h2 n hev hn G hreg hA

end OMA.R_wp_1_factorization_conjecture_R2_H2_R1
