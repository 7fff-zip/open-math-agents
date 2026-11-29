import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1

/-! Ancestor lists with at most one Hamilton cycle. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H4_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
    ∀ (k : ℕ), 15 ≤ k → ∀ r : Multiset ℕ, (r.filter (5 < ·)).card ≤ 2 → realizes k (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → realizes k (5 ::ₘ 5 ::ₘ r)

def H2 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
    (∀ (k : ℕ), 15 ≤ k → ∀ r : Multiset ℕ, (r.filter (5 < ·)).card ≤ 2 → realizes k (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → realizes k (5 ::ₘ 5 ::ₘ r)) →
    let holds := fun k : ℕ => ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ k) →
      m.sum = (if Odd k then k.choose 2 else k.choose 2 - k / 2) → realizes k m
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) →
      a.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      (a.count n = 1 ∧ ((Odd n ∧ (3*n-11)/2 ≤ a.count 5) ∨ (Even n ∧ 2*n-9 ≤ a.count 5))) → realizes n a

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H4]
  intro trade transfer n hn
  exact transfer n hn trade

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H4_R1
