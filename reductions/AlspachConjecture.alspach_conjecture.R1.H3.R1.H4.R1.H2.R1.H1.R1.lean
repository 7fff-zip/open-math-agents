import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1

/-! Small-order cases at orders fifteen through twenty. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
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
      (a.count n = 1 ∧ (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ) ∧ 3 ≤ a.count 5 ∧ (n = 24 → 2 ≤ a.count 4))) → n ≤ 20 → (n ≤ 16) → realizes n a

def H2 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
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
      (a.count n = 1 ∧ (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ) ∧ 3 ≤ a.count 5 ∧ (n = 24 → 2 ≤ a.count 4))) → n ≤ 20 → (17 ≤ n ∧ n ≤ 18) → realizes n a

def H3 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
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
      (a.count n = 1 ∧ (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ) ∧ 3 ≤ a.count 5 ∧ (n = 24 → 2 ≤ a.count 4))) → n ≤ 20 → (19 ≤ n) → realizes n a

theorem main : H1 → H2 → H3 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1.H1]
  intro low middle high n hn h1 h2 h3 a hb ht hc ha hs upper
  by_cases lo : n ≤ 16
  · exact low n hn h1 h2 h3 a hb ht hc ha hs upper lo
  by_cases mid : n ≤ 18
  · exact middle n hn h1 h2 h3 a hb ht hc ha hs upper ⟨by omega,mid⟩
  · exact high n hn h1 h2 h3 a hb ht hc ha hs upper (by omega)

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1
