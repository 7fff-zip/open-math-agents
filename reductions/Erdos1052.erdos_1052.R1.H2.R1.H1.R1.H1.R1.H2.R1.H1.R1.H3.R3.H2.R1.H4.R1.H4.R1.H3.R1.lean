import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! The middle q=47 residual has four ternary units. Constrain the least
ordinary prime to fourteen candidates and certify invariants of the full squarefree seed.
Separate the remaining bounds at the distinct physical prefix with least 383. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1
open Finset

/-- The least ordinary prime belongs to a catalogue of fourteen values. The possible minimum 487 from the initial product bound is ruled out in each ternary partition. -/
def H1 : Prop := ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) ∧
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
    (∑r∈S,(r+1).factorization 3)=4 ∧
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ)))) → (∃m∈S,m∈({191,281,383,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ) ∧ ∀t∈S,m≤t)

/-- The prime factors of the actual quotient satisfy two independent moment
conditions; at least one primitive source has binary valuation at most eight. -/
def H2 : Prop := ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) ∧
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
    (∑r∈S,(r+1).factorization 3)=4 ∧
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ)))) → Squarefree K ∧ K%1024=769 ∧ K%257=p%257 ∧ p≠257 ∧
    (p*(∑r∈K.primeFactors,(r-1)/(32*p)))%32=24 ∧
    Even (K.primeFactors.filter (fun r => r%3=2)).card ∧
    (K.primeFactors.filter (fun r => r%3=2)).card≤4 ∧
    ∃r∈S,r∣K ∧ 32*p∣r-1 ∧ 5≤(r-1).factorization 2 ∧ (r-1).factorization 2≤8

/-- Bound the index away from the physical minimum 383. -/
def H3 : Prop := ∃P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) ∧
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
    (∑r∈S,(r+1).factorization 3)=4 ∧
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ)))) → (∃m∈S,m∈({191,281,383,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ) ∧ ∀t∈S,m≤t) →
  (Squarefree K ∧ K%1024=769 ∧ K%257=p%257 ∧ p≠257 ∧
    (p*(∑r∈K.primeFactors,(r-1)/(32*p)))%32=24 ∧
    Even (K.primeFactors.filter (fun r => r%3=2)).card ∧
    (K.primeFactors.filter (fun r => r%3=2)).card≤4 ∧
    ∃r∈S,r∣K ∧ 32*p∣r-1 ∧ 5≤(r-1).factorization 2 ∧ (r-1).factorization 2≤8) → ¬(383∈S ∧ ∀r∈S,383≤r) → p≤P

/-- Bound the remaining state containing 383 as its least ordinary prime. -/
def H4 : Prop := ∃P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) ∧
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
    (∑r∈S,(r+1).factorization 3)=4 ∧
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ)))) → (∃m∈S,m∈({191,281,383,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ) ∧ ∀t∈S,m≤t) →
  (Squarefree K ∧ K%1024=769 ∧ K%257=p%257 ∧ p≠257 ∧
    (p*(∑r∈K.primeFactors,(r-1)/(32*p)))%32=24 ∧
    Even (K.primeFactors.filter (fun r => r%3=2)).card ∧
    (K.primeFactors.filter (fun r => r%3=2)).card≤4 ∧
    ∃r∈S,r∣K ∧ 32*p∣r-1 ∧ 5≤(r-1).factorization 2 ∧ (r-1).factorization 2≤8) → (383∈S ∧ ∀r∈S,383≤r) → p≤P

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H3 := by
  rintro excluded arithmetic ⟨A,other⟩ ⟨B,least⟩
  refine ⟨max A B,?_⟩
  intro p S
  dsimp only
  intro prime floor order ordinary balance blocked budget supplier
  let K := (2^(8*p)+1)/257
  have data : p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) ∧
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
    (∑r∈S,(r+1).factorization 3)=4 ∧
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) := ⟨prime,floor,order,ordinary,balance,blocked,budget,supplier⟩
  have front := excluded p S data
  have spec := arithmetic p S data
  by_cases hh : 383∈S ∧ ∀r∈S,383≤r
  · exact (least p S data front spec hh).trans (le_max_right _ _)
  · exact (other p S data front spec hh).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1
