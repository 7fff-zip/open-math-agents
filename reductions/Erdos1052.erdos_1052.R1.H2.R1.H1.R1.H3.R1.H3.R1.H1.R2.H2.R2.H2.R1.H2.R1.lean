import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H2.R1
-- Credit: @RGerhardt-Pressmind

/-! A prime of controlled multiplicative order divides the 29-source. The occurrence of 13
determines the available suppliers of 7 and 61. Bound the two resulting dyadic exponents. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R1
open Finset

/-- Bound the primes in the 29-source, realize its exact dyadic order, and identify the supplier of 7 when 13 divides the number. -/
def H1 : Prop :=
  ∀n : ℕ,
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    let e:=n.factorization 29
    let t:=padicValNat 2 e
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 1024∣n.factorization 29 → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) →
    ((∀p : ℕ,p.Prime → p≠2 → p∣1+29^e → 100005889≤p) ∧
      (∃r∈n.primeFactors,100005889≤r ∧ r%3=1 ∧ r∣1+29^e ∧ orderOf (29:ZMod r)=2^(t+1) ∧ padicValNat 2 (r-1)=t+1) ∧
      t∉([11,13,15,16,17,20,35,36,40]:List ℕ) ∧ (3∣e → 524288∣e)) ∧
    (13∣n → 7∣n ∧ ¬223∣n ∧ (∀p∈n.primeFactors,7∣1+p^n.factorization p → p=13))

/-- Force ten simple primes and classify every supplier of 61 in the 13-free case. -/
def H2 : Prop :=
  ∀n : ℕ,
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 1024∣n.factorization 29 → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → (¬13∣n) →
    ({7,31,61,67,127,223,271,463,541,577}:Finset ℕ)⊆n.primeFactors ∧
      (487∣n ↔ ¬1951∣n) ∧ (∀p∈n.primeFactors,61∣1+p^n.factorization p → (p=487 ∨ p=1951))

/-- Bound the dyadic exponent in the case where 13 supplies 7, retaining the large 29-source prime. -/
def H3 : Prop :=
  ∃A : ℕ, ∀n : ℕ,
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    let e:=n.factorization 29
    let t:=padicValNat 2 e
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 1024∣n.factorization 29 → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → 13∣n →
    ((∀p : ℕ,p.Prime → p≠2 → p∣1+29^e → 100005889≤p) ∧
      (∃r∈n.primeFactors,100005889≤r ∧ r%3=1 ∧ r∣1+29^e ∧ orderOf (29:ZMod r)=2^(t+1) ∧ padicValNat 2 (r-1)=t+1) ∧
      t∉([11,13,15,16,17,20,35,36,40]:List ℕ) ∧ (3∣e → 524288∣e)) →
    (7∣n ∧ ¬223∣n ∧ (∀p∈n.primeFactors,7∣1+p^n.factorization p → p=13)) → a≤A

/-- Bound the dyadic exponent in the 13-free case with an identified supplier of 61 and the large 29-source prime. -/
def H4 : Prop :=
  ∃A : ℕ, ∀n : ℕ,
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    let e:=n.factorization 29
    let t:=padicValNat 2 e
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 1024∣n.factorization 29 → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → (¬13∣n) →
    ((∀p : ℕ,p.Prime → p≠2 → p∣1+29^e → 100005889≤p) ∧
      (∃r∈n.primeFactors,100005889≤r ∧ r%3=1 ∧ r∣1+29^e ∧ orderOf (29:ZMod r)=2^(t+1) ∧ padicValNat 2 (r-1)=t+1) ∧
      t∉([11,13,15,16,17,20,35,36,40]:List ℕ) ∧ (3∣e → 524288∣e)) →
    (({7,31,61,67,127,223,271,463,541,577}:Finset ℕ)⊆n.primeFactors ∧
      (487∣n ↔ ¬1951∣n) ∧ (∀p∈n.primeFactors,61∣1+p^n.factorization p → (p=487 ∨ p=1951))) → a≤A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1.H2 := by
  rintro facts split61 ⟨A,with13⟩ ⟨B,without13⟩
  refine ⟨max A B,?_⟩
  intro n _a _s hn rep three ha phase de five unique a5 bcuts roots idx
  obtain ⟨common,from13⟩ := facts n hn rep three ha phase de five unique a5 bcuts roots idx
  by_cases present : 13∣n
  · exact (with13 n hn rep three ha phase de five unique a5 bcuts roots idx present common (from13 present)).trans (Nat.le_max_left ..)
  · exact (without13 n hn rep three ha phase de five unique a5 bcuts roots idx present common
      (split61 n hn rep three ha phase de five unique a5 bcuts roots idx present)).trans (Nat.le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R1
