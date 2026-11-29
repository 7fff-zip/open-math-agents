import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! Follow the unique supplier of 127 to a prime divisor of the cyclotomic
quotient. Separate finite index obstructions and the two-million terminal sieve
from the remaining upper bound on an actual reachable prime. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1
open Finset

/-- Eight indices have explicit arithmetic obstructions in the original balance. -/
def H1 : Prop := ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
  (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
  K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) ∧
  (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
  (∑r∈S,(r+1).factorization 3)=2 ∧
  (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
    (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ)))) →
  p∉({53,739,863,2029,40433,138461,338321,470891}:Finset ℕ)

/-- The squarefree quotient has a terminal reached from 127, and every such
terminal prime exceeds two million. -/
def H2 : Prop := ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  let T := fun r : ℕ => r∈S ∧ Relation.ReflTransGen (fun u t : ℕ => t∈S ∧ u∣t+1) 127 r ∧ r∣K
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
  (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
  K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) ∧
  (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
  (∑r∈S,(r+1).factorization 3)=2 ∧
  (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
    (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ)))) →
  Squarefree K ∧ (∃r,T r) ∧ (∀r,T r → 2000000<r)

/-- An upper bound on the least terminal reached from 127 remains to be proved. -/
def H3 : Prop := ∃ B : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
  let K := (2^(8*p)+1)/257
  let T := fun r : ℕ => r∈S ∧ Relation.ReflTransGen (fun u t : ℕ => t∈S ∧ u∣t+1) 127 r ∧ r∣K
  (p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
  (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
  K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) ∧
  (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
  (∑r∈S,(r+1).factorization 3)=2 ∧
  (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
    (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ)))) →
  p∉({53,739,863,2029,40433,138461,338321,470891}:Finset ℕ) → Squarefree K →
  (∃r,T r) → (∀r,T r → 2000000<r) → ∃r,T r ∧ r≤B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H2 := by
  rintro indices structureStep ⟨B,bound⟩
  refine ⟨(B-1)/32,?_⟩
  intro p S
  dsimp only
  intro prime large order ordinary balance blocked cost supplier
  let K := (2^(8*p)+1)/257
  have data : p.Prime ∧ 53≤p ∧ (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) ∧
  (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) ∧
  K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) ∧
  (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
  (∑r∈S,(r+1).factorization 3)=2 ∧
  (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
    (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ))) := ⟨prime,large,order,ordinary,balance,blocked,cost,supplier⟩
  obtain ⟨sq,ex,high⟩ := structureStep p S data
  obtain ⟨r,⟨rm,_,dv⟩,cap⟩ := bound p S data (indices p S data) sq ex high
  obtain ⟨low,rp,off⟩ := ordinary r rm
  have ne : r≠257 := by
    rintro rfl
    exact off (by decide)
  have step := (order r rp dv).resolve_left ne
  have le := Nat.le_of_dvd (by omega : 0<r-1) step
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1
