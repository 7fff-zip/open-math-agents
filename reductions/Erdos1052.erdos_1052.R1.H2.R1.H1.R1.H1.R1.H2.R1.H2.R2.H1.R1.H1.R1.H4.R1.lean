import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
# Direct and indirect routes of the remaining 43 suppliers

Odd prime factors of (q+1)/43 occur exactly once and support no other shifted
factor. The supplier survives reduction to every proper odd-coindex source.
Direct routes require a second primitive prime in odd degree. Deeper direct
routes lie in a long screened arithmetic progression. Indirect routes in the
class of 1031 cannot reach the source by dyadic edges alone.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1
open Finset

/-- A variable supplier has a full input ledger, inherits every proper odd-coindex source, and reaches the binary source directly or indirectly. -/
def H1 : Prop :=
  ∃A:ℕ,A≤18 ∧ ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) →  A≤a →
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) ∧
    ((q∣2^a+1 ∧ q%8≠7 ∧ q≠2^a+1 ∧ 3*q≠2^a+1 ∧
      (Odd a → a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ q*r∣(2^a+1)/3 ∧ 2*a∣r-1) ∧
      (∀h:ℕ,3≤h → 2^h∣a → 2^(h+2)∣q-1) ∧ (1048576∣a → 20384317441≤q)) ∨
     (¬q∣2^a+1 ∧ (∃g∈V,q∣g+1 ∧ 2*q≤g+1) ∧
      (q%840=191 → ∃x∈insert q V,∃y∈V,
        Relation.ReflTransGen (fun v w:ℕ=>w∈insert q V ∧ ∃h:ℕ,w+1=2^h*v) q x ∧
        (x=q ∨ x%120=103) ∧ x<y ∧ (3*x∣y+1 ∨ ∃p∈V,p≠x ∧ p*x∣y+1))))

/-- Bound direct suppliers with a second primitive prime in odd degree and the large congruence threshold in deep even degree. -/
def H2 : Prop :=
  ∃M:ℕ, ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → 
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) →
    (q∣2^a+1 ∧ q%8≠7 ∧ q≠2^a+1 ∧ 3*q≠2^a+1 ∧
      (Odd a → a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ q*r∣(2^a+1)/3 ∧ 2*a∣r-1) ∧
      (∀h:ℕ,3≤h → 2^h∣a → 2^(h+2)∣q-1) ∧ (1048576∣a → 20384317441≤q)) → a≤M

/-- Bound indirect suppliers with a genuine ordinary successor; the class of 1031 requires an additional odd factor on its outgoing trajectory. -/
def H3 : Prop :=
  ∃M:ℕ, ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → 
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) →
    (¬q∣2^a+1 ∧ (∃g∈V,q∣g+1 ∧ 2*q≤g+1) ∧
      (q%840=191 → ∃x∈insert q V,∃y∈V,
        Relation.ReflTransGen (fun v w:ℕ=>w∈insert q V ∧ ∃h:ℕ,w+1=2^h*v) q x ∧
        (x=q ∨ x%120=103) ∧ x<y ∧ (3*x∣y+1 ∨ ∃p∈V,p≠x ∧ p*x∣y+1))) → a≤M

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H4 := by
  rintro ⟨A,_,model⟩ ⟨D,direct⟩ ⟨I,indirect⟩
  refine ⟨max A (max D I),?_⟩
  intro a q V prime range edge once no11 floor sieve phase pr seed bal shifts present
  by_cases large : A≤a
  · obtain ⟨inputs,forms⟩ := model a q V prime range edge once no11 floor sieve phase pr seed bal shifts present large
    rcases forms with first|second
    · have bounded := direct a q V prime range edge once no11 floor sieve phase pr seed bal shifts present inputs first
      omega
    · have bounded := indirect a q V prime range edge once no11 floor sieve phase pr seed bal shifts present inputs second
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1
