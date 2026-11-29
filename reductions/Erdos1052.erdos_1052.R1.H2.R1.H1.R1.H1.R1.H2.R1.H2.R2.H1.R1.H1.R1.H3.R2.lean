import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
# Coupled terminal classes for the 773 supplier

The actual shifted-factor graph gives one terminal for the 773 supplier and one
for the mandatory prime 23 or 31. Each class has its own product formula. The
three-adic cost of the 773 class controls how many other odd terminals can rely
on external odd factors. Deep even source terminals lie in a fixed progression.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R2
open Finset

/-- Beyond an absolute threshold the 773 supplier and the mandatory companion have
unique terminal classes with an exact local product formula. -/
def H1 : Prop :=
  ∃A:ℕ,A≤576 ∧ ∀(a:ℕ)(V:Finset ℕ), 
    let W (l:ℕ) (B:Finset ℕ) := ∑x∈B,(x+1).factorization l
    A≤a →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    ((2^a+1)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^6*773)*(∏p∈V,p)) →
    (¬773∣2^a+1) →
    (∃g∈V,773∣g+1 ∧ 4637≤g ∧ (100000<g ∨ g∈({4637,13913,27827,72661,81937}:Finset ℕ))) →
    ((23∈V ∧ 31∉V) ∨ (31∈V ∧ 23∉V)) →
    (20+(W 2 V)=a+1 ∧
      (2^a+1).factorization 3+(W 3 V)=6 ∧
      (W 773 V)=1 ∧
      (Odd a → a.Prime ∧ ∃p∈V,p.Prime ∧ p∣(2^a+1)/3 ∧ 2*a∣p-1 ∧ a^2<p ∧ 2^(Nat.sqrt a-4)<p) ∧
      (1048576∣a → ∀p∈V,p∣2^a+1 → 4194304∣p-1)) ∧
    ∃(c g r s:ℕ)(S T:Finset ℕ), ((c=23 ∧ 31∉V ∨ c=31 ∧ 23∉V) ∧
      773∣g+1 ∧
      4637≤g ∧
      (100000<g ∨ g∈({4637,13913,27827,72661,81937}:Finset ℕ)) ∧
      g∈S ∧
      r∈S ∧
      r∣2^a+1 ∧
      c∈T ∧
      s∈T ∧
      s∣2^a+1 ∧
      (∀x,x∈S ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x r) ∧
      (∀x,x∈T ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x s) ∧
      (W 773 S)=1 ∧
      1≤(W 2 S) ∧
      (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)≤(W 3 S) ∧
      (c=23 → 1≤(W 3 T) ∧ 3≤(W 2 T)) ∧
      (c=31 → 5≤(W 2 T)) ∧
      (r*(∏x∈S,(x+1))=2^(W 2 S)*3^(W 3 S)*773*(∏x∈S,x)) ∧
      (Odd a → (let N := ((2^a+1)/3).primeFactors.card; let m := N-(6-(W 3 S)); m*(m+4)+N≤a-19))) ∧
      ((r=s ∧
      S=T ∧
      (c=23 → (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)+1≤(W 3 S))) ∨
       (r≠s ∧
      Disjoint S T ∧
      (W 773 T)=0 ∧
      (∀l:ℕ,(W l S)+(W l T)≤(W l V)) ∧
      (s*(∏x∈T,(x+1))=2^(W 2 T)*3^(W 3 T)*(∏x∈T,x))))

/-- The supplier and the companion share a terminal, with their actual three-adic costs in one component. -/
def H2 : Prop :=
  ∃M:ℕ, ∀(a:ℕ)(V:Finset ℕ), 
    let W (l:ℕ) (B:Finset ℕ) := ∑x∈B,(x+1).factorization l
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^6*773)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (¬773∣2^a+1) →
    (20+(W 2 V)=a+1 ∧
      (2^a+1).factorization 3+(W 3 V)=6 ∧
      (W 773 V)=1 ∧
      (Odd a → a.Prime ∧ ∃p∈V,p.Prime ∧ p∣(2^a+1)/3 ∧ 2*a∣p-1 ∧ a^2<p ∧ 2^(Nat.sqrt a-4)<p) ∧
      (1048576∣a → ∀p∈V,p∣2^a+1 → 4194304∣p-1)) →
    ∀(c g r s:ℕ)(S T:Finset ℕ), ((c=23 ∧ 31∉V ∨ c=31 ∧ 23∉V) ∧
      773∣g+1 ∧
      4637≤g ∧
      (100000<g ∨ g∈({4637,13913,27827,72661,81937}:Finset ℕ)) ∧
      g∈S ∧
      r∈S ∧
      r∣2^a+1 ∧
      c∈T ∧
      s∈T ∧
      s∣2^a+1 ∧
      (∀x,x∈S ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x r) ∧
      (∀x,x∈T ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x s) ∧
      (W 773 S)=1 ∧
      1≤(W 2 S) ∧
      (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)≤(W 3 S) ∧
      (c=23 → 1≤(W 3 T) ∧ 3≤(W 2 T)) ∧
      (c=31 → 5≤(W 2 T)) ∧
      (r*(∏x∈S,(x+1))=2^(W 2 S)*3^(W 3 S)*773*(∏x∈S,x)) ∧
      (Odd a → (let N := ((2^a+1)/3).primeFactors.card; let m := N-(6-(W 3 S)); m*(m+4)+N≤a-19))) →
      (r=s ∧
      S=T ∧
      (c=23 → (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)+1≤(W 3 S))) → a≤M

/-- The supplier and the companion have disjoint components, and the second component has no factor 773. -/
def H3 : Prop :=
  ∃M:ℕ, ∀(a:ℕ)(V:Finset ℕ), 
    let W (l:ℕ) (B:Finset ℕ) := ∑x∈B,(x+1).factorization l
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^6*773)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (¬773∣2^a+1) →
    (20+(W 2 V)=a+1 ∧
      (2^a+1).factorization 3+(W 3 V)=6 ∧
      (W 773 V)=1 ∧
      (Odd a → a.Prime ∧ ∃p∈V,p.Prime ∧ p∣(2^a+1)/3 ∧ 2*a∣p-1 ∧ a^2<p ∧ 2^(Nat.sqrt a-4)<p) ∧
      (1048576∣a → ∀p∈V,p∣2^a+1 → 4194304∣p-1)) →
    ∀(c g r s:ℕ)(S T:Finset ℕ), ((c=23 ∧ 31∉V ∨ c=31 ∧ 23∉V) ∧
      773∣g+1 ∧
      4637≤g ∧
      (100000<g ∨ g∈({4637,13913,27827,72661,81937}:Finset ℕ)) ∧
      g∈S ∧
      r∈S ∧
      r∣2^a+1 ∧
      c∈T ∧
      s∈T ∧
      s∣2^a+1 ∧
      (∀x,x∈S ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x r) ∧
      (∀x,x∈T ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x s) ∧
      (W 773 S)=1 ∧
      1≤(W 2 S) ∧
      (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)≤(W 3 S) ∧
      (c=23 → 1≤(W 3 T) ∧ 3≤(W 2 T)) ∧
      (c=31 → 5≤(W 2 T)) ∧
      (r*(∏x∈S,(x+1))=2^(W 2 S)*3^(W 3 S)*773*(∏x∈S,x)) ∧
      (Odd a → (let N := ((2^a+1)/3).primeFactors.card; let m := N-(6-(W 3 S)); m*(m+4)+N≤a-19))) →
      (r≠s ∧
      Disjoint S T ∧
      (W 773 T)=0 ∧
      (∀l:ℕ,(W l S)+(W l T)≤(W l V)) ∧
      (s*(∏x∈T,(x+1))=2^(W 2 T)*3^(W 3 T)*(∏x∈T,x))) → a≤M

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 := by
  rintro ⟨A,hA,structure773⟩ ⟨B,shared⟩ ⟨C,separate⟩
  refine ⟨max A (max B C),?_⟩
  intro a V floor sieve phase pr seed bal shifts no773 supplier companion
  by_cases large : A≤a
  · obtain ⟨globals,c,g,r,s,S,T,located,forms⟩ := structure773 a V large pr bal no773 supplier companion
    rcases forms with same|different
    · have bound := shared a V floor sieve phase pr seed bal shifts no773 globals c g r s S T located same
      omega
    · have bound := separate a V floor sieve phase pr seed bal shifts no773 globals c g r s S T located different
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R2
