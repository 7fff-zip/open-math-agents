import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1

/-! The two possible intersections of the Q-component with the repeated support and the forced ordinary sources in phase nine of P. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1
open Finset

/-- Classify the repeated and ordinary primes of the Q component. -/
def H1 : Prop :=
  let Q:ℕ:=5704689200685129054721
  let v:=padicValNat 2
  let F:Finset ℕ:={3,5,7,19,31,223,607,3967,8191}
  let E:Finset (ℕ×ℕ×ℕ):={(114689,14,7),(147457,36,18),(163841,40,20),(188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}
  ∀(n z:ℕ)(S:Finset ℕ),let e:=n.factorization
    let x:=e Q/4096
    let A:=Q^(e Q)+1
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) → 5∣n →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → e p=1 → p<50000 → p∈insert 16381 F) → Q∈S → 4096∣e Q → v n%256=128 →
    (∀r∈S,r∣A → r=z ∧ ∃t∈E,t.1=z ∧ x%t.2.1=t.2.2) →
    (x%14≠7 ∧ x%40≠20 ∧ x%46≠23 ∧ x%78≠39) ∧
    ((x%36=18 → z=147457) ∧ (x%6=3 → z=417793)) ∧
    (∀p∈S,p∣A ↔ (p=147457 ∧ x%36=18) ∨ (p=417793 ∧ x%6=3)) ∧
    (∀p,p.Prime → p≠2 → p∣A → p%3=1) ∧ Nat.Coprime (2^(v n)+1) A

/-- Count the required ordinary supplies to the prime 166303 in phase nine of P. -/
def H2 : Prop :=
  let P:ℕ:=59649589127497217
  let Q:ℕ:=5704689200685129054721
  let v:=padicValNat 2
  let F:Finset ℕ:={3,5,7,19,31,223,607,3967,8191}
  ∀(n:ℕ)(S:Finset ℕ),let e:=n.factorization
    let U:=n.primeFactors.filter (fun r=>r∉({2,P,Q,166303,201891841}:Finset ℕ))
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) → 5∣n →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → e p=1 → p<50000 → p∈insert 16381 F) → Q∈S → 4096∣e Q → S=insert 166303 {P,Q} → v (e P)=9 →
    256∣e 166303 ∧ 201891841∈n.primeFactors ∧ e 201891841=1 ∧
    (∑r∈U,(r+1).factorization 166303)+1=e 166303 ∧
    255≤∑r∈U,(r+1).factorization 166303 ∧ ∃r∈U,166303∣r+1

/-- Bound the successor breaks in the ninth dyadic phase of P. -/
def H3 : Prop :=
  let P:ℕ:=59649589127497217
  let Q:ℕ:=5704689200685129054721
  let v:=padicValNat 2
  let F:Finset ℕ:={3,5,7,19,31,223,607,3967,8191}
  ∃g:ℕ,∀n:ℕ,let z:ℕ:=166303
    let e:=n.factorization
    let a:=v n
    let S:Finset ℕ:=insert z {P,Q}
    let W:=∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p
    let l:=(((n.primeFactors.erase 2).erase 3).filter (fun p=>e p=1)).sort (·≤·)
    let A:=Q^(e Q)+1
    let U:=n.primeFactors.filter (fun r=>r∉({2,P,Q,166303,201891841}:Finset ℕ))
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀p∈S,25000≤p ∧ S.card+3≤p) → (∀p∈F,p∣n) → a%256=128 →
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → e p=1 → p<50000 → p∈insert 16381 F) → 16381∣n →
    (∑b∈S.filter (fun b=>16≤v (e b)),((e b)/2^v (e b)).divisors.card)+46≤a →
    (∀d∈({3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}:Finset ℕ),¬d∣a/128) → (a=128 ∨ 2176≤a) → 4096∣e Q →
    (1000075670/1000000000≤W ∧ W≤4398379319617/4398046511104 ∧
     (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧ 16∣e P ∧ e P%128≠64 ∧ e P%256≠128 ∧ ¬19423∣n) →
    v (e P)=9 → (256∣e 166303 ∧ 201891841∈n.primeFactors ∧ e 201891841=1 ∧
    (∑r∈U,(r+1).factorization 166303)+1=e 166303 ∧
    255≤∑r∈U,(r+1).factorization 166303 ∧ ∃r∈U,166303∣r+1) → (∀r∈S,¬r∣A) → Nat.Coprime (2^a+1) A → ((l.zip l.tail).filter (fun t=>decide (t.1≠(t.2+1)/2^(v (t.2+1))))).length≤g

/-- Bound the successor breaks outside the ninth dyadic phase of P. -/
def H4 : Prop :=
  let P:ℕ:=59649589127497217
  let Q:ℕ:=5704689200685129054721
  let v:=padicValNat 2
  let F:Finset ℕ:={3,5,7,19,31,223,607,3967,8191}
  ∃g:ℕ,∀n z:ℕ,let e:=n.factorization
    let a:=v n
    let S:Finset ℕ:=insert z {P,Q}
    let W:=∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p
    let l:=(((n.primeFactors.erase 2).erase 3).filter (fun p=>e p=1)).sort (·≤·)
    let A:=Q^(e Q)+1
    let x:=e Q/4096
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀p∈S,25000≤p ∧ S.card+3≤p) → (∀p∈F,p∣n) → a%256=128 →
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → e p=1 → p<50000 → p∈insert 16381 F) → 16381∣n →
    (∑b∈S.filter (fun b=>16≤v (e b)),((e b)/2^v (e b)).divisors.card)+46≤a →
    (∀d∈({3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}:Finset ℕ),¬d∣a/128) → (a=128 ∨ 2176≤a) → 4096∣e Q →
    (1000075670/1000000000≤W ∧ W≤4398379319617/4398046511104 ∧
     (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧ 16∣e P ∧ e P%128≠64 ∧ e P%256≠128 ∧ ¬19423∣n) →
    z.Prime → z≤500000 → v (e P)≠9 →
    (v (e P)∈({18,24}:Finset ℕ) → v (e Q)∉({11,20,28}:Finset ℕ)) →
    ((x%14≠7 ∧ x%40≠20 ∧ x%46≠23 ∧ x%78≠39) ∧
    ((x%36=18 → z=147457) ∧ (x%6=3 → z=417793)) ∧
    (∀p∈S,p∣A ↔ (p=147457 ∧ x%36=18) ∨ (p=417793 ∧ x%6=3)) ∧
    (∀p,p.Prime → p≠2 → p∣A → p%3=1) ∧ Nat.Coprime (2^(v n)+1) A) → ((l.zip l.tail).filter (fun t=>decide (t.1≠(t.2+1)/2^(v (t.2+1))))).length≤g

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1.H2 := by
  rintro core nine ⟨g,narrow⟩ ⟨k,other⟩
  refine ⟨max g k,?_⟩
  let P:ℕ:=59649589127497217
  let Q:ℕ:=5704689200685129054721
  let v:=padicValNat 2
  intro n S raw common three extra mass
  obtain ⟨hn,ker,floor,fixed,ha,prod,pm,qm,_,loc,p16381⟩ := raw
  obtain ⟨_,_,_,paired⟩ := common
  obtain ⟨budget,forbid,gap,dq,z,zmem,zp,_,zh,shape,select,cover⟩ := extra
  have five : 5∣n := fixed 5 (by decide)
  have lo (p : ℕ) (m : p∈S) := (floor p m).1
  obtain ⟨cuts,ids,equiv,white,cop⟩ := core n z S hn ker lo five loc qm dq ha cover
  by_cases phase : v (n.factorization P)=9
  · have ez:=select phase
    subst z
    have res := nine n S hn ker lo five loc qm dq shape phase
    have clear (r : ℕ) (m : r∈S) (d : r∣Q^(n.factorization Q)+1) : False := by
      have eq: r=166303 := (cover r m d).1
      obtain ⟨e,_⟩|⟨e,_⟩ := (equiv r m).mp d <;> omega
    subst S
    exact (narrow n hn ker floor fixed ha prod loc p16381 budget forbid gap dq mass phase res clear cop).trans (le_max_left _ _)
  · have pairBound (p : v (n.factorization P)∈({18,24}:Finset ℕ))
        (q : v (n.factorization Q)∈({11,20,28}:Finset ℕ)) : False := by
      have bad:7≤S.card := (paired p q).1
      omega
    subst S
    exact (other n z hn ker floor fixed ha prod loc p16381 budget forbid gap dq mass zp zh phase pairBound
      ⟨cuts,ids,equiv,white,cop⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1
