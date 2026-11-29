import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

/-! Separate the second dyadic phase of 17 from the remaining phases. In the two fixed large phases the unique simple prime congruent to two modulo three must occur in the primitive 17-component. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n z q : ℕ,
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    s=2 → z∈({5,19,79,157,41761}:Finset ℕ) →
    (if z=5 then 10 else if z=19 ∨ z=79 then 8 else if z=157 then 4 else 3)≤padicValNat 2 (n.factorization z) ∧
      (z∈({19,79,157}:Finset ℕ) → q=5)

def H2 : Prop :=
  ∀ n z q : ℕ,
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    q∈n.primeFactors → ((s=12 ∧ z=4169729) ∨ (s=24 ∧ z=167772161)) →
    q∣(17^(2^s)+1)/(2*z) ∧ orderOf (17:ZMod q)=2^(s+1) ∧ 2^(s+1)∣q-1 ∧ 2^(s+12)<q ∧
      (∀v∈n.primeFactors,v≠17 → ¬q∣v^(n.factorization v)+1)

def H3 : Prop :=
  ∃A : ℕ, ∀n z q : ℕ,
    let S : Finset ℕ:={17,z}
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z.Prime → z≠17 → n.factorization 3=1 →
    a%8=4 → Even (n.factorization 17) → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    (∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) → (q∣2^a+1 → ¬q∣a) → s≠1 → s∉({3,4,5,6,7,8,11,13}:Finset ℕ) →
    (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) → (s=12 → z=4169729) → (s=17 → z=330301441) → (s=24 → z=167772161) →
    (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → (∀u∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),u.1∣a → z∈u.2) → s=2 →
    ((if z=5 then 10 else if z=19 ∨ z=79 then 8 else if z=157 then 4 else 3)≤padicValNat 2 (n.factorization z) ∧
      (z∈({19,79,157}:Finset ℕ) → q=5)) → a≤A

def H4 : Prop :=
  ∃A : ℕ, ∀n z q : ℕ,
    let S : Finset ℕ:={17,z}
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z.Prime → z≠17 → n.factorization 3=1 →
    a%8=4 → Even (n.factorization 17) → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    (∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) → (q∣2^a+1 → ¬q∣a) → s≠1 → s∉({3,4,5,6,7,8,11,13}:Finset ℕ) →
    (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) → (s=12 → z=4169729) → (s=17 → z=330301441) → (s=24 → z=167772161) →
    (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → (∀u∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),u.1∣a → z∈u.2) → s≠2 →
    ((s=12 ∨ s=24) → q∣(17^(2^s)+1)/(2*z) ∧ orderOf (17:ZMod q)=2^(s+1) ∧ 2^(s+1)∣q-1 ∧ 2^(s+12)<q ∧
      (∀v∈n.primeFactors,v≠17 → ¬q∣v^(n.factorization v)+1)) → a≤A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1.H3 := by
  rintro lower higher ⟨A,small⟩ ⟨B,other⟩
  refine ⟨max A B,?_⟩
  intro n z q S a s hn ker zp nz e3 ha ev par mq q9 eq1 unq cover once off banned two twelve seventeen last forbid cases
  by_cases phase : padicValNat 2 (n.factorization 17)=2
  · exact (small n z q hn ker zp nz e3 ha ev par mq q9 eq1 unq cover once off banned two twelve seventeen last forbid cases phase
      (lower n z q hn ker q9 eq1 unq phase (two phase))).trans (le_max_left _ _)
  · apply (le_trans · (le_max_right A B))
    apply other n z q hn ker zp nz e3 ha ev par mq q9 eq1 unq cover once off banned two twelve seventeen last forbid cases phase
    rintro (hs|hs)
    · exact higher n z q hn ker q9 eq1 unq mq (Or.inl ⟨hs,twelve hs⟩)
    · exact higher n z q hn ker q9 eq1 unq mq (Or.inr ⟨hs,last hs⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1
