import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @masonhargrave
-- The split mirrors the merged exponent-7 reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1 by @ryansolves:
-- write v2(n) = 2^t * u with u odd and t >= 33; H1 says u = 1, H2 bounds t in the pure case v2(n) = 2^t.
-- The lemma `stripped` (remove the primes 5, 7, 13, 17, 19, 103, 617, 398581 forced by 1 + 3^13 = 4 * 398581)
-- follows the same step in pull request 64891 by @ptc-prover-bot.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-- No odd multiplier greater than one survives at any high binary level. -/
def H1 : Prop :=
  ∀ n t u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=13 →
    33≤t → Odd u → padicValNat 2 n=2^t*u → u=1

/-- For pure exponents only, bound the level of the stripped residual balance. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33≤t →
    (∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) →
    5∉Q → 7∉Q → 13∉Q → 17∉Q → 19∉Q → 103∉Q → 617∉Q → 398581∉Q →
    (2^(2^t)+1)*32768*(∏ p∈Q,(p+1))=2^(2^t+1)*19683*(∏ p∈Q,p) → t≤T

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow)

/-- Strip the primes forced by `1 + 3^13 = 4 * 398581`: the remaining simple primes satisfy
`(2^a+1) * 2^15 * ∏ (p+1) = 2^(a+1) * 3^9 * ∏ p`. -/
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex : n.factorization 3=13) :
    ∃ P : Finset ℕ, (∀ p∈P, p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      (2^(padicValNat 2 n)+1)*32768*(∏ p∈P,(p+1))=2^(padicValNat 2 n+1)*19683*(∏ p∈P,p) := by
  classical
  rw [←Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3} : Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [ex] at E
  change (2^a+1)*(1+3^13)*(∏ p∈Q,(p+1))=2^(a+1)*3^13*∏ p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=13)) E
  have down {p q : ℕ} (pP : p∈Q) (pq : q.Prime) (n2 : q≠2) (n3 : q≠3) (d : q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p398581 : 398581∈Q := F.2.2.2.2.2.2.1 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p617 := down (q:=617) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  have p103 := down (q:=103) p617 (by norm_num) (by decide) (by decide) (by decide)
  have p13 := down (q:=13) p103 (by norm_num) (by decide) (by decide) (by decide)
  have p7 := down (q:=7) p13 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,Finset.insert_subset_iff,p398581,p17,p19,p617,p5,p103,p13,p7]
  have balance : (2^a+1)*32768*(∏ q∈P,(q+1)) = 2^(a+1)*19683*∏ q∈P,q := by
    rw [←Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub,←Finset.prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^13)*((∏ q∈P,(q+1))*(∏ q∈I,(q+1))) =
      2^(a+1)*3^13*((∏ q∈P,q)*(∏ q∈I,q)) at E
    have va : (∏ q∈I,(q+1))=6197424864583680 := by decide +kernel
    have vb : (∏ q∈I,q)=3722655948517415 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=301535131829910615) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := Finset.mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (Finset.mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro pure bounded
  obtain ⟨T,cap⟩ := bounded
  refine ⟨2^T,fun n hn hS he div => ?_⟩
  by_cases nz : padicValNat 2 n=0
  · simp [nz]
  obtain ⟨t,u,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have co : Nat.Coprime 2 u := Nat.coprime_two_left.mpr odd
  have dp := (co.pow_left 33).dvd_of_dvd_mul_right (form ▸ div : 2^33∣2^t*u)
  have ht : 33≤t := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp dp
  have exactExp : padicValNat 2 n=2^t := by simpa [pure n t u hn hS he ht odd form] using form
  obtain ⟨P,pr,balance⟩ := stripped hn hS he
  rw [exactExp] at balance ⊢
  have out (q : ℕ) (hq : q∈({5,7,13,17,19,103,617,398581} : Finset ℕ)) : q∉P :=
    fun h => (pr q h).2.2 hq
  exact Nat.pow_le_pow_right (by decide) (cap t P ht
    (fun p hp => ⟨(pr p hp).1,by have := (pr p hp).2.1; omega,by have := (pr p hp).2.1; omega⟩)
    (out 5 (by decide)) (out 7 (by decide)) (out 13 (by decide)) (out 17 (by decide))
    (out 19 (by decide)) (out 103 (by decide)) (out 617 (by decide)) (out 398581 (by decide))
    balance)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
