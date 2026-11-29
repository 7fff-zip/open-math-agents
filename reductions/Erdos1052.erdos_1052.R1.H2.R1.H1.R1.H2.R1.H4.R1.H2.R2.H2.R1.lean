import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2
import Mathlib

/-! Large prime factors of the exponent of 11 and primitive divisors of the odd prime component. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R2.H2.R1
-- Credit: @perturbedmuffin
-- Subbarao and Warren's prime-component identity is supplied by the first reduction
-- of @adammcarter. Prior notes #279683 and #283244 of @wkblack treated the simple
-- 7-supplier and bounded the exponent below by 58. We use their binary 5/3 charge.
-- The list form of the Lucas criterion follows Asher Lanzone, commit ee294cc191.
-- Divisors used in the finite sieve were found with FactorDB and are verified below.
-- uses note #279683
-- uses note #322872

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1

-- A prime odd part forces a prime divisor of exact order 4u.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 4 = 2 → n.factorization 11 % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n →
    let u := n.factorization 11 / 2
    u.Prime → 191 ≤ u →
    (∃ q, q.Prime ∧ q ∣ n ∧ q ∣ 11 ^ n.factorization 11 + 1 ∧
      orderOf (11 : ZMod q) = 4*u ∧ 12*u ∣ q-1) →
    padicValNat 2 n ≤ A

-- A composite odd part forces at least two different large prime divisors of the seed.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 4 = 2 → n.factorization 11 % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n →
    let u := n.factorization 11 / 2
    ¬ u.Prime → 72962 ≤ n.factorization 11 →
    (∀ l, l.Prime → l ∣ u → 191 ≤ l) →
    (∀ l j, l.Prime → 0 < j → l^j ∣ u →
      ∃ q, q.Prime ∧ q ∣ n ∧ q ∣ 11 ^ n.factorization 11 + 1 ∧
        orderOf (11 : ZMod q) = 4*l^j ∧ 12*l^j ∣ q-1) →
    (∃ q r, q ≠ r ∧ q.Prime ∧ r.Prime ∧ q ∣ n ∧ r ∣ n ∧
      q ∣ 11 ^ n.factorization 11 + 1 ∧ r ∣ 11 ^ n.factorization 11 + 1 ∧
      2293 ≤ q ∧ 2293 ≤ r ∧ orderOf (11 : ZMod q) ≠ orderOf (11 : ZMod r)) →
    padicValNat 2 n ≤ A

open Polynomial

private theorem prime_residue {m : ℕ} (hm : m % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,hm⟩
  | mul a b ia ib =>
    have h : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at hm
      by_contra! h
      have ha : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hb : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp_all
    rcases h with h|h
    · obtain ⟨p,hp,hpa,hp3⟩ := ia h
      exact ⟨p,hp,hpa.trans (dvd_mul_right ..),hp3⟩
    · obtain ⟨p,hp,hpb,hp3⟩ := ib h
      exact ⟨p,hp,hpb.trans (dvd_mul_left ..),hp3⟩

private theorem factor_dvd {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hc : d.Coprime 2) (hd : d ∣ 1 + q^n.factorization q) : d ∣ n := by
  apply hc.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hq)

private theorem simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hp : p.Prime) (hd : p∣n) (ht : p≠2) (hz : p≠11) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have neg : ¬ 2 ≤ n.factorization p := fun h => hz <| (hs p).mp
    ⟨hp, ht, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩
  omega

private theorem charge {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (h5 : 5∣n)
    (hp : p.Prime) (hd : p∣n) (h2 : p≠2) (hp5 : p≠5) (hz : p≠11) (h3 : p%3=2) : False := by
  have h5m := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 5 by decide,h5,hn.2.ne'⟩
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have sub : ({p,5}:Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [Finset.prod_pair hp5, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    simple hn hs hp hd h2 hz, simple hn hs (by decide) h5 (by decide) (by decide)] at hh
  have hy : (9:ℕ) ∣ (1+p^1)*(1+5^1) := mul_dvd_mul (by rw [pow_one]; omega : 3 ∣ 1+p^1) (by decide : 3∣1+5^1)
  have h9 := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left (hy.trans hh)
  exact (by decide : (3:ℕ)≠11) ((hs 3).mp ⟨by decide,by decide,h9⟩)

private theorem bad {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (h5 : 5∣n) (hd : m∣n)
    (h3 : m%3=2) (h : ¬2∣m ∧ ¬5∣m ∧ ¬11∣m) : False := by
  obtain ⟨p,hp,hm,hr⟩ := prime_residue h3
  exact charge hn hs h5 hp (hm.trans hd) (fun e => h.1 (e ▸ hm))
    (fun e => h.2.1 (e ▸ hm)) (fun e => h.2.2 (e ▸ hm)) hr

private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private theorem next {n q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (hp : q.Prime) (hq : q∣n)
    (h2 : q≠2) (hz : q≠11) (hc : d.Coprime 2) (hd : d∣1+q) : d∣n := by
  apply factor_dvd hn (Nat.mem_primeFactors.mpr ⟨hp,hq,hn.2.ne'⟩) hc
  simpa [simple hn hs hp hq h2 hz] using hd

private theorem seed5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4 = 2) : 5∣n := by
  have me : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have h5 : 5 ∣ n := by
    apply factor_dvd hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩) (by decide)
    let k := 2*(padicValNat 2 n / 4)+1
    have hk : n.factorization 2=2*k := by dsimp [k]; omega
    have h := (show Odd k from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^2:ℕ) 1
    simpa only [one_pow, ←pow_mul, ←hk, show (2:ℕ)^2+1=5 by decide, Nat.add_comm 1] using h
  exact h5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem prime9768997162071483134919121 : Nat.Prime 9768997162071483134919121 := by
  apply lucas (47 : ZMod 9768997162071483134919121) [(2,4),(3,2),(5,1),(7,1),(11,2),(13,1),(19,1),(37,1),(1117,1),(7321,1),(10657,1),(20113,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem prime1990415149 : Nat.Prime 1990415149 := by
  apply lucas (2 : ZMod 1990415149) [(2,2),(3,1),(17,1),(19,1),(37,1),(13879,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem prime212601841 : Nat.Prime 212601841 := by
  apply lucas (34 : ZMod 212601841) [(2,4),(3,1),(5,1),(11,2),(7321,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num1,by reduce_mod_char; decide⟩

private theorem collide {p q r n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (pp : p.Prime) (qq : q.Prime) (pd : p∣n) (qd : q∣n)
    (h2p : p≠2) (h2q : q≠2) (hzp : p≠11) (hzq : q≠11) (ne : p≠q)
    (rr : r.Prime) (hr2 : r≠2) (hr11 : r≠11) (hc : (r^2).Coprime 2)
    (rp : r∣1+p) (rq : r∣1+q) : False := by
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨qq,qd,hn.2.ne'⟩
  have w := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1+x^n.factorization x) sub
  rw [Finset.prod_pair ne, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
       simple hn hs pp pd h2p hzp,simple hn hs qq qd h2q hzq,pow_one,pow_one] at w
  have sq := (show r^2∣(1+p)*(1+q) by simpa [pow_two] using mul_dvd_mul rp rq).trans w
  exact hr11 ((hs r).mp ⟨rr,hr2,hc.dvd_of_dvd_mul_left sq⟩)

theorem c0 : Nat.Prime 6304673 := by
  apply lucas (3 : ZMod 6304673) [(2,5),(11,1),(17911,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c1 : Nat.Prime 7746049 := by
  apply lucas (14 : ZMod 7746049) [(2,9),(3,2),(41,2)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c2 : Nat.Prime 1106131489 := by
  apply lucas (19 : ZMod 1106131489) [(2,5),(3,1),(7,2),(11,1),(21377,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c3 : Nat.Prime 110137817 := by
  apply lucas (3 : ZMod 110137817) [(2,3),(53,1),(67,1),(3877,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c4 : Nat.Prime 447600088289 := by
  apply lucas (3 : ZMod 447600088289) [(2,5),(127,1),(110137817,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c3,by reduce_mod_char; decide⟩
theorem c5 : Nat.Prime 11880396653 := by
  apply lucas (2 : ZMod 11880396653) [(2,2),(41,1),(97,1),(463,1),(1613,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c6 : Nat.Prime 23760793307 := by
  apply lucas (2 : ZMod 23760793307) [(2,1),(11880396653,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c5,by reduce_mod_char; decide⟩
theorem c7 : Nat.Prime 13928006777524033 := by
  apply lucas (7 : ZMod 13928006777524033) [(2,6),(3,1),(43,1),(71,1),(23760793307,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c6,by reduce_mod_char; decide⟩
theorem c8 : Nat.Prime 67810837 := by
  apply lucas (2 : ZMod 67810837) [(2,2),(3,1),(1117,1),(5059,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c9 : Nat.Prime 60452299526829977341 := by
  apply lucas (2 : ZMod 60452299526829977341) [(2,2),(3,3),(5,1),(7,1),(6353,1),(37123,1),(67810837,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c8,by reduce_mod_char; decide⟩
theorem c10 : Nat.Prime 21283620033217629539178799361 := by
  apply lucas (3 : ZMod 21283620033217629539178799361) [(2,8),(5,1),(23,1),(11959,1),(60452299526829977341,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c9,by reduce_mod_char; decide⟩
theorem c11 : Nat.Prime 92987231 := by
  apply lucas (7 : ZMod 92987231) [(2,1),(5,1),(7,1),(307,1),(4327,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c12 : Nat.Prime 1507962899249 := by
  apply lucas (3 : ZMod 1507962899249) [(2,4),(13,2),(67,1),(1193,1),(6977,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c13 : Nat.Prime 3659233404740477018363752843393 := by
  apply lucas (10 : ZMod 3659233404740477018363752843393) [(2,7),(3,1),(37,1),(463,1),(3967,1),(92987231,1),(1507962899249,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c11,by reduce_mod_char; decide⟩
  · exact ⟨c12,by reduce_mod_char; decide⟩
theorem c14 : Nat.Prime 473017771 := by
  apply lucas (22 : ZMod 473017771) [(2,1),(3,2),(5,1),(23,1),(228511,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c15 : Nat.Prime 11754469 := by
  apply lucas (2 : ZMod 11754469) [(2,2),(3,2),(11,1),(29683,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
theorem c16 : Nat.Prime 11577087997483997 := by
  apply lucas (2 : ZMod 11577087997483997) [(2,2),(13,1),(17,1),(29,1),(103,1),(373,1),(11754469,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c15,by reduce_mod_char; decide⟩
theorem c17 : Nat.Prime 18827439198518071411905641432717 := by
  apply lucas (2 : ZMod 18827439198518071411905641432717) [(2,2),(97,1),(8861,1),(473017771,1),(11577087997483997,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c14,by reduce_mod_char; decide⟩
  · exact ⟨c16,by reduce_mod_char; decide⟩
theorem c18 : Nat.Prime 18074341630577348555429415775408321 := by
  apply lucas (33 : ZMod 18074341630577348555429415775408321) [(2,6),(3,1),(5,1),(18827439198518071411905641432717,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c17,by reduce_mod_char; decide⟩
theorem c19 : Nat.Prime 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 := by
  apply lucas (47 : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) [(2,7),(3,2),(5,1),(7,1),(11,2),(13,1),(17,1),(19,1),(37,1),(97,1),(193,1),(241,1),(257,1),(577,1),(1117,1),(1777,1),(2689,1),(7321,1),(10657,1),(20113,1),(51329,1),(850177,1),(6304673,1),(7746049,1),(1106131489,1),(447600088289,1),(13928006777524033,1),(21283620033217629539178799361,1),(3659233404740477018363752843393,1),(18074341630577348555429415775408321,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨c0,by reduce_mod_char; decide⟩
  · exact ⟨c1,by reduce_mod_char; decide⟩
  · exact ⟨c2,by reduce_mod_char; decide⟩
  · exact ⟨c4,by reduce_mod_char; decide⟩
  · exact ⟨c7,by reduce_mod_char; decide⟩
  · exact ⟨c10,by reduce_mod_char; decide⟩
  · exact ⟨c13,by reduce_mod_char; decide⟩
  · exact ⟨c18,by reduce_mod_char; decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n%4=2) (he : n.factorization 11%4=2) (no13 : ¬13∣n) :
    ∀ l ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181} : Finset ℕ), ¬ l ∣ n.factorization 11/2 := by
  intro l lmem dv
  have h5 := seed5 hn ha
  have zm := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,
    (dvd_pow_self 11 (by decide : 2≠0)).trans ((hs 11).mpr rfl).2.2,hn.2.ne'⟩
  obtain ⟨c,cc⟩ := dv
  have ou : Odd (n.factorization 11/2) := Nat.odd_iff.mpr (by omega)
  have oddc : Odd c := (Nat.odd_mul.mp (cc ▸ ou)).2
  obtain ⟨t,ht⟩ := oddc
  have ueq : n.factorization 11=2*l*(2*t+1) := by
    have e2 : n.factorization 11=2*(n.factorization 11/2) := by omega
    calc
      _ = 2*(n.factorization 11/2) := e2
      _ = _ := by rw [cc,ht];ring
  have seed {m : ℕ} (hc : m.Coprime 2) (hd : m ∣ 1+11^(2*l)) : m∣n := by
    apply factor_dvd hn zm hc (hd.trans ?_)
    rw [ueq,pow_mul 11 (2*l) (2*t+1)]
    simpa only [one_pow,Nat.add_comm] using
      (show Odd (2*t+1) from ⟨t,rfl⟩).nat_add_dvd_pow_add_pow (11^(2*l)) 1
  have elim {m : ℕ} (hr : m%3=2) (hc : m.Coprime 2)
      (hf : ¬2∣m ∧ ¬5∣m ∧ ¬11∣m) (hd : m∣1+11^(2*l)) : False :=
    bad hn hs h5 (seed hc hd) hr hf
  have follow {q m : ℕ} (qp : q.Prime) (hd : q∣n) (h2 : q≠2) (hz : q≠11) (hc : m.Coprime 2)
      (hm : m∣1+q) : m∣n := next hn hs qp hd h2 hz hc hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at lmem
  rcases lmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no13 (seed (m:=13) (by decide) (by decide))
  · have h0 := seed (m:=212601841) (by decide) (by decide +kernel)
    have h1 := follow (m:=29) prime212601841 h0 (by decide) (by decide) (by decide) (by decide)
    exact bad hn hs h5 h1 (by decide) (by decide)
  · exact elim (m:=29) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h0 := seed (m:=251857) (by decide) (by decide +kernel)
    have h1 := follow (m:=125929) (by norm_num1) h0 (by decide) (by decide) (by decide) (by decide)
    have h2 := follow (m:=257) (by norm_num1) h1 (by decide) (by decide) (by decide) (by decide)
    exact bad hn hs h5 h2 (by decide) (by decide)
  · have h0 := seed (m:=9768997162071483134919121) (by decide) (by decide +kernel)
    have h1 := follow (m:=929) prime9768997162071483134919121 h0 (by decide) (by decide) (by decide) (by decide)
    exact bad hn hs h5 h1 (by decide) (by decide)
  · exact elim (m:=137) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h0 := seed (m:=1990415149) (by decide) (by decide +kernel)
    have h1 := follow (m:=59) prime1990415149 h0 (by decide) (by decide) (by decide) (by decide)
    exact bad hn hs h5 h1 (by decide) (by decide)
  · have h0 := seed (m:=201757) (by decide) (by decide +kernel)
    have h1 := follow (m:=281) (by norm_num1) h0 (by decide) (by decide) (by decide) (by decide)
    exact bad hn hs h5 h1 (by decide) (by decide)
  · exact elim (m:=32637413) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=4311672901046383796549) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=149) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=2789) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=173) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=6678701) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=410982353) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=1291321673) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=19042493) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=47271776033) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=6896695512898403271082223952161993974407591311981) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=293) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=2325820989287069) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=4331273) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h0 := seed (m:=46993) (by decide) (by decide +kernel)
    have h1 := follow (m:=23497) (by norm_num1) h0 (by decide) (by decide) (by decide) (by decide)
    have h2 := follow (m:=379) (by norm_num1) h1 (by decide) (by decide) (by decide) (by decide)
    have h3 := follow (m:=19) (by norm_num1) h2 (by decide) (by decide) (by decide) (by decide)
    exact collide (r:=5) hn hs (by norm_num) (by decide) h2 h3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h0 := seed (m:=87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) (by decide +kernel) (by decide +kernel)
    have h1 := follow (m:=1993) c19 h0 (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := follow (m:=997) (by norm_num1) h1 (by decide) (by decide) (by decide) (by decide)
    have h3 := follow (m:=499) (by norm_num1) h2 (by decide) (by decide) (by decide) (by decide)
    have sq := follow (m:=25) (by norm_num1) h3 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (5:ℕ)≠11) ((hs 5).mp ⟨by decide,by decide,sq⟩)
  · have h0 := seed (m:=3637) (by decide) (by decide +kernel)
    have h1 := follow (m:=17) (by norm_num1) h0 (by decide) (by decide) (by decide) (by decide)
    exact bad hn hs h5 h1 (by decide) (by decide)
  · exact elim (m:=1820248831453728903079155734889112351429153639197869) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=167682147711592821398735713993001367086093) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=90833189) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=3617) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=6801057801220881625524316916777) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=1049) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=2741) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=557) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=1548061322853195517772393593617998945703095550209105196003982729407280999332562311132966982788080931334204935403494788957) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=611699189) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=60917) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=16301) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=14235995907758631892531697715944750931872259404844380963512850552189) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=3461) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=1433) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact elim (m:=2897) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem prime_factor_large {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n%4=2) (he : n.factorization 11%4=2) (no13 : ¬13∣n) :
    ∀ l, l.Prime → l∣n.factorization 11/2 → 191≤l := by
  intro l lp ld
  by_contra! small
  have oddU : Odd (n.factorization 11/2) := Nat.odd_iff.mpr (by omega)
  have l2 : l≠2 := fun e => (Nat.not_even_iff_odd.mpr oddU) (even_iff_two_dvd.mpr (e ▸ ld))
  have tab : ∀ k : Fin 191, k.val.Prime → k.val≠2 → k.val∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181} : Finset ℕ) := by decide +kernel
  exact sieve hn hs ha he no13 l (tab ⟨l,small⟩ lp l2) ld

private theorem plus {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) :
    ((cyclotomic (2*d) ℤ).eval (p:ℤ)).natAbs ∣ p^d+1 := by
  have sub : d ∈ (2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have E := Polynomial.eval_dvd (x:=(p:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ sub)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at E
  have nz : (p:ℤ)^d-1≠0 := by
    have h := one_lt_pow₀ (by exact_mod_cast (show 1<p by omega) : 1<(p:ℤ)) hd.ne'
    omega
  rw [show (p:ℤ)^(2*d)-1 = ((p:ℤ)^d-1)*((p:ℤ)^d+1) by rw [mul_comm 2 d,pow_mul];ring] at E
  have h := Int.natAbs_dvd_natAbs.mpr ((mul_dvd_mul_iff_left nz).mp E)
  rw [show (p:ℤ)^d+1 = ((p^d+1:ℕ):ℤ) by push_cast; rfl,Int.natAbs_natCast] at h
  exact h

private theorem primitive_layer {n l j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (he : n.factorization 11%4=2) (ha : padicValNat 2 n%4=2) (lp : l.Prime) (ll : 191 ≤ l) (hj : 0 < j)
    (hd : l^j ∣ n.factorization 11/2) :
    ∃ q, q.Prime ∧ q∣n ∧ q∣11^n.factorization 11+1 ∧
      orderOf (11 : ZMod q)=4*l^j ∧ 12*l^j∣q-1 := by
  let d := 2*l^j
  have jd : 0<d := by dsimp [d]; positivity
  let v := ((cyclotomic (2*d) ℤ).eval (11:ℤ)).natAbs
  have vgt : 1<v := (by decide : 1≤11-1).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*d) (by decide : (11:ℕ)≠1))
  let q := v.minFac
  have qp : Fact q.Prime := ⟨Nat.minFac_prime vgt.ne'⟩
  have rq : IsRoot (cyclotomic (2*d) (ZMod q)) (11 : ZMod q) := by
    have cast : ((11 : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) 11) := by simp
    rw [IsRoot.def,← map_cyclotomic_int (2*d) (ZMod q),eval_map,
      ← show ((11:ℤ):ZMod q)=11 by norm_num,cast,eval₂_hom,Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact mod_cast Nat.minFac_dvd v
  have nottwo : ¬ 2∣q := by
    intro two
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two qp.out).mp two
    have np : ∀ {s : ℕ}, s.Prime → ∀ b : ℕ, s^b ≠ 2*d := by
      intro s sp b eq
      have dv : 2∣s := Nat.prime_two.dvd_of_dvd_pow (eq ▸ dvd_mul_right ..)
      obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two sp).mp dv
      have ld : l∣2*d := (dvd_pow_self l hj.ne').trans ((dvd_mul_left (l^j) 2).trans (dvd_mul_left d 2))
      have same := (Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow (eq ▸ ld))
      omega
    have rr : IsRoot (cyclotomic (2*d) (ZMod 2)) (11 : ZMod 2) := Eq.mp
      (congrArg (fun t => IsRoot (cyclotomic (2*d) (ZMod t)) (11 : ZMod t)) e.symm) rq
    rw [IsRoot.def,show (11:ZMod 2)=1 by decide, eval_one_cyclotomic_not_prime_pow np] at rr
    exact one_ne_zero rr
  have qd : q∣11^d+1 := (Nat.minFac_dvd v).trans (plus (by decide) jd)
  have notd : ¬q∣2*d := by
    intro imp
    have q2 : ¬q∣2 := fun h => nottwo (((Nat.prime_dvd_prime_iff_eq qp.out Nat.prime_two).mp h) ▸ dvd_refl _)
    have div : q∣l^j := (qp.out.dvd_mul.mp ((qp.out.dvd_mul.mp imp).resolve_left q2)).resolve_left q2
    have same := (Nat.prime_dvd_prime_iff_eq qp.out lp).mp (qp.out.dvd_of_dvd_pow div)
    have ddiv : l∣11^(2*l^j)+1 := by
      change q∣11^(2*l^j)+1 at qd
      exact Eq.mp (congrArg (fun t => t∣11^(2*l^j)+1) same) qd
    have : Fact l.Prime := ⟨lp⟩
    have hz : (11:ZMod l)^(2*l^j)+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr ddiv
    rw [pow_mul,ZMod.pow_card_pow] at hz
    have tiny : l∣122 := (ZMod.natCast_eq_zero_iff _ _).mp (by convert hz using 1; norm_num)
    have := Nat.le_of_dvd (by decide : 0<122) tiny
    omega
  have : NeZero ((2*d : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) notd
  have eq := (isRoot_cyclotomic_iff.mp rq).eq_orderOf
  have cop := (coprime_of_root_cyclotomic (by omega : 0<2*d) rq).symm
  have nonzero : (11 : ZMod q)≠0 := by
    have h := (qp.out.coprime_iff_not_dvd.mp cop)
    exact_mod_cast mt (CharP.cast_eq_zero_iff (ZMod q) q 11).mp h
  obtain ⟨u,hu⟩ := hd
  have hou : Odd (n.factorization 11/2) := Nat.odd_iff.mpr (by omega)
  rw [hu] at hou
  have ou := (Nat.odd_mul.mp hou).2
  have ee : n.factorization 11=d*u := by dsimp [d]; rw [Nat.mul_assoc, ←hu]; omega
  have qe : q ∣ 11^n.factorization 11+1 := by
    apply qd.trans
    rw [ee,pow_mul (11:ℕ) d u]
    simpa using ou.nat_add_dvd_pow_add_pow ((11:ℕ)^d) 1
  have h11 := ((hs 11).mpr rfl).2.2
  have qn : q∣n := factor_dvd hn
    (Nat.mem_primeFactors.mpr ⟨by decide, (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans h11, hn.2.ne'⟩)
    ((Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp (fun h => nottwo (even_iff_two_dvd.mp h)))).symm)
    (by simpa [Nat.add_comm] using qe)
  have coef : 2*d=4*l^j := by dsimp [d]; omega
  have ord : 4*l^j∣q-1 := coef ▸ eq ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  have lpow : l ≤ l^j := by simpa using (Nat.pow_le_pow_right (by omega : 0<l) hj)
  have qbig := Nat.le_of_dvd (by have := qp.out.two_le; omega : 0<q-1) ord
  have no3 : q%3≠0 := fun z => (by omega : q≠3)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qp.out).mp (Nat.dvd_iff_mod_eq_zero.mpr z)).symm
  have h3 : q%3 ≠ 2 := charge hn hs (seed5 hn ha) qp.out qn (by omega) (by omega) (by omega)
  have cop3 : Nat.Coprime 3 (4*l^j) :=
    (show Nat.Coprime 3 4 by decide).mul_right (((Nat.coprime_primes (by decide : Nat.Prime 3) lp).mpr (by omega)).pow_right _)
  have combined := cop3.mul_dvd_of_dvd_of_dvd (by omega : 3∣q-1) ord
  exact ⟨q,qp.out,qn,qe,eq.symm.trans coef,by simpa [←Nat.mul_assoc] using combined⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hs h6 he he12 ha ha20 ha28 h7 no13
  let u := n.factorization 11/2
  have ud : 1<u := by dsimp [u]; omega
  have large := prime_factor_large hn hs ha he no13
  have all_layers : ∀ l j, l.Prime → 0<j → l^j∣u → ∃ q, q.Prime ∧ q∣n ∧
      q∣11^n.factorization 11+1 ∧ orderOf (11 : ZMod q)=4*l^j ∧ 12*l^j∣q-1 := by
    intro l j hp hj dv
    exact primitive_layer hn hs he ha hp (large l hp ((dvd_pow_self l hj.ne').trans dv)) hj dv
  by_cases pu : u.Prime
  · have seed := all_layers u 1 pu (by decide) (by simp)
    exact (hA n hn hs he he12 ha ha20 ha28 h7 no13 pu (large u pu (dvd_refl _))
      (by simpa using seed)).trans (le_max_left ..)
  · let l := u.minFac
    have lp : l.Prime := Nat.minFac_prime ud.ne'
    have ld : l∣u := Nat.minFac_dvd u
    have ll := large l lp ld
    obtain ⟨m,hm⟩ := ld
    have mlow : l ≤ m := by
      have h := Nat.minFac_le_div (by omega : 0<u) pu
      change l≤u/l at h
      rwa [hm, Nat.mul_div_cancel_left m lp.pos] at h
    have ub : 191*191 ≤ u := hm ▸ Nat.mul_le_mul ll (ll.trans mlow)
    have e2 : 72962≤n.factorization 11 := by dsimp [u] at ub;omega
    apply (le_max_right A B).trans' (hB n hn hs he he12 ha ha20 ha28 h7 no13 pu e2 large all_layers ?_)
    let r := m.minFac
    have rp : r.Prime := Nat.minFac_prime (by omega : m≠1)
    have rd : r∣m := Nat.minFac_dvd m
    have rdiv : r∣u := hm ▸ rd.trans (dvd_mul_left ..)
    have first := all_layers l 1 lp (by decide) (by simpa using (hm ▸ dvd_mul_right l m : l∣u))
    obtain ⟨q,pq,qn,qe,qo,qb⟩ := first
    simp only [pow_one] at qo qb
    have qbig := Nat.le_of_dvd (by have := pq.two_le; omega : 0<q-1) qb
    have second : ∃ d, 191≤d ∧ l≠d ∧ ∃ s, s.Prime ∧ s∣n ∧ s∣11^n.factorization 11+1 ∧
        orderOf (11 : ZMod s)=4*d ∧ 12*d∣s-1 := by
      by_cases same : r=l
      · have square : l^2∣u := by
          rw [hm,pow_two]
          exact Nat.mul_dvd_mul_left l (same ▸ rd)
        refine ⟨l^2,by nlinarith,by nlinarith,all_layers l 2 lp (by decide) square⟩
      · refine ⟨r,large r rp rdiv,Ne.symm same,?_⟩
        simpa using all_layers r 1 rp (by decide) (by simpa using rdiv)
    obtain ⟨d,dlo,ne,s,ps,sn,se,so,sb⟩ := second
    have sbig := Nat.le_of_dvd (by have := ps.two_le; omega : 0<s-1) sb
    have orders : orderOf (11 : ZMod q)≠orderOf (11 : ZMod s) := by omega
    exact ⟨q,s,fun c => orders (c ▸ rfl),pq,ps,qn,sn,qe,se,by omega,by omega,orders⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R2_H2_R1
