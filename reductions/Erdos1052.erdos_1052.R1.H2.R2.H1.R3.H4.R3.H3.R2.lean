import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Write the odd binary exponent as its 3-free part times a power of 3.
At every tripling above the first possible exponent 1, the quotient
(x²−x+1)/3 is 3 modulo 8 and coprime to x+1. It forces a new prime
19 modulo 24 of odd valuation in the full seed. If its exponent in n
is even, another odd prime of odd exponent supplies it to odd valuation
and is a quadratic nonresidue there. This separates the 3-free part
and two families of marked seed primes. The full uniform bound is open.

The odd-seed residue and squarefree-index prime extraction are from
@aroth01 and @witeg4 (23a388dcbb). @drdedge's cubic_block_count
(3b18bad765) uses tripling to count prime factors with multiplicity in
an outside factor. The exact orders and odd valuations used here are
inside the binary seed. The parent is @DPS0340's #50016. The unitary
divisor product is due to @adammcarter. Sibling #63830 instead splits
by the parity of the exponent of the single prime 3. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R2
open Finset
open scoped Classical

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    ordCompl[3] (padicValNat 2 n) ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    ((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%24=19 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧ Odd (n.factorization q))).card≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
        (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ordCompl[2] (1 + p)) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) →
    ((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%24=19 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧ Even (n.factorization q) ∧
      ∃p∈n.primeFactors.erase 2, p≠q ∧ Odd (n.factorization p) ∧
        Odd ((p^n.factorization p+1).factorization q) ∧ ¬IsSquare (p:ZMod q))).card≤A

theorem core_facts {x : ℕ} (hx : x%3=2) (eight : x%8=0) :
    3*((x*(x-1)+1)/3)=x*(x-1)+1 ∧ ((x*(x-1)+1)/3)%3=1 ∧ ((x*(x-1)+1)/3)%8=3 ∧
    (x+1)*(3*((x*(x-1)+1)/3))=x^3+1 := by
  let t := x/3
  have xt : x=3*t+2 := by dsimp [t];omega
  have b : x*(x-1)+1 = 3*(3*(t*(t+1))+1) := by
    rw [xt,show 3*t+2-1=3*t+1 by omega];ring
  have c : ((x*(x-1)+1)/3)=3*(t*(t+1))+1 := by simp [b]
  have factor : 3*((x*(x-1)+1)/3)=x*(x-1)+1 := by rw [c,b]
  refine ⟨factor,by rw [c];omega,?_,?_⟩
  · have mod : (x*(x-1)+1)%8=1 := by simp [Nat.add_mod,Nat.mul_mod,eight]
    rw [←factor] at mod
    omega
  · rw [factor,xt,show 3*t+2-1=3*t+1 by omega];ring

theorem extract {D : ℕ} (hD : D%8=3)
    (classes : ∀q∈D.primeFactors, q%8=1 ∨ q%8=3) :
    ∃q∈D.primeFactors, q%8=3 ∧ Odd (D.factorization q) := by
  by_contra! no
  have dz : D≠0 := by omega
  have cast {q j : ℕ} (m : q%8=j) (j8 : j<8) : (q:ZMod 8)=(j:ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by simpa [Nat.ModEq,Nat.mod_eq_of_lt j8] using m)
  have each (q : ℕ) (hq : q∈D.primeFactors) : (q:ZMod 8)^D.factorization q=1 := by
    rcases classes q hq with o|t
    · rw [show (q:ZMod 8)=1 from cast o (by decide),one_pow]
    · obtain ⟨e,he⟩ := Nat.not_odd_iff_even.mp (no q hq t)
      rw [show (q:ZMod 8)=3 from cast t (by decide),he,←two_mul,pow_mul]
      simp [show (3:ZMod 8)^2=1 by decide]
  have prod : (∏q∈D.primeFactors, (q:ZMod 8)^D.factorization q)=1 := prod_eq_one each
  have eq := congrArg (fun s : ℕ => (s:ZMod 8)) (Nat.prod_primeFactors_pow_factorization dz)
  push_cast at eq
  have bad := (prod.symm.trans eq.symm).trans (cast hD (by decide))
  exact (by decide : (1:ZMod 8)≠3) bad

theorem fresh {x q : ℕ} (hx : x%3=2) (eight : x%8=0) (pq : q.Prime)
    (d : q∣((x*(x-1)+1)/3)) : ¬ q∣x+1 := by
  obtain ⟨hb,mod,_,_⟩ := core_facts hx eight
  have q3 : q≠3 := by rintro rfl;have h := Nat.mod_eq_zero_of_dvd d;omega
  intro old
  have eq : (x+1)*(x-2)+3 = x*(x-1)+1 := by
    have rep : x=(x-2)+2 := by omega
    generalize h : x-2 = t at *
    rw [rep,show t+2-1=t+1 by omega];ring
  have dsum : q∣(x+1)*(x-2)+3 := eq ▸ hb ▸ dvd_mul_of_dvd_right d 3
  have d3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left old (x-2))).mpr dsum
  exact q3 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp d3)

theorem class_three {x q : ℕ} (hx : x%3=2) (eight : x%8=0) (pq : q.Prime)
    (d : q∣((x*(x-1)+1)/3)) : q%3=1 := by
  let : Fact q.Prime := ⟨pq⟩
  have f := (core_facts hx eight).2.2.2
  have dd : q∣x^3+1 := f ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d 3) (x+1)
  have eq : (x:ZMod q)^3 + 1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr dd
  have no := fresh hx eight pq d
  have ne : -(x:ZMod q)≠1 := fun h => no ((ZMod.natCast_eq_zero_iff (x+1) q).mp (by push_cast; linear_combination -h))
  have cube : (-(x:ZMod q))^3=1 := by linear_combination -eq
  have nz : -(x:ZMod q)≠0 := by intro z;rw [z] at cube;norm_num at cube
  have ord : orderOf (-(x:ZMod q)) = 3 := orderOf_eq_prime cube ne
  have h := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at h
  have := pq.two_le
  omega

theorem binary_residue {m : ℕ} (odd : Odd m) (large : 3 ≤ m) (j : ℕ) :
    (2^(m*3^j))%3=2 ∧ (2^(m*3^j))%8=0 := by
  have expodd := odd.mul ((by decide : Odd 3).pow : Odd (3^j))
  have nl : 3 ≤ m*3^j := by
    have pos : 0<3^j := by positivity
    exact large.trans (Nat.le_mul_of_pos_right _ pos)
  constructor
  · obtain ⟨u,eq⟩ := expodd
    have hz : ((2:ZMod 3)^(m*3^j))=2 := by
      rw [eq,pow_add,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,pow_one,one_mul]
    have zmod : (((2^(m*3^j)):ℕ):ZMod 3)=(2:ℕ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
    exact (ZMod.natCast_eq_natCast_iff _ _ 3).mp zmod
  · have d := (pow_dvd_pow (2:ℕ) nl)
    exact Nat.mod_eq_zero_of_dvd d

theorem binary_succ (m j : ℕ) : (2^(m*3^(j+1)))=((2^(m*3^j)))^3 := by
  simp only [pow_succ,mul_assoc,pow_mul]

theorem level_order {m j q : ℕ} (odd : Odd m) (large : 3 ≤ m) (pq : q.Prime)
    (d : q∣(((2^(m*3^j))*((2^(m*3^j))-1)+1)/3)) : orderOf (-(2:ZMod q)^m)=3^(j+1) := by
  let : Fact q.Prime := ⟨pq⟩
  let x := (2^(m*3^j))
  obtain ⟨h3,h8⟩ := binary_residue odd large j
  have f := (core_facts h3 h8).2.2.2
  have dv : q∣x^3+1 := f ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d 3) (x+1)
  have eq : (x:ZMod q)^3+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr dv
  have ne : -(x:ZMod q)≠1 := fun h => fresh h3 h8 pq d
    ((ZMod.natCast_eq_zero_iff (x+1) q).mp (by push_cast; linear_combination -h))
  have cube : (-(x:ZMod q))^3=1 := by linear_combination -eq
  have flip : (-(2:ZMod q)^m)^(3^j)=-(x:ZMod q) := by
    rw [((by decide : Odd 3).pow : Odd (3^j)).neg_pow]
    simp [x,pow_mul]
  apply orderOf_eq_prime_pow
  · rwa [flip]
  · rw [pow_succ,pow_mul,flip,cube]

theorem valuation_at {a b c q : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (na : ¬q∣a) (nb : ¬q∣b) : (a*(b*c)).factorization q=c.factorization q := by
  simp only [Nat.factorization_mul ha.ne' (Nat.mul_pos hb hc).ne',Nat.factorization_mul hb.ne' hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd na,Nat.factorization_eq_zero_of_not_dvd nb,zero_add]

theorem many {m : ℕ} (odd : Odd m) (large : 3 ≤ m) (k : ℕ)
    (classes : ∀q∈((2^(m*3^k))+1).primeFactors, q%8=1 ∨ q%8=3) :
    ∃ W : Finset ℕ, W.card=k ∧ (∀j<k, ∃q∈W, orderOf (-(2:ZMod q)^m)=3^(j+1)) ∧
      ∀q∈W, q∈((2^(m*3^k))+1).primeFactors ∧ q%24=19 ∧ Odd (((2^(m*3^k))+1).factorization q) := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ k ih =>
    let x := (2^(m*3^k))
    have ⟨h3,h8⟩ := binary_residue odd large k
    have ⟨_,c3,c8,prod⟩ := core_facts h3 h8
    change (x+1)*(3*((x*(x-1)+1)/3))=x^3+1 at prod
    change ((x*(x-1)+1)/3)%3=1 at c3
    change ((x*(x-1)+1)/3)%8=3 at c8
    have xpos : 0<((x*(x-1)+1)/3) := by omega
    have mult : (2^(m*3^(k+1)))+1=(x+1)*(3*((x*(x-1)+1)/3)) := by rw [binary_succ];exact prod.symm
    have old : x+1∣(2^(m*3^(k+1)))+1 := mult ▸ dvd_mul_right _ _
    have nc : ((x*(x-1)+1)/3)∣(2^(m*3^(k+1)))+1 := mult ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have z := Nat.succ_ne_zero ((2^(m*3^(k+1))))
    have oldSub := Nat.primeFactors_mono old z
    have ns := Nat.primeFactors_mono nc z
    obtain ⟨W, size, ranks, previous⟩ := ih (fun q hq => classes q (oldSub hq))
    obtain ⟨q,hq,qt,qe⟩ := extract c8 (fun q hq => classes q (ns hq))
    have pq := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have qnew := fresh h3 h8 pq qd
    have q1 := class_three h3 h8 pq qd
    have q3 : ¬q∣3 := fun dv => by
      have := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp dv
      omega
    have notW : q∉W := fun h => qnew (Nat.dvd_of_mem_primeFactors (previous q h).1)
    refine ⟨insert q W,by rw [card_insert_of_notMem notW,size],?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (by omega : j≤k) with lt|rfl
      · obtain ⟨r,hr,eq⟩ := ranks j lt
        exact ⟨r,mem_insert_of_mem hr,eq⟩
      · exact ⟨q,mem_insert_self ..,level_order odd large pq qd⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · refine ⟨ns hq,by omega,?_⟩
      rw [mult,valuation_at (Nat.succ_pos x) (by decide) xpos qnew q3];exact qe
    · obtain ⟨rp,rclass,ro⟩ := previous r hr
      refine ⟨oldSub rp,rclass,?_⟩
      have pr := Nat.prime_of_mem_primeFactors rp
      have nd : ¬r∣((x*(x-1)+1)/3) := fun d => fresh h3 h8 pr d (Nat.dvd_of_mem_primeFactors rp)
      have nr : ¬r∣3 := fun d => by
        have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp d
        omega
      rw [mult,mul_comm (x+1),mul_assoc,valuation_at (by decide) xpos (Nat.succ_pos x) nr nd]
      exact ro

theorem overall {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors) :
    (2^n.factorization 2+1)*(∏p∈(n.primeFactors.erase 2),(p^(n.factorization p)+1))=2*n := by
  obtain ⟨hp,hpdt⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hp.ne'] at hpdt
  calc _ = ∏p∈n.primeFactors,(p^(n.factorization p)+1) := mul_prod_erase _ _ two
       _ = 2*n := by simpa only [add_comm] using hpdt

theorem donation_parity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
    (pq : q.Prime) (q2 : q≠2) (seed : Odd ((2^n.factorization 2+1).factorization q)) :
    Even (n.factorization q) ↔ Odd ((n.primeFactors.erase 2).filter (fun p => Odd ((p^(n.factorization p)+1).factorization q))).card := by
  have eq := congrArg (fun v : ℕ => v.factorization q) (overall hn two)
  have nz : ∀p∈(n.primeFactors.erase 2), (p^(n.factorization p)+1)≠0 := fun _ _ => Nat.succ_ne_zero _
  have not2 : ¬q∣2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h)
  simp only [Nat.factorization_mul (Nat.succ_ne_zero _) (prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not2, zero_add,Nat.factorization_prod_apply nz] at eq
  rw [←odd_sum_iff_odd_card_odd,←eq,Nat.even_add]
  exact ⟨fun h => Nat.not_even_iff_odd.mp (fun e => (Nat.not_even_iff_odd.mpr seed) (h.mpr e)),
    fun h => iff_of_false (Nat.not_even_iff_odd.mpr seed) (Nat.not_even_iff_odd.mpr h)⟩

theorem donor_restriction {n q p : ℕ} (pq : q.Prime) (res : q%24=19)
    (hp : p∈((n.primeFactors.erase 2).filter (fun p => Odd ((p^(n.factorization p)+1).factorization q)))) : p≠q ∧ Odd (n.factorization p) ∧ ¬IsSquare (p:ZMod q) := by
  let : Fact q.Prime := ⟨pq⟩
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  obtain ⟨_,mem⟩ := mem_erase.mp mem
  have one := dv.pos
  have hd := (pq.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr one
  have pp := Nat.prime_of_mem_primeFactors mem
  have positive : 0<n.factorization p := pp.factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp mem).2.2 (Nat.dvd_of_mem_primeFactors mem)
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  change (((p^(n.factorization p)+1:ℕ):ZMod q))=0 at hcast
  push_cast at hcast
  have inv : (p:ZMod q)^n.factorization p = -1 := by linear_combination hcast
  have forbidden : ¬IsSquare (-1:ZMod q) := fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega)
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp [Nat.ne_of_gt positive] at hcast
  · apply Nat.not_even_iff_odd.mp
    rintro ⟨v,hv⟩
    apply forbidden
    exact ⟨(p:ZMod q)^v,by rw [←inv,hv,pow_add]⟩
  · intro hs
    exact forbidden (inv ▸ hs.pow _)

theorem marked_bound {n m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd m)
    (large : 3 ≤ m) (form : padicValNat 2 n=m*3^k)
    (classes : ∀q : ℕ, q.Prime → q∣2^padicValNat 2 n+1 → q%8=1 ∨ q%8=3) :
    k ≤ ((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%24=19 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧ Odd (n.factorization q))).card+((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%24=19 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧ Even (n.factorization q) ∧
      ∃p∈n.primeFactors.erase 2, p≠q ∧ Odd (n.factorization p) ∧
        Odd ((p^n.factorization p+1).factorization q) ∧ ¬IsSquare (p:ZMod q))).card := by
  classical
  let S := ((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%24=19 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧ Odd (n.factorization q)))
  let T := ((2^padicValNat 2 n+1).primeFactors.filter (fun q => q%24=19 ∧ Odd ((2^padicValNat 2 n+1).factorization q) ∧ Even (n.factorization q) ∧
      ∃p∈n.primeFactors.erase 2, p≠q ∧ Odd (n.factorization p) ∧
        Odd ((p^n.factorization p+1).factorization q) ∧ ¬IsSquare (p:ZMod q)))
  obtain ⟨W,size,_,facts⟩ := many odd large k (fun q mem =>
    classes q (Nat.prime_of_mem_primeFactors mem) (form ▸ Nat.dvd_of_mem_primeFactors mem))
  have apos : 0<n.factorization 2 := by rw [Nat.factorization_def _ Nat.prime_two,form];positivity
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr apos,hn.2.ne'⟩
  have cover : W ⊆ S∪T := by
    intro q hq
    obtain ⟨hq,mod,seed⟩ := facts q hq
    rw [←form] at hq seed
    have pq := Nat.prime_of_mem_primeFactors hq
    by_cases parity : Odd (n.factorization q)
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,mod,seed,parity⟩)
    · have even := Nat.not_odd_iff_even.mp parity
      have sf : Odd ((2^n.factorization 2+1).factorization q) := by
        simpa only [Nat.factorization_def n Nat.prime_two] using seed
      have d := (donation_parity hn two pq (by omega) sf).mp even
      obtain ⟨p,hp⟩ := card_pos.mp d.pos
      obtain ⟨ne,ep,ns⟩ := donor_restriction pq mod hp
      obtain ⟨row,valu⟩ := mem_filter.mp hp
      exact mem_union_right _ (mem_filter.mpr ⟨hq,mod,seed,even,p,row,ne,ep,valu,ns⟩)
  exact size ▸ (card_le_card cover).trans (card_union_le S T)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3.H3 := by
  intro ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨3^(C+D+1)*B,?_⟩
  intro n hn sq odd three cl prod sub count lb weight demand
  specialize hB n hn sq odd three cl prod sub count lb weight demand
  specialize hC n hn sq odd three cl prod sub count lb weight demand
  specialize hD n hn sq odd three cl prod sub count lb weight demand
  let a := padicValNat 2 n
  let u := ordCompl[3] a
  let v := a.factorization 3
  have split : 3^v*u=a := Nat.ordProj_mul_ordCompl_eq_self a 3
  have o : Odd a := odd
  rw [←split] at o
  have uodd : Odd u := (Nat.odd_mul.mp o).2
  have ub : u≤B := hB
  have ve : v≤C+D+1 := by
    cases hv : v with
    | zero => omega
    | succ k =>
      have mag : 3 ≤ 3*u := by have := uodd.pos;omega
      have form : a=(3*u)*3^k := by rw [←split,hv,pow_succ];ring
      have kbound := marked_bound hn (m:=3*u) ((by decide : Odd 3).mul uodd) mag form cl
      have ck := kbound.trans (Nat.add_le_add hC hD)
      omega
  change a≤_
  rw [←split]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ve) ub

theorem necessary (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3.H3) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨B,bound⟩ := h
  refine ⟨⟨B,?_⟩,⟨2^B+2,?_⟩,⟨2^B+2,?_⟩⟩ <;>
    intro n hn sq odd three cl prod sub count lb weight demand <;>
    specialize bound n hn sq odd three cl prod sub count lb weight demand
  · exact (Nat.ordCompl_le _ _).trans bound
  all_goals
    refine (card_le_card (filter_subset _ _)).trans ?_
    have subRange : (2^padicValNat 2 n+1).primeFactors ⊆ range (2^padicValNat 2 n+2) := by
      intro q hq
      have le := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mem_primeFactors hq)
      exact mem_range.mpr (by omega)
    have big := Nat.pow_le_pow_right (by decide : 0<2) bound
    simpa only [card_range] using (card_le_card subRange).trans (show (range (2^padicValNat 2 n+2)).card≤2^B+2 by rw [card_range];omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R3_H3_R2
