import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @davidiach

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3

namespace FermatSeed

theorem modThreeFactor (M : ℕ) (hM : M % 3 = 2) : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 3 = 2 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hp : M.Prime
    · exact ⟨M,hp,dvd_rfl,hM⟩
    obtain ⟨a, ha, ha2, haM⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨b, rfl⟩ := ha
    have hb : 1 < b := by nlinarith
    have hbM : b < a*b := by nlinarith
    have tab : ∀ x y : Fin 3, (x.val*y.val)%3=2 → x.val=2 ∨ y.val=2 := by decide
    have hres : (a%3 * (b%3))%3=2 := by rwa [← Nat.mul_mod]
    rcases tab ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ hres with e | e
    · obtain ⟨p,pr,hd,pm⟩ := ih a haM e
      exact ⟨p,pr,hd.trans (dvd_mul_right _ _),pm⟩
    · obtain ⟨p,pr,hd,pm⟩ := ih b hbM e
      exact ⟨p,pr,hd.trans (dvd_mul_left _ _),pm⟩

/-- An inert prime occurring once in a cofactor that is one modulo three
has a different inert prime companion. -/
theorem companion {M p : ℕ} (hm : M%3=1) (pm : p%3=2) (hp : p∣M) (once : ¬p^2∣M) :
    ∃ q : ℕ, q.Prime ∧ q∣M ∧ q%3=2 ∧ q≠p := by
  obtain ⟨v,rfl⟩ := hp
  have mod := Nat.mul_mod p v 3
  rw [pm] at mod
  have v2 : v%3 = 2 := by omega
  obtain ⟨q,pr,hd,qm⟩ := modThreeFactor v v2
  refine ⟨q,pr,hd.trans (dvd_mul_left _ _),qm,?_⟩
  rintro rfl
  exact once (by simpa [pow_two] using Nat.mul_dvd_mul_left q hd)

/-- If C is the sole prime that is two modulo three in B^u+1, then an
extra factor C in the index u would force another such prime. -/
theorem cofactorToFirstPower {B C u : ℕ} (primeC : C.Prime) (oddC : Odd C)
    (c3 : C%3=2) (b3 : B%3=1) (cd : C∣B+1) (single : ¬C^2∣B+1)
    (oddU : Odd u) (only : ∀ q : ℕ, q.Prime → q∣B^u+1 → q%3=2 → q=C) :
    ¬C∣u ∧ ¬C^2∣B^u+1 := by
  haveI : Fact C.Prime := ⟨primeC⟩
  have cx : ¬C∣B := fun h => primeC.not_dvd_one (by simpa using Nat.dvd_sub cd h)
  have lte {v : ℕ} (ov : Odd v) : padicValNat C (B^v+1) = padicValNat C (B+1) + padicValNat C v := by
    simpa only [one_pow] using padicValNat.pow_add_pow (x:=B) (y:=1) oddC cd cx ov
  have no : ¬C∣u := by
    rintro ⟨v,rfl⟩
    have vo := (Nat.odd_mul.mp oddU).2
    have base : B+1 ∣ B^C+1 := by simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow (x:=B) (y:=1) oddC)
    obtain ⟨M,hM⟩ := base
    have mpos : M ≠ 0 := by intro e; rw [e,mul_zero] at hM; omega
    have val := lte oddC
    rw [hM,padicValNat.mul (by omega) mpos,padicValNat.self primeC.one_lt] at val
    have mval : padicValNat C M = 1 := Nat.add_left_cancel val
    have cm : C∣M := by
      have h := (padicValNat_dvd_iff_le (p:=C) (n:=1) mpos).mpr mval.ge
      simpa using h
    have once : ¬C^2∣M := by
      intro hd
      have h := (padicValNat_dvd_iff_le mpos).mp hd
      omega
    have bm : (B^C+1)%3=2 := by
      have e := (Nat.ModEq.pow C (show B ≡ 1 [MOD 3] from b3)).add_right 1
      change B^C+1 ≡ 1+1 [MOD 3]
      simpa only [one_pow] using e
    have fac : ((B+1)%3 * (M%3))%3=2 := by rw [← Nat.mul_mod,← hM]; exact bm
    have bv : (B+1)%3=2 := by omega
    rw [bv] at fac
    have mov : M%3=1 := by omega
    obtain ⟨q,pq,qd,qm,nq⟩ := companion mov c3 cm once
    have lift : B^C+1 ∣ B^(C*v)+1 := by
      simpa only [← pow_mul,one_pow] using (Odd.nat_add_dvd_pow_add_pow (x:=B^C) (y:=1) vo)
    have md : M ∣ B^C+1 := hM ▸ dvd_mul_left M _
    exact nq (only q pq (qd.trans (md.trans lift)) qm)
  refine ⟨no,?_⟩
  intro hd
  have hv : padicValNat C (B^u+1) = padicValNat C (B+1) := by
    rw [lte oddU,padicValNat.eq_zero_of_not_dvd no,add_zero]
  exact single ((padicValNat_dvd_iff_le (by omega)).mpr (hv ▸ (padicValNat_dvd_iff_le (by omega)).mp hd))

end FermatSeed

namespace FermatFour

theorem rootData {u p : ℕ} (hu : Odd u) (pr : p.Prime) (big : 2<p)
    (root : p∣2^(16*u)+1) :
    ∃ d : ℕ, 0<d ∧ Odd d ∧ d∣u ∧ orderOf (2 : ZMod p)=32*d ∧ p∣2^(16*d)+1 := by
  have : Fact p.Prime := ⟨pr⟩
  let x : ZMod p := 2
  have neg : x^(16*u)=-1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr root
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have n1 : (-1 : ZMod p) ≠ 1 := by
    intro e
    have two : (2:ZMod p)=0 := by linear_combination -e
    have pd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast two)
    exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by decide) pd)
  have xper : x^(32*u)=1 := by
    rw [show 32*u=16*u*2 by ring,pow_mul,neg]; norm_num
  let t := orderOf x
  have td : t∣32*u := orderOf_dvd_of_pow_eq_one xper
  obtain ⟨v,hv⟩ := td
  have vo : Odd v := by
    by_contra notOdd
    obtain ⟨w,hw⟩ := Nat.not_odd_iff_even.mp notOdd
    have split : 16*u=t*w := by rw [hw,Nat.mul_add] at hv; omega
    exact n1 (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp ⟨w,split⟩))
  have cop : Nat.Coprime 32 v := (Nat.prime_two.coprime_iff_not_dvd.mpr vo.not_two_dvd_nat).pow_left 5
  have dt : 32∣t := cop.dvd_of_dvd_mul_right (hv ▸ dvd_mul_right 32 u)
  obtain ⟨d,hd⟩ := dt
  have du : u=d*v := by rw [hd,Nat.mul_assoc] at hv; omega
  have od := (Nat.odd_mul.mp (du ▸ hu)).1
  have per : (x^(16*d))^2=1 := by
    rw [←pow_mul,show 16*d*2=32*d by ring,←hd]
    exact pow_orderOf_eq_one _
  have yneg : x^(16*d)=-1 := by
    obtain ⟨w,hw⟩ := vo
    have h : (x^(16*d))^v=-1 := by rw [←pow_mul,Nat.mul_assoc,←du]; exact neg
    rw [hw,pow_succ,pow_mul,per,one_pow,one_mul] at h
    exact h
  refine ⟨d,od.pos,od,⟨v,du⟩,hd,?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact eq_neg_iff_add_eq_zero.mp yneg

theorem liftLevel {B C d : ℕ} (pc : C.Prime) (oc : Odd C) (cd : C∣B+1)
    (b3 : B%3=1) (od : Odd d) :
    let Q := (B^d+1)/(B+1)
    B^d+1=(B+1)*Q ∧ Q%3=1 ∧ padicValNat C Q=padicValNat C d := by
  have : Fact C.Prime := ⟨pc⟩
  let Q := (B^d+1)/(B+1)
  have base : B+1∣B^d+1 := by simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow (x:=B) (y:=1) od)
  have e : B^d+1=(B+1)*Q := (Nat.mul_div_cancel' base).symm
  have bp : B+1≠0 := by omega
  have qp : Q≠0 := by intro z; rw [z,mul_zero] at e; omega
  have cx : ¬C∣B := fun h => pc.not_dvd_one (by simpa using Nat.dvd_sub cd h)
  have lte := padicValNat.pow_add_pow (x:=B) (y:=1) oc cd cx od
  simp only [one_pow] at lte
  rw [e,padicValNat.mul bp qp] at lte
  have bm : (B^d+1)%3=2 := by
    change B^d+1 ≡ 1+1 [MOD 3]
    simpa only [one_pow] using ((show B ≡ 1 [MOD 3] from b3).pow d).add_right 1
  have h : ((B+1)%3*(Q%3))%3=2 := by rw [←Nat.mul_mod,←e]; exact bm
  rw [show (B+1)%3=2 by omega] at h
  exact ⟨e,by omega,Nat.add_left_cancel lte⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem smallRegular : ∀ i : Fin 683, let p := 96*i.val+65
    2^(p-1) % (p^2) ≠ 1 % (p^2) := by
  intro i
  obtain ⟨k,hk⟩ := i
  dsimp only [Fin.val_mk]
  interval_cases k <;> decide +kernel

theorem wieferichLarge {p : ℕ} (period : 32∣p-1) (big : 2<p) (mod3 : p%3=2)
    (wieferich : 2^(p-1) ≡ 1 [MOD p^2]) : 65537<p := by
  by_contra! cap
  have shape : 96*(p/96)+65=p := by omega
  let i : Fin 683 := ⟨p/96,by omega⟩
  have eq : 96*i.val+65=p := shape
  have h := smallRegular i
  dsimp only at h
  rw [eq] at h
  exact h wieferich

theorem levelData {d : ℕ} (od : Odd d) :
    2^(16*d)+1=65537*((2^(16*d)+1)/65537) ∧ ((2^(16*d)+1)/65537)%3=1 ∧
    padicValNat 65537 (((2^(16*d)+1)/65537))=padicValNat 65537 d := by
  have h := liftLevel (B:=2^16) (C:=65537) (by norm_num) (by decide) (by decide) (by decide) od
  dsimp only at h
  rw [show (2:ℕ)^16+1=65537 by decide] at h
  simpa only [pow_mul] using h

theorem seedDvd {d u : ℕ} (ou : Odd u) (du : d∣u) : 2^(16*d)+1∣2^(16*u)+1 := by
  obtain ⟨v,rfl⟩ := du
  have ov := (Nat.odd_mul.mp ou).2
  simpa only [one_pow,←pow_mul,Nat.mul_assoc] using
    (Odd.nat_add_dvd_pow_add_pow (x:=(2:ℕ)^(16*d)) (y:=1) ov)

theorem periodInGroup {p : ℕ} (pr : p.Prime) (big : 2<p) : orderOf (2:ZMod p)∣p-1 := by
  have : Fact p.Prime := ⟨pr⟩
  apply ZMod.orderOf_dvd_card_sub_one
  intro e
  have pd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast e)
  exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by decide) pd)

theorem squareLift {p d : ℕ} (hd : p^2∣2^(16*d)+1) (per : 32*d∣p-1) :
    2^(p-1) ≡ 1 [MOD p^2] := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  have neg : (2:ZMod (p^2))^(16*d)=-1 := eq_neg_of_add_eq_zero_left z
  have h : (2:ZMod (p^2))^(32*d)=1 := by
    rw [show 32*d=16*d*2 by ring,pow_mul,neg]; norm_num
  obtain ⟨k,hk⟩ := per
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [hk,pow_mul,h,one_pow]

theorem factorFacts {x b q : ℕ} (fac : x+1=b*q) : q∣x+1 ∧ q≠0 := by
  refine ⟨fac ▸ dvd_mul_left _ _,?_⟩
  intro z
  rw [z,mul_zero] at fac
  exact Nat.succ_ne_zero _ fac

theorem periodAt {p d : ℕ} (pd : p∣2^(16*d)+1) : orderOf (2:ZMod p)∣32*d := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr pd
  push_cast at z
  have neg : (2:ZMod p)^(16*d)=-1 := eq_neg_of_add_eq_zero_left z
  apply orderOf_dvd_of_pow_eq_one
  rw [show 32*d=16*d*2 by ring,pow_mul,neg]; norm_num

set_option maxHeartbeats 1200000 in
/-- A sole additional inert prime which is ordinary to base two must first
occur at index 65537. -/
theorem ordinary {u p : ℕ} (ou : Odd u) (pr : p.Prime) (big : 2<p)
    (pm : p%3=2) (ne : p≠65537) (pd : p∣2^(16*u)+1)
    (only : ∀ q : ℕ, q.Prime → q∣2^(16*u)+1 → q%3=2 → q=65537 ∨ q=p)
    (reg : ¬2^(p-1) ≡ 1 [MOD p^2]) :
    65537∣u ∧ orderOf (2:ZMod p)=32*65537 ∧ p∣2^(16*65537)+1 := by
  have cf : Nat.Prime 65537 := by norm_num
  have : Fact (Nat.Prime 65537) := ⟨cf⟩
  obtain ⟨d,dp,od,du,t,pd0⟩ := rootData ou pr big pd
  have per := periodInGroup pr big
  rw [t] at per
  obtain ⟨fac,mod3,valD⟩ := levelData od
  have qsub := (factorFacts fac).1
  have pq : p∣((2^(16*d)+1)/65537) := by
    rw [fac] at pd0
    exact (pr.dvd_mul.mp pd0).resolve_left (fun divides => ne ((Nat.prime_dvd_prime_iff_eq pr cf).mp divides))
  have once : ¬p^2∣((2^(16*d)+1)/65537) := fun h => reg (squareLift (h.trans qsub) per)
  obtain ⟨q,qr,qd,qm,qn⟩ := FermatSeed.companion mod3 pm pq once
  have qc := (only q qr (qd.trans (qsub.trans (seedDvd ou du))) qm).resolve_right qn
  have cqd : 65537∣((2^(16*d)+1)/65537) := qc ▸ qd
  have nz := (factorFacts fac).2
  have valPos := (padicValNat_dvd_iff_le (p:=65537) (n:=1) nz).mp (by simpa using cqd)
  have cd : 65537∣d := by
    rw [valD] at valPos
    simpa using (padicValNat_dvd_iff_le (p:=65537) (n:=1) dp.ne').mpr valPos
  have cu := cd.trans du
  obtain ⟨facC,modC,valC⟩ := levelData (d:=65537) (by decide)
  obtain ⟨subC,nzC⟩ := factorFacts facC
  rw [padicValNat.self cf.one_lt] at valC
  have first : 65537∣((2^(16*65537)+1)/65537) := by
    simpa using (padicValNat_dvd_iff_le (p:=65537) (n:=1) nzC).mpr valC.ge
  have notTwice : ¬65537^2∣((2^(16*65537)+1)/65537) := fun h =>
    (by decide : ¬2≤1) (valC ▸ (padicValNat_dvd_iff_le nzC).mp h)
  obtain ⟨r,rr,rd,rm,rn⟩ := FermatSeed.companion modC (by decide : 65537%3=2) first notTwice
  have rp := (only r rr (rd.trans (subC.trans (seedDvd ou cu))) rm).resolve_left rn
  have pc : p∣2^(16*65537)+1 := rp ▸ rd.trans subC
  have td := periodAt pc
  rw [t] at td
  have dc : d∣65537 := (Nat.mul_dvd_mul_iff_left (by decide : 0<32)).mp td
  exact ⟨cu,(Nat.dvd_antisymm dc cd) ▸ t,pc⟩

open Finset OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

theorem square_from_two {n b c p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hc : c.Prime) (hbn : b ∣ n) (hcn : c ∣ n)
    (hbc : b ≠ c) (hp : Nat.Coprime (p^2) 2)
    (hd1 : p ∣ b ^ n.factorization b + 1)
    (hd2 : p ∣ c ^ n.factorization c + 1) : p^2 ∣ n := by
  have hbm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb,hbn,h.2.ne'⟩
  have hcm : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hc,hcn,h.2.ne'⟩
  let f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  have hpair : ({b,c} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hbm
    · exact hcm
  have hd : p^2 ∣ f b * f c := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (by simpa [f,add_comm] using hd1) (by simpa [f,add_comm] using hd2)
  have hsub := Finset.prod_dvd_prod_of_subset ({b,c} : Finset ℕ) n.primeFactors f hpair
  have heq : (∏ q ∈ ({b,c} : Finset ℕ), f q) = f b * f c := by
    rw [Finset.prod_insert (by simpa using hbc),Finset.prod_singleton]
  rw [heq] at hsub
  have hf : (∏ q ∈ n.primeFactors, f q) = 2*n := prod_eq_two_mul h
  rw [hf] at hsub
  exact hp.dvd_of_dvd_mul_left (hd.trans hsub)

theorem simpleOfNotSquare {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hp1 := (hp.pow_dvd_iff_le_factorization hn).mp (show p ^ 1 ∣ n by simpa using hd)
  have hp2 := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  omega

theorem oddSeed {a : ℕ} (ha : a%32=16) : Odd (2^a+1) := by
  have az : a≠0 := by omega
  have d := dvd_pow_self (2:ℕ) az
  exact Nat.odd_iff.mpr (by omega)

theorem threeFromResidue {p : ℕ} (pm : p%3=2) : 3∣p+1 := by omega

theorem repeatInert {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀ z ∈ S, 128≤z)
    (h5 : 5∣n) (rem : padicValNat 2 n%32=16) :
    ∀ p : ℕ, p.Prime → p∣2^padicValNat 2 n+1 → p%3=2 → p∈S := by
  let a := padicValNat 2 n
  let u := a/16
  have ar : a%32=16 := rem
  have au : a=16*u := by dsimp [u]; omega
  have bn : 2∣n := dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by omega)
  have seed : 2^a+1∣n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,bn,hn.2.ne'⟩)
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,Nat.factorization_def n Nat.prime_two] at h
    have cop := Nat.coprime_two_right.mpr (oddSeed ar)
    exact cop.dvd_of_dvd_mul_left (by simpa only [Nat.add_comm 1] using h)
  have noSmallSq {p : ℕ} (pr : p.Prime) (pn : p≠2) (low : p<128) : ¬p^2∣n :=
    fun d => (Nat.not_le_of_gt low) (floor p ((hs p).mpr ⟨pr,pn,d⟩))
  have three := noSmallSq (p:=3) (by decide) (by decide) (by decide)
  have e5 := simpleOfNotSquare hn.2.ne' (by decide : Nat.Prime 5) h5 (noSmallSq (by decide) (by decide) (by decide))
  have not5 : ¬5∣2^a+1 := by
    have h := (Nat.ModEq.pow u (by decide : 2^16 ≡ 1 [MOD 5])).add_right 1
    rw [au,pow_mul]
    exact fun d => (by decide : ¬5∣1+1) (by simpa only [one_pow] using (h.dvd_iff dvd_rfl).mp d)
  have not2 := (oddSeed ar).not_two_dvd_nat
  have inert {p : ℕ} (pr : p.Prime) (pd : p∣2^a+1) (pm : p%3=2) : p∈S := by
    have p2 : p≠2 := by rintro rfl; exact not2 pd
    have p5 : p≠5 := fun e => not5 (e ▸ pd)
    have pn := pd.trans seed
    refine (hs p).mpr ⟨pr,p2,?_⟩
    by_contra nsq
    have ep := simpleOfNotSquare hn.2.ne' pr pn nsq
    exact three (square_from_two hn pr (by decide : Nat.Prime 5) pn h5 p5
      (by decide : Nat.Coprime (3^2) 2) (by rw [ep,pow_one]; exact threeFromResidue pm) (by rw [e5]; decide))
  exact fun _ pr pd pm => inert pr pd pm

theorem outsideCore {p : ℕ} (mod3 : p%3=2) (mod64 : p%64=1) (ne : p≠65537) : p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> first | exact ne rfl | solve | norm_num at mod3 | norm_num at mod64

theorem seedResidue {u p : ℕ} (ou : Odd u) (pr : p.Prime) (big : 2<p) (pd : p∣2^(16*u)+1) :
    p%64=1 := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨d,_,_,_,order,_⟩ := rootData ou pr big pd
  have nz : (2:ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have per := ZMod.orderOf_dvd_card_sub_one nz
  rw [order] at per
  have pd32 : 32∣p-1 := (dvd_mul_right 32 d).trans per
  have h8 : p%8=1 := by omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inl h8)
  have b2 : b^2=(2:ZMod p) := by simpa [pow_two] using hb.symm
  have half : (b^u)^32=-1 := by
    calc (b^u)^32=(b^2)^(16*u) := by rw [←pow_mul,←pow_mul]; congr 1; ring
         _ = -1 := by rw [b2]; exact neg_one_of_dvd pd
  have full := orderOf_eq_prime_pow (p:=2) (n:=5) (x:=b^u)
    (by change (b^u)^32≠1; rw [half]; exact neg_one_ne_one big)
    (by change (b^u)^(32*2)=1; rw [pow_mul,half]; norm_num)
  have nz' : b^u≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at half
    exact one_ne_zero (neg_eq_zero.mp half.symm)
  obtain ⟨k,hk⟩ := full ▸ ZMod.orderOf_dvd_card_sub_one nz'
  omega

theorem otherRepeat {S : Finset ℕ} {p : ℕ} (pb : 65537<p) (pn : p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ))
    (thick : (5001:ℚ)/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    ∃ r ∈ S, r∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ∧ r≠p := by
  classical
  by_contra! exclusive
  have sub : S ⊆ insert p ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
    intro r h
    by_cases hc : r∈({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    · exact Finset.mem_insert_of_mem hc
    · exact Finset.mem_insert.mpr (Or.inl (exclusive r h hc))
  have inc := Finset.prod_le_prod_of_subset_of_one_le (f:=fun z : ℕ => 1+5/(z:ℚ)) sub
    (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_insert pn] at inc
  have hp : (65537:ℚ)≤p := by exact_mod_cast pb.le
  have div := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) (by norm_num : (0:ℚ)<65537) hp
  have c : (∏ z ∈ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (1+5/(z:ℚ))) ≤ (10001:ℚ)/10000 := by
    norm_num [Finset.prod_insert]
  have total := mul_le_mul (add_le_add_left div 1) c (by positivity) (by positivity)
  have done' := inc.trans (by simpa only [add_comm (5 / (_:ℚ)) 1] using total)
  exact (by norm_num : ¬ (5001:ℚ)/5000 < (1+5/65537)*(10001/10000)) (thick.trans_le done')

theorem clean {u : ℕ} (ou : Odd u)
    (only : ∀ p : ℕ, p.Prime → p∣2^(16*u)+1 → p%3=2 → p=65537) :
    ¬65537∣16*u ∧ ∀ p : ℕ, p.Prime → p∣((2^(16*u)+1)/65537) → p%3=1 := by
  have cf : Nat.Prime 65537 := by norm_num
  have h := FermatSeed.cofactorToFirstPower (B:=2^16) cf (by decide) (by decide)
    (by decide) (by decide) (by decide) ou (by simpa only [pow_mul] using only)
  obtain ⟨fac,m,_⟩ := levelData ou
  have qsub := (factorFacts fac).1
  refine ⟨fun d => (cf.dvd_mul.mp d).elim (by decide) h.1,?_⟩
  intro p pp pd
  have m0 : p%3≠0 := by
    intro z
    have q := (Nat.dvd_of_mod_eq_zero z).trans pd
    exact (by omega : ¬3∣((2^(16*u)+1)/65537)) q
  have m2 : p%3≠2 := by
    intro z
    have pe := only p pp (pd.trans qsub) z
    have c : 65537∣((2^(16*u)+1)/65537) := pe ▸ pd
    have cc : 65537^2∣2^(16*u)+1 := by
      rw [fac,pow_two]
      exact Nat.mul_dvd_mul_left _ c
    exact h.2 (by simpa only [pow_mul] using cc)
  omega

theorem ordinaryLarge {p : ℕ} (pr : p.Prime) (big : 2<p) (order : orderOf (2:ZMod p)=32*65537) :
    65537<p := by
  have per := periodInGroup pr big
  rw [order] at per
  have := Nat.le_of_dvd (show 0<p-1 by omega) per
  omega

theorem oddLevelSeed {d : ℕ} (od : Odd d) : Odd (2^(16*d)+1) := by
  have pos := od.pos
  have div := dvd_pow_self (2:ℕ) (show 16*d≠0 by omega)
  exact Nat.odd_iff.mpr (by omega)

theorem noTwoSucc {B : ℕ} (evenB : 2∣B) : ¬2∣B+1 := by omega

set_option maxHeartbeats 1200000 in
/-- At an index multiplied by 65537, the new quotient admits an inert
prime that did not divide the preceding seed. -/
theorem freshPrime {B : ℕ} (evenB : 2∣B) (b3 : B%3=1) (bd : 65537∣B+1) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ q≠65537 ∧ q∣B^65537+1 ∧ ¬q∣B+1 := by
  have cf : Nat.Prime 65537 := by norm_num
  have oc : Odd 65537 := by decide
  have : Fact (Nat.Prime 65537) := ⟨cf⟩
  obtain ⟨fac,m,v⟩ := liftLevel cf oc bd b3 oc
  obtain ⟨sub,nz⟩ := factorFacts fac
  rw [padicValNat.self cf.one_lt] at v
  have first := (padicValNat_dvd_iff_le (p:=65537) (n:=1) nz).mpr v.ge
  rw [pow_one] at first
  have once : ¬65537^2∣(B^65537+1)/(B+1) := fun d =>
    (by decide : ¬2≤1) (v ▸ (padicValNat_dvd_iff_le nz).mp d)
  obtain ⟨q,qr,qd,qm,ne⟩ := FermatSeed.companion m (by decide : 65537%3=2) first once
  refine ⟨q,qr,qm,ne,qd.trans sub,?_⟩
  intro qb
  have q2 : q≠2 := fun h => (noTwoSucc evenB) (h ▸ qb)
  have oq := qr.odd_of_ne_two q2
  have : Fact q.Prime := ⟨qr⟩
  obtain ⟨_,_,vq⟩ := liftLevel qr oq qb b3 oc
  have qc : ¬q∣65537 := fun h => ne ((Nat.prime_dvd_prime_iff_eq qr cf).mp h)
  rw [padicValNat.eq_zero_of_not_dvd qc] at vq
  have pos := (padicValNat_dvd_iff_le (p:=q) (n:=1) nz).mp (by simpa only [pow_one] using qd)
  exact (by decide : ¬1≤0) (vq ▸ pos)

theorem primeAtHeight (i : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ q≠65537 ∧ q∣2^(16*65537^(i+1))+1 ∧
      orderOf (2:ZMod q)=32*65537^(i+1) := by
  have cf : Nat.Prime 65537 := by norm_num
  have oc : Odd 65537 := by decide
  have oi := oc.pow (n:=i)
  have oj := oc.pow (n:=i+1)
  let B : ℕ := 2^(16*65537^i)
  have evenB : 2∣B := dvd_pow_self 2 (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide)))
  have b3 : B%3=1 := by
    change 2^(16*65537^i) ≡ 1 [MOD 3]
    rw [pow_mul]
    simpa only [one_pow] using (show 2^16 ≡ 1 [MOD 3] by decide).pow (65537^i)
  have bd : 65537∣B+1 := (by decide : 65537∣2^(16*1)+1).trans (seedDvd oi (one_dvd _))
  obtain ⟨q,qr,qm,ne,qd,prev⟩ := freshPrime evenB b3 bd
  have root : q∣2^(16*65537^(i+1))+1 := by
    rw [pow_succ 65537 i,←Nat.mul_assoc,pow_mul]
    exact qd
  have big := lt_of_le_of_ne qr.two_le (fun h => (oddLevelSeed oj).not_two_dvd_nat (h ▸ root))
  obtain ⟨d,_,_,dd,ord,dr⟩ := rootData oj qr big root
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow cf).mp dd
  have exc : ¬ (k ≤ i) := fun le => prev (dr.trans (seedDvd oi (pow_dvd_pow 65537 le)))
  have kj : k=i+1 := Nat.le_antisymm hk (Nat.lt_of_not_ge exc)
  exact ⟨q,qr,qm,ne,root,kj ▸ ord⟩

theorem heightCount {u : ℕ} (ou : Odd u) {T : Finset ℕ}
    (mem : ∀ q : ℕ, q.Prime → q%3=2 → q≠65537 → q∣2^(16*u)+1 → q∈T) :
    padicValNat 65537 u ≤ T.card := by
  classical
  have cf : Nat.Prime 65537 := by norm_num
  have : Fact (Nat.Prime 65537) := ⟨cf⟩
  let k := padicValNat 65537 u
  choose f hf using primeAtHeight
  have hit (i : Fin k) : f i.val∈T := by
    obtain ⟨qr,qm,ne,qd,_⟩ := hf i.val
    have div : 65537^(i.val+1)∣u := (padicValNat_dvd_iff_le ou.pos.ne').mpr i.isLt
    exact mem _ qr qm ne (qd.trans (seedDvd ou div))
  let map (i : Fin k) : T := ⟨f i.val,hit i⟩
  have inj : Function.Injective map := by
    intro i j eq
    have same : f i.val=f j.val := congrArg Subtype.val eq
    have ei := (hf i.val).2.2.2.2
    have ej := (hf j.val).2.2.2.2
    rw [same] at ei
    have ep : 65537^(i.val+1)=65537^(j.val+1) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0<32) (ei.symm.trans ej)
    exact Fin.ext (Nat.succ.inj ((Nat.pow_right_inj (by decide : 1<65537)).mp ep))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective map inj

theorem valuationSixteen {u : ℕ} (ou : Odd u) : padicValNat 65537 (16*u)=padicValNat 65537 u := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  rw [padicValNat.mul (by decide) ou.pos.ne',padicValNat.eq_zero_of_not_dvd (by decide : ¬65537∣16),zero_add]

theorem soleHeight {u p : ℕ} (ou : Odd u) (cu : 65537∣u)
    (single : ∀ q : ℕ, q.Prime → q%3=2 → q≠65537 → q∣2^(16*u)+1 → q=p) :
    padicValNat 65537 (16*u)=1 ∧ orderOf (2:ZMod p)=32*65537 ∧ p∣2^(16*65537)+1 := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have lim := heightCount (T:={p}) ou (fun q qr qm qc qd => Finset.mem_singleton.mpr (single q qr qm qc qd))
  rw [Finset.card_singleton] at lim
  have pos := (padicValNat_dvd_iff_le (p:=65537) (n:=1) ou.pos.ne').mp (by simpa only [pow_one] using cu)
  obtain ⟨q,qr,qm,qc,qd,qo⟩ := primeAtHeight 0
  simp only [Nat.zero_add,pow_one] at qd qo
  have eq := single q qr qm qc (qd.trans (seedDvd ou cu))
  subst p
  exact ⟨(valuationSixteen ou).trans (Nat.le_antisymm lim pos),qo,qd⟩

/-- The four alternatives for the inert prime divisors of this seed. -/
theorem heightCases {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀ z ∈ S, 128≤z)
    (h5 : 5∣n) (rem : padicValNat 2 n%32=16)
    (thick : (5001:ℚ)/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    let a := padicValNat 2 n
    let extra := fun p : ℕ => p.Prime ∧ p∣2^a+1 ∧ p%3=2 ∧ p≠65537
    (¬65537∣a ∧ ∀ q : ℕ, q.Prime → q∣(2^a+1)/65537 → q%3=1) ∨
    (∃ p : ℕ, extra p ∧ (∀ q, extra q → q=p) ∧ p∈S ∧
      65537<p ∧ ¬65537∣a ∧ 2^(p-1) ≡ 1 [MOD p^2] ∧ ∃ r ∈ S, r∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ∧ r≠p) ∨
    (∃ p : ℕ, extra p ∧ (∀ q, extra q → q=p) ∧ p∈S ∧
      padicValNat 65537 a=1 ∧ 65537<p ∧ orderOf (2:ZMod p)=32*65537 ∧ p∣2^(16*65537)+1 ∧
      ∃ r ∈ S, r∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ∧ r≠p) ∨
    ((∃ p q : ℕ, extra p ∧ extra q ∧ p≠q ∧ p∈S ∧ q∈S ∧ p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ∧ q∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) ∧
      padicValNat 65537 a ≤ (S \ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)).card) := by
  classical
  let a := padicValNat 2 n
  let u := a/16
  have ar : a%32=16 := rem
  have au : a=16*u := by dsimp [u]; omega
  have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  let extra := fun p : ℕ => p.Prime ∧ p∣2^a+1 ∧ p%3=2 ∧ p≠65537
  have data {p : ℕ} (e : extra p) : p∈S ∧ 2<p ∧ p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
    obtain ⟨pr,pd,pm,ne⟩ := e
    have mem := repeatInert hn hs floor h5 rem p pr pd pm
    have big := lt_of_lt_of_le (by decide : 2<128) (floor p mem)
    exact ⟨mem,big,outsideCore pm (seedResidue ou pr big (au ▸ pd)) ne⟩
  have rank : padicValNat 65537 a ≤ (S \ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)).card := by
    rw [au,valuationSixteen ou]
    apply heightCount ou
    intro q qr qm ne pd
    have root : q∣2^a+1 := au ▸ pd
    have info := data (p:=q) ⟨qr,root,qm,ne⟩
    exact Finset.mem_sdiff.mpr ⟨info.1,info.2.2⟩
  by_cases ex : ∃ p : ℕ, extra p
  · obtain ⟨p,ep⟩ := ex
    obtain ⟨mem,big,out⟩ := data ep
    by_cases another : ∃ q : ℕ, extra q ∧ q≠p
    · obtain ⟨q,eq,ne⟩ := another
      exact Or.inr (Or.inr (Or.inr ⟨⟨p,q,ep,eq,ne.symm,mem,(data eq).1,out,(data eq).2.2⟩,rank⟩))
    have sole (q : ℕ) (eq : extra q) : q=p := by
      by_contra ne
      exact another ⟨q,eq,ne⟩
    obtain ⟨pr,pd,pm,ne⟩ := ep
    have single (q : ℕ) (qr : q.Prime) (qm : q%3=2) (qc : q≠65537) (qd : q∣2^(16*u)+1) : q=p :=
      sole q ⟨qr,au ▸ qd,qm,qc⟩
    by_cases cu : 65537∣u
    · obtain ⟨v,order,pc⟩ := soleHeight ou cu single
      have pb := ordinaryLarge pr big order
      have va : padicValNat 65537 a=1 := au ▸ v
      exact Or.inr (Or.inr (Or.inl ⟨p,⟨pr,pd,pm,ne⟩,sole,mem,va,pb,order,pc,otherRepeat pb out thick⟩))
    · have only (q : ℕ) (qr : q.Prime) (qd : q∣2^(16*u)+1) (qm : q%3=2) : q=65537 ∨ q=p := by
        by_cases qc : q=65537
        · exact Or.inl qc
        · exact Or.inr (single q qr qm qc qd)
      have w : 2^(p-1) ≡ 1 [MOD p^2] := by
        by_contra reg
        exact cu (ordinary ou pr big pm ne (au ▸ pd) only reg).1
      have sm := seedResidue ou pr big (au ▸ pd)
      have per : 32∣p-1 := by omega
      have pb := wieferichLarge per big pm w
      have ca : ¬65537∣a := by
        rw [au]
        exact fun h => ((by norm_num : Nat.Prime 65537).dvd_mul.mp h).elim (by decide) cu
      exact Or.inr (Or.inl ⟨p,⟨pr,pd,pm,ne⟩,sole,mem,pb,ca,w,otherRepeat pb out thick⟩)
  · left
    have only (q : ℕ) (qr : q.Prime) (qd : q∣2^a+1) (qm : q%3=2) : q=65537 := by
      by_contra ne
      exact ex ⟨q,qr,qd,qm,ne⟩
    have h := clean ou (au ▸ only)
    change ¬65537∣a ∧ ∀ q : ℕ, q.Prime → q∣(2^a+1)/65537 → q%3=1
    simpa only [au] using h

end FermatFour

open FermatFour

/-- When 65537 is the only seed prime that is two modulo three, remove its single copy and bound the remaining case. -/
def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    let a := padicValNat 2 n
    (¬65537∣a ∧ ∀ q : ℕ, q.Prime → q∣(2^a+1)/65537 → q%3=1) → a ≤ A

/-- Bound the unique additional inert prime case when 65537 does not divide the exponent. This prime must be Wieferich to base two. -/
def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    let a := padicValNat 2 n
    let E := fun q : ℕ => q.Prime ∧ q∣2^a+1 ∧ q%3=2 ∧ q≠65537
    let K := ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    (∃ p : ℕ, E p ∧ (∀ q, E q → q=p) ∧ p∈S ∧ 65537<p ∧ ¬65537∣a ∧ 2^(p-1) ≡ 1 [MOD p^2] ∧ ∃ r ∈ S, r∉K ∧ r≠p) → a ≤ A

/-- The bound may depend on p. A single factor 65537 in the exponent forces its exact order and restricts p to a fixed finite set. -/
def H3 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∀ p : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    let a := padicValNat 2 n
    let E := fun q : ℕ => q.Prime ∧ q∣2^a+1 ∧ q%3=2 ∧ q≠65537
    let K := ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    (E p ∧ (∀ q, E q → q=p) ∧ p∈S ∧ padicValNat 65537 a=1 ∧ 65537<p ∧ orderOf (2:ZMod p)=32*65537 ∧ p∣2^(16*65537)+1 ∧ ∃ r ∈ S, r∉K ∧ r≠p) → a ≤ A

/-- Bound the case where two distinct additional inert seed primes repeat outside the six fixed bases. -/
def H4 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    let a := padicValNat 2 n
    let E := fun q : ℕ => q.Prime ∧ q∣2^a+1 ∧ q%3=2 ∧ q≠65537
    let K := ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    ((∃ p q : ℕ, E p ∧ E q ∧ p≠q ∧ p∈S ∧ q∈S ∧ p∉K ∧ q∉K) ∧
      padicValNat 65537 a ≤ (S \ K).card) → a ≤ A

theorem primeMem {z p : ℕ} (pr : p.Prime) (pd : p∣z+1) : p∈(z+1).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pr,pd,Nat.succ_ne_zero z⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro b1 b2 b3 b4 j
  obtain ⟨A1,hA1⟩ := b1 j
  obtain ⟨A2,hA2⟩ := b2 j
  choose f hf using b3 j
  obtain ⟨A4,hA4⟩ := b4 j
  let T := ((2:ℕ)^(16*65537)+1).primeFactors
  refine ⟨max (max A1 A2) (max (T.sup f) A4),?_⟩
  intro n hn nonsq S hs floor thin h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h607 low thick card rem sq jlo jcard jmem jne eF other
  rcases heightCases hn hs (fun z hz => (floor z hz).1) h5 rem thick with h | h | ⟨p,ep,sole,pm,ca,pb,order,pc,r⟩ | h
  · exact (hA1 n hn nonsq S hs floor thin h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h607 low thick card rem sq jlo jcard jmem jne eF other h).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hA2 n hn nonsq S hs floor thin h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h607 low thick card rem sq jlo jcard jmem jne eF other h).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · have pin : p∈T := primeMem (z:=(2:ℕ)^(16*65537)) ep.1 pc
    have result := hf p n hn nonsq S hs floor thin h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h607 low thick card rem sq jlo jcard jmem jne eF other ⟨ep,sole,pm,ca,pb,order,pc,r⟩
    exact result.trans ((Finset.le_sup (f:=f) pin).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hA4 n hn nonsq S hs floor thin h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h607 low thick card rem sq jlo jcard jmem jne eF other h).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3
