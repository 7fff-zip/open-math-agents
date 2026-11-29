import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
import Mathlib

/-! Every nontrivial squarefree divisor d of half the binary exponent labels
a simple seed prime r = 13 mod 24 of order 2d for base four. Its successor
forces a separate simple prime s = 7 mod 12, at least 43, outside both
even-power seeds. Distinct indices require distinct s. We separate the
case where a labelled seed prime supplies 127 from the case where all
labelled primes leave that slot to another component.

The parent and small-supplier rules are due to @AlfredMelson (crediting
@CBaquero). The base-four expansion follows the base-two argument of
@jacklarmer. @ayutaz and @wkblack examined the small prime graph and its
abundancy for this branch. The bounds here use only the closure and
unique-supplier consequences of the unitary product identity. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H2_R1
open Polynomial Finset

theorem five_mod_eight (d : ℕ) (hd : Odd d) (hs : Squarefree d) :
    ((cyclotomic (2*d) ℤ).eval 4).natAbs%8=5 := by
  have aux (u : ℕ) (ou : Odd u) (su : Squarefree u) :
      (cyclotomic (2*u) (ZMod 8)).eval 4=5 := by
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      by_cases unit : u=1
      · subst u; norm_num [cyclotomic_two]
      obtain ⟨p,pp,k,rfl⟩ := Nat.exists_prime_and_dvd unit
      obtain ⟨cop,_,sk⟩ := Nat.squarefree_mul_iff.mp su
      obtain ⟨op,ok⟩ := Nat.odd_mul.mp ou
      have kp := ok.pos
      have smaller : k<p*k := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pp.one_lt kp
      have p2 : ¬p∣2 := by
        intro v; have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp v; subst p; exact op.not_two_dvd_nat (dvd_refl 2)
      have avoid : ¬p∣2*k := fun v => (pp.dvd_mul.mp v).elim p2 (pp.coprime_iff_not_dvd.mp cop)
      have eq := congrArg (Polynomial.eval (4:ZMod 8)) (cyclotomic_expand_eq_cyclotomic_mul pp avoid (ZMod 8))
      have p0 : (4:ZMod 8)^p=0 := by
        rw [show p=2+(p-2) by have := pp.two_le; omega,pow_add,show (4:ZMod 8)^2=0 by decide,zero_mul]
      rw [expand_eval,eval_mul,p0,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega),ih k smaller ok sk] at eq
      rw [show 2*(p*k)=(2*k)*p by ring]
      have eq5 := congrArg (·*(5:ZMod 8)) eq
      simpa only [one_mul,mul_assoc,show (5:ZMod 8)*5=1 by decide,mul_one] using eq5.symm
  have h := cyclotomic.eval_apply (4:ℤ) (2*d) (Int.castRingHom (ZMod 8))
  have cast : (((cyclotomic (2*d) ℤ).eval 4).natAbs : ZMod 8) = (cyclotomic (2*d) (ZMod 8)).eval 4 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (cyclotomic_pos' _ (by decide : (1:ℤ)<4))]
    simpa using h.symm
  exact (ZMod.natCast_eq_natCast_iff' _ 5 8).mp (cast.trans (aux d hd hs))

/-- Prime factors lying in a multiplicative residue class subgroup force the product there. -/
lemma factor_classes {t : ℕ} (R : ℕ → Prop) (one : R 1) (mul : ∀ x y, R x → R y → R (x*y))
    (ht : 0<t) (h : ∀ p, p.Prime → p∣t → R p) : R t := by
  induction t using Nat.recOnMul with
  | zero => omega
  | one => exact one
  | prime p pp => exact h p pp (dvd_refl _)
  | mul a b ia ib =>
    have ab : 0<a ∧ 0<b := ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at ht),Nat.pos_of_ne_zero (by rintro rfl; simp at ht)⟩
    exact mul a b (ia ab.1 fun p pp v => h p pp (v.mul_right _)) (ib ab.2 fun p pp v => h p pp (v.mul_left _))

theorem prime_five_mod_eight {t : ℕ} (ht : t%8=5) (cond : ∀ p, p.Prime → p∣t → p%4=1) :
    ∃ p, p.Prime ∧ p∣t ∧ p%8=5 := by
  by_contra! h
  have v := factor_classes (t:=t) (fun x => x%8=1) (by decide) (by
    intro x y hx hy; rw [Nat.mul_mod,hx,hy]) (by omega) (by
      intro p pp dv
      have := cond p pp dv
      have := h p pp dv
      omega)
  omega

theorem prime_seven_mod_twelve {t : ℕ} (ht : t%12=7)
    (cond : ∀ p, p.Prime → p∣t → p%12=1 ∨ p%12=7 ∨ p%12=11) :
    ∃ p, p.Prime ∧ p∣t ∧ p%12=7 := by
  by_contra! h
  have v := factor_classes (t:=t) (fun x => x%12=1 ∨ x%12=11) (by decide) (by
    intro x y hx hy; rw [Nat.mul_mod]; rcases hx with h|h <;> rcases hy with h'|h' <;> rw [h,h'] <;> decide)
    (by omega) (by
      intro p pp dv; specialize cond p pp dv; specialize h p pp dv; tauto)
  omega

open Polynomial Finset

lemma block_divides {d : ℕ} (dp : 0<d) :
    ((cyclotomic (2*d) ℤ).eval 4).natAbs ∣ 4^d+1 := by
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (n:=2*d) (d:=d) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩)
  have ev := map_dvd (evalRingHom (4:ℤ)) h
  change _ ∣ _ at ev
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at ev
  have eq : (4:ℤ)^(2*d)-1=(4^d-1)*(4^d+1) := by rw [Nat.mul_comm,pow_mul]; ring
  rw [eq] at ev
  have nz : (4:ℤ)^d-1≠0 := by have := one_lt_pow₀ (by decide : 1<(4:ℤ)) dp.ne'; omega
  have := (mul_dvd_mul_iff_left nz).mp ev
  rw [show (4:ℤ)^d+1=((4^d+1:ℕ):ℤ) by push_cast; rfl] at this
  exact Int.natAbs_dvd_natAbs.mpr this

lemma first_residue {r d : ℕ} (rp : r.Prime) (dp : 0<d) (h : r∣4^d+1) : r%4=1 := by
  let : Fact r.Prime := ⟨rp⟩
  have r2 : r≠2 := by
    rintro rfl
    have : 2∣4^d := (by decide : 2∣4).trans (dvd_pow_self _ dp.ne')
    omega
  have odd := rp.odd_of_ne_two r2
  have hn := (ZMod.natCast_eq_zero_iff _ r).mpr h
  push_cast at hn
  have sq : ((2:ZMod r)^d)^2=-(1:ZMod r)^2 := by
    rw [one_pow,←pow_mul,mul_comm,pow_mul,show (2:ZMod r)^2=4 by norm_num]
    exact eq_neg_of_add_eq_zero_left hn
  have z := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' one_ne_zero sq
  obtain ⟨k,hk⟩ := odd
  omega

/-- A prime dividing its own odd exponent must occur twice in the plus-one seed. -/
lemma square_of_index {d r : ℕ} (rp : r.Prime) (r2 : r≠2) (rd : r∣d) (hit : r∣4^d+1) :
    r^2∣4^d+1 := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨t,ht⟩ := rd
  let x := 4^t
  have eq : 4^d=x^r := by rw [ht,mul_comm,pow_mul]
  have xo : r∣x+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr hit
    rw [eq] at z
    push_cast at z
    rw [ZMod.pow_card] at z
    exact (ZMod.natCast_eq_zero_iff _ r).mp (by push_cast; exact z)
  have xn : ¬r∣x := by intro dv; exact rp.not_dvd_one ((Nat.dvd_add_right dv).mp xo)
  have hp := padicValNat.pow_add_pow (p:=r) (x:=x) (y:=1) (rp.odd_of_ne_two r2) xo xn (rp.odd_of_ne_two r2)
  rw [one_pow,padicValNat.self rp.one_lt] at hp
  have v := (padicValNat_dvd_iff_le (p:=r) (Nat.succ_ne_zero x) (n:=1)).mp (by simpa using xo)
  change 1≤padicValNat r (x+1) at v
  rw [eq]
  exact (padicValNat_dvd_iff_le (p:=r) (by positivity)).mpr (by omega)

theorem marker {d m : ℕ} (mo : Odd m) (dm : d∣m) (sf : Squarefree d)
    (no_sq : ∀ r, r.Prime → r%8=5 → ¬r^2∣4^m+1) :
    ∃ r : ℕ, r.Prime ∧ r%8=5 ∧ r∣4^m+1 ∧ orderOf (4:ZMod r)=2*d := by
  let C := ((cyclotomic (2*d) ℤ).eval 4).natAbs
  have do' := mo.of_dvd_nat dm
  have co := five_mod_eight d do' sf
  have cd := block_divides do'.pos
  obtain ⟨r,rp,rc,r8⟩ := prime_five_mod_eight co fun p pp v => first_residue pp do'.pos (v.trans cd)
  have rd := rc.trans cd
  obtain ⟨w,ew⟩ := dm
  have dv := Odd.nat_add_dvd_pow_add_pow (4^d) 1 ((Nat.odd_mul.mp (ew ▸ mo)).2)
  rw [one_pow,←pow_mul,←ew] at dv
  have r2 : ¬r∣2 := fun h => (by omega : r≠2) ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  have ri : ¬r∣2*d := fun h => (rp.dvd_mul.mp h).elim r2 (fun g =>
    no_sq r rp r8 ((square_of_index rp (by omega) g rd).trans dv))
  let : Fact r.Prime := ⟨rp⟩
  let : NeZero ((2*d : ℕ):ZMod r) := ⟨fun z => ri ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  have hI : (r:ℤ)∣(cyclotomic (2*d) ℤ).eval 4 := Int.natAbs_dvd_natAbs.mp rc
  have cast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hI
  have rt : (cyclotomic (2*d) (ZMod r)).IsRoot 4 := by
    rw [Polynomial.IsRoot.def]
    simpa using (cyclotomic.eval_apply (4:ℤ) (2*d) (Int.castRingHom (ZMod r))).trans cast
  exact ⟨r,rp,r8,rd.trans dv,(isRoot_cyclotomic_iff.mp rt).eq_orderOf.symm⟩

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (S_sq facts prime_dvd_prime_pow five_dvd_two_pow_add_one kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem pairs {n m : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (mo : Odd m)
    (ma : padicValNat 2 n=2*m) (e4 : n.factorization 11%4=2) (d307 : 307∣n) :
    ∀ d, d∣m → Squarefree d → 1<d → ∃ r s : ℕ,
      r∈n.primeFactors ∧ s∈n.primeFactors ∧ r%24=13 ∧ s%12=7 ∧
      orderOf (4:ZMod r)=2*d ∧ r∣4^m+1 ∧ s∣r+1 ∧ 43 ≤ s ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^(n.factorization 11) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated up.2.ne' only
  have h11 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),d11,up.2.ne'⟩
  have ⟨pk,bal⟩ := kernel_balance_one up h11 (by decide) simple
  change ∀ p∈P,p.Prime ∧ p≠2 at pk
  rw [Nat.factorization_def n Nat.prime_two,ma] at bal
  have ⟨closed,seed,unique,exclude,ns,_,core,coreExclude⟩ := facts pk
    (prime_dvd_prime_pow (e:=n.factorization 11) (z:=11) (by norm_num)) bal
  have fm : 2^(2*m)=4^m := by rw [pow_mul]; rfl
  rw [fm] at seed exclude ns
  have fives : 5∣4^m+1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (4:ℕ) 1 mo
  have five := seed 5 (by decide) (by decide) (by decide) fives
  have m307 : 307∈P := by
    simp only [P,mem_filter,mem_erase,mem_singleton]
    exact ⟨⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,d307,up.2.ne'⟩⟩,by decide⟩
  have g11 := one_add_pow_dvd_of_odd_mul (z:=11) (e0:=2) e4
  have m61 := core 61 (by norm_num) (by decide) (by decide) ((by decide : 61∣1+11^2).trans g11)
  have reg {p : ℕ} (pm : p∈P) (p5 : p≠5) : p%3≠2 := by
    intro v
    exact p5 (unique 3 (by decide) (by decide) (by decide) p pm 5 five (by omega) (by decide))
  have pf {p : ℕ} (pm : p∈P) : p∈n.primeFactors := mem_of_mem_erase (mem_filter.mp pm).1
  have square (r : ℕ) (rp : r.Prime) (r8 : r%8=5) : ¬r^2∣4^m+1 := by
    simpa only [pow_two] using ns r rp (by omega) (by simp only [mem_singleton]; omega)
  intro d dm sf large
  obtain ⟨r,rp,r8,rd,ro⟩ := marker mo dm sf square
  have r5 : r≠5 := by
    rintro rfl
    have small := orderOf_dvd_of_pow_eq_one (by decide : (4:ZMod 5)^2=1)
    rw [ro] at small
    have := Nat.le_of_dvd (by decide : 0<2) small
    omega
  have rm := seed r rp (by omega) (by simp only [mem_singleton]; omega) rd
  have rr := reg rm r5
  have r3 : r%3≠0 := fun h => (by omega : r≠3) (((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have r24 : r%24=13 := by omega
  let t := (r+1)/2
  have t12 : t%12=7 := by dsimp [t]; omega
  have td : t∣r+1 := ⟨2,by dsimp [t]; omega⟩
  have allowed (q : ℕ) (qp : q.Prime) (qt : q∣t) : q%12=1 ∨ q%12=7 ∨ q%12=11 := by
    have qr := qt.trans td
    have q2 : q≠2 := by rintro rfl; omega
    have q3 : q≠3 := by rintro rfl; omega
    have q5 : q≠5 := fun eq => exclude 5 (by decide) (by decide) (by decide) fives r rm (eq ▸ qr)
    by_cases q11 : q=11
    · subst q; decide
    have qm := closed q qp q2 (by simpa only [mem_singleton] using q11) r rm qr
    have qmod := reg qm q5
    have qn : q%3≠0 := fun h => q3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    have odd := qp.odd_of_ne_two q2
    obtain ⟨v,hv⟩ := odd
    omega
  obtain ⟨s,sp,st,s12⟩ := prime_seven_mod_twelve t12 allowed
  have sr := st.trans td
  have sm := closed s sp (by omega) (by simp only [mem_singleton]; omega) r rm sr
  have s7 : s≠7 := by
    rintro rfl
    have hyp := unique 7 (by decide) (by decide) (by decide) r rm 307 m307 sr (by decide)
    omega
  have s31 : s≠31 := by
    rintro rfl
    have hyp := unique 31 (by decide) (by decide) (by decide) r rm 61 m61 sr (by decide)
    subst r
    have bad := S_sq pk (prime_dvd_prime_pow (e:=n.factorization 11) (z:=11) (by norm_num)) bal
      (c:=61) (by norm_num) (by decide) (by decide)
    rw [fm] at bad
    exact bad ((Nat.mul_dvd_mul rd ((by decide : 61∣1+11^2).trans g11)).mul_right _)
  have s19 : s≠19 := by
    rintro rfl
    exact exclude 5 (by decide) (by decide) (by decide) fives 19 sm (by decide)
  have s2 : s≠2 := by omega
  have s11 : s∉({11}:Finset ℕ) := by simp only [mem_singleton]; omega
  exact ⟨r,s,pf rm,pf sm,r24,s12,ro,rd,sr,by omega,
    fun x => exclude s sp s2 s11 x r rm sr,fun x => coreExclude s sp s2 s11 x r rm sr⟩

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

lemma unique_source {n p q s : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (pm : p∈n.primeFactors)
    (qm : q∈n.primeFactors) (p2 : p≠2) (p11 : p≠11) (q2 : q≠2) (q11 : q≠11)
    (sp : s.Prime) (s2 : s≠2) (s11 : s≠11) (srcP : s∣p+1) (srcQ : s∣q+1) : p=q := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨d11,simp'⟩ := simple_of_unique_repeated up.2.ne' only
  have h11 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),d11,up.2.ne'⟩
  have ⟨pk,bal⟩ := kernel_balance_one up h11 (by decide) simp'
  change ∀ p∈P,p.Prime ∧ p≠2 at pk
  have unique := (facts pk (prime_dvd_prime_pow (e:=n.factorization 11) (z:=11) (by norm_num)) bal).2.2.1
  have pm' : p∈P := by simpa only [P,mem_filter,mem_erase,mem_singleton] using And.intro ⟨p2,pm⟩ p11
  have qm' : q∈P := by simpa only [P,mem_filter,mem_erase,mem_singleton] using And.intro ⟨q2,qm⟩ q11
  exact unique s sp s2 (by simpa only [mem_singleton] using s11) p pm' q qm' srcP srcQ

/-- All nontrivial squarefree divisors produce distinct forced secondary primes. -/
theorem budget {n m : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (mo : Odd m)
    (ma : padicValNat 2 n=2*m) (e4 : n.factorization 11%4=2) (d307 : 307∣n)
    (allow : ℕ → Prop) [DecidablePred allow]
    (hall : ∀ d, d∣m → Squarefree d → 1<d → ∀ r, r∈n.primeFactors → r%24=13 →
      orderOf (4:ZMod r)=2*d → r∣4^m+1 → ∀ s, s∣r+1 → allow s) :
    2^m.primeFactors.card-1 ≤ (n.primeFactors.filter fun s =>
      43 ≤ s ∧ s%12=7 ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^n.factorization 11 ∧ allow s).card := by
  classical
  let D := (m.divisors.filter Squarefree).erase 1
  let V := n.primeFactors.filter fun s =>
    43 ≤ s ∧ s%12=7 ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^n.factorization 11 ∧ allow s
  have spec {d} (h : d∈D) : d∣m ∧ Squarefree d ∧ 1<d := by
    obtain ⟨ne,hd⟩ := mem_erase.mp h
    obtain ⟨hd,sf⟩ := mem_filter.mp hd
    have := Nat.pos_of_mem_divisors hd
    exact ⟨(Nat.mem_divisors.mp hd).1,sf,by omega⟩
  have choose (d : D) := pairs up only mo ma e4 d307 d (spec d.2).1 (spec d.2).2.1 (spec d.2).2.2
  choose R S packet using choose
  have dest (d : D) : S d∈V := by
    obtain ⟨rm,sm,rc,sc,ord,rd,sr,lb,ns,nc⟩ := packet d
    exact mem_filter.mpr ⟨sm,lb,sc,ns,nc,hall d (spec d.2).1 (spec d.2).2.1 (spec d.2).2.2
      (R d) rm rc ord rd (S d) sr⟩
  let f : D → V := fun d => ⟨S d,dest d⟩
  have inj : Function.Injective f := by
    intro d b eq
    have e : S d=S b := congrArg Subtype.val eq
    obtain ⟨rm,sm,rc,sc,ord,_,sr,_⟩ := packet d
    obtain ⟨rm',_,rc',_,ord',_,sr',_⟩ := packet b
    have same := unique_source up only rm rm' (by omega) (by omega) (by omega) (by omega)
      (Nat.prime_of_mem_primeFactors sm) (by omega) (by omega) sr (e ▸ sr')
    rw [←same] at ord'
    exact Subtype.ext (by omega)
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have sqcard : (m.divisors.filter Squarefree).card=2^m.primeFactors.card := by
    simpa [Nat.factors_eq] using (Nat.sum_divisors_filter_squarefree mo.pos.ne' (f:=fun _ => (1:ℕ)))
  have one : 1∈m.divisors.filter Squarefree :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,mo.pos.ne'⟩,squarefree_one⟩
  simpa only [D,Finset.card_erase_of_mem one,sqcard,V] using count

open Finset

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem donor_sieve {P : Finset ℕ} {r : ℕ} (rp : r.Prime) (rm : r∈P)
    (crt : r%3048=253) (large : 77977≤r)
    (step : ∀ p∈P, ∀ q, q.Prime → q≠2 → q≠11 → q∣p+1 → q∈P)
    (ban : ∀ p∈P,p≠13 ∧ (p%3=2 → p=5) ∧ ¬5∣p+1 ∧ ¬61∣p+1 ∧
      (7∣p+1 → p=307) ∧ (31∣p+1 → p=61)) : 1000000≤r := by
  by_contra! small
  have bad13 : 13∉P := by
    intro h
    exact (ban _ h).1 rfl
  have bad17 : 17∉P := by
    intro h
    exact (by decide : 17≠5) ((ban _ h).2.1 (by decide))
  have bad19 : 19∉P := by
    intro h
    exact (ban _ h).2.2.1 (by decide)
  have bad23 : 23∉P := by
    intro h
    exact (by decide : 23≠5) ((ban _ h).2.1 (by decide))
  have bad29 : 29∉P := by
    intro h
    exact (by decide : 29≠5) ((ban _ h).2.1 (by decide))
  have bad37 : 37∉P := by
    intro h
    exact bad19 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad41 : 41∉P := by
    intro h
    exact (by decide : 41≠5) ((ban _ h).2.1 (by decide))
  have bad47 : 47∉P := by
    intro h
    exact (by decide : 47≠5) ((ban _ h).2.1 (by decide))
  have bad83 : 83∉P := by
    intro h
    exact (by decide : 83≠5) ((ban _ h).2.1 (by decide))
  have bad101 : 101∉P := by
    intro h
    exact (by decide : 101≠5) ((ban _ h).2.1 (by decide))
  have bad131 : 131∉P := by
    intro h
    exact (by decide : 131≠5) ((ban _ h).2.1 (by decide))
  have bad167 : 167∉P := by
    intro h
    exact (by decide : 167≠5) ((ban _ h).2.1 (by decide))
  have bad227 : 227∉P := by
    intro h
    exact (by decide : 227≠5) ((ban _ h).2.1 (by decide))
  have bad271 : 271∉P := by
    intro h
    exact bad17 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad337 : 337∉P := by
    intro h
    exact bad13 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad439 : 439∉P := by
    intro h
    exact (ban _ h).2.2.1 (by decide)
  have bad541 : 541∉P := by
    intro h
    exact bad271 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad607 : 607∉P := by
    intro h
    exact bad19 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad853 : 853∉P := by
    intro h
    exact (by decide : 853≠307) ((ban _ h).2.2.2.2.1 (by decide))
  have bad877 : 877∉P := by
    intro h
    exact bad439 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad937 : 937∉P := by
    intro h
    exact (by decide : 937≠307) ((ban _ h).2.2.2.2.1 (by decide))
  have bad1069 : 1069∉P := by
    intro h
    exact (ban _ h).2.2.1 (by decide)
  have bad1213 : 1213∉P := by
    intro h
    exact bad607 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad1753 : 1753∉P := by
    intro h
    exact bad877 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad1759 : 1759∉P := by
    intro h
    exact (ban _ h).2.2.1 (by decide)
  have bad2137 : 2137∉P := by
    intro h
    exact bad1069 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad2161 : 2161∉P := by
    intro h
    exact bad23 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad2221 : 2221∉P := by
    intro h
    exact bad101 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad2437 : 2437∉P := by
    intro h
    exact bad23 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad2521 : 2521∉P := by
    intro h
    exact bad13 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad2677 : 2677∉P := by
    intro h
    exact bad13 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad3001 : 3001∉P := by
    intro h
    exact bad19 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad3181 : 3181∉P := by
    intro h
    exact bad37 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad3361 : 3361∉P := by
    intro h
    exact bad41 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad3457 : 3457∉P := by
    intro h
    exact (by decide : 3457≠307) ((ban _ h).2.2.2.2.1 (by decide))
  have bad3517 : 3517∉P := by
    intro h
    exact bad1759 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad3541 : 3541∉P := by
    intro h
    exact (by decide : 3541≠307) ((ban _ h).2.2.2.2.1 (by decide))
  have bad3673 : 3673∉P := by
    intro h
    exact bad167 (step _ h _ (by norm_num) (by decide) (by decide) (by decide))
  have bad3877 : 3877∉P := by
    intro h
    exact (by decide : 3877≠307) ((ban _ h).2.2.2.2.1 (by decide))
  have cover : ∀ k : Fin 303, let p:=3048*(k.val+26)+253
    Nat.Coprime p 15905004917187907776542127243202606076278478699271783647079742577818885390060325460122435478657880773551581486810930372436463359780832918595 → ([5,7,13,17,19,29,31,41,47,61,83,131,227,337,541,853,937,1213,1753,2137,2161,2221,2437,2521,2677,3001,3181,3361,3457,3517,3541,3673,3877] : List ℕ).any (fun q => decide (q∣p+1)) := by decide +kernel
  let k : Fin 303 := ⟨r/3048-26,by omega⟩
  have eq : 3048*(k.val+26)+253=r := by dsimp [k]; omega
  have cop : Nat.Coprime r 15905004917187907776542127243202606076278478699271783647079742577818885390060325460122435478657880773551581486810930372436463359780832918595 := rp.coprime_iff_not_dvd.mpr (fun v => (by omega : ¬r≤911)
    (rp.dvd_factorial.mp (v.trans (by decide +kernel : 15905004917187907776542127243202606076278478699271783647079742577818885390060325460122435478657880773551581486810930372436463359780832918595∣Nat.factorial 911))))
  obtain ⟨q,mem,test⟩ := List.any_eq_true.mp ((show Nat.Coprime r 15905004917187907776542127243202606076278478699271783647079742577818885390060325460122435478657880773551581486810930372436463359780832918595 → ([5,7,13,17,19,29,31,41,47,61,83,131,227,337,541,853,937,1213,1753,2137,2161,2221,2437,2521,2677,3001,3181,3361,3457,3517,3541,3673,3877] : List ℕ).any (fun q => decide (q∣r+1)) by simpa only [eq] using cover k) cop)
  have dv := of_decide_eq_true test
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ban _ rm).2.2.1 dv
  · have := (ban _ rm).2.2.2.2.1 dv; omega
  · exact bad13 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad17 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad19 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad29 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · have := (ban _ rm).2.2.2.2.2 dv; omega
  · exact bad41 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad47 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact (ban _ rm).2.2.2.1 dv
  · exact bad83 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad131 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad227 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad337 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad541 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad853 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad937 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad1213 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad1753 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad2137 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad2161 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad2221 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad2437 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad2521 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad2677 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3001 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3181 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3361 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3457 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3517 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3541 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3673 (step _ rm _ (by norm_num) (by decide) (by decide) dv)
  · exact bad3877 (step _ rm _ (by norm_num) (by decide) (by decide) dv)

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem donor_bound {n r : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (a4 : padicValNat 2 n%4=2)
    (e4 : n.factorization 11%4=2) (d307 : 307∣n) (n13 : ¬13∣n)
    (source : ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p)
    (rr : r%24=13) (rm : r∈n.primeFactors) (dv : 127∣r+1) :
    r%3048=253 ∧ 1000000≤r := by
  have crt : r%3048=253 := by
    have h1 : r≡253 [MOD 24] := rr
    have h2 : r≡253 [MOD 127] := by change r%127=126; omega
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 24 127)).mp ⟨h1,h2⟩
  obtain ⟨p,pp,pn,_,pd,large⟩ := source
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,up.2.ne'⟩
  have eq := unique_source up only rm pm (by omega) (by omega) (by omega) (by omega)
    (by norm_num : Nat.Prime 127) (by decide) (by decide) dv pd
  subst p
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨d11,simp'⟩ := simple_of_unique_repeated up.2.ne' only
  have h11 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),d11,up.2.ne'⟩
  obtain ⟨pk,bal⟩ := kernel_balance_one up h11 (by decide) simp'
  change ∀ p∈P,p.Prime ∧ p≠2 at pk
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨step,seed,unique,no1,_,_,core,no2⟩ := facts pk (prime_dvd_prime_pow (e:=n.factorization 11) (z:=11) (by norm_num)) bal
  have f5 := five_dvd_two_pow_add_one a4
  have f61 := (by decide : 61∣1+11^2).trans (one_add_pow_dvd_of_odd_mul (z:=11) (e0:=2) e4)
  have m5 := seed 5 (by decide) (by decide) (by decide) f5
  have m61 := core 61 (by norm_num) (by decide) (by decide) f61
  have m307 : 307∈P := by
    simp only [P,mem_filter,mem_erase,mem_singleton]
    exact ⟨⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,d307,up.2.ne'⟩⟩,by decide⟩
  have rm' : r∈P := by
    simp only [P,mem_filter,mem_erase,mem_singleton]; exact ⟨⟨by omega,rm⟩,by omega⟩
  refine ⟨crt,donor_sieve pp rm' crt large ?_ ?_⟩
  · exact fun p pm q qp q2 q11 dv => step q qp q2 (by simpa only [mem_singleton] using q11) p pm dv
  · intro z zm
    refine ⟨?_,fun h => unique 3 (by decide) (by decide) (by decide) z zm 5 m5 (by omega) (by decide),
      no1 5 (by decide) (by decide) (by decide) f5 z zm,no2 61 (by norm_num) (by decide) (by decide) f61 z zm,
      fun h => unique 7 (by decide) (by decide) (by decide) z zm 307 m307 h (by decide),
      fun h => unique 31 (by decide) (by decide) (by decide) z zm 61 m61 h (by decide)⟩
    rintro rfl
    exact n13 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp zm).1))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    6≤n.factorization 11 → n.factorization 11%4=2 →
    padicValNat 2 n%4=2 → padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 →
    7∣n → ¬13∣n → 12≤padicValNat 2 n → 127∣n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    307∣n → let m := padicValNat 2 n/2
    (∀ d, d∣m → Squarefree d → 1<d → ∃ r s : ℕ, r∈n.primeFactors ∧ s∈n.primeFactors ∧
      r%24=13 ∧ s%12=7 ∧ orderOf (4:ZMod r)=2*d ∧ r∣4^m+1 ∧ s∣r+1 ∧
      43 ≤ s ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^n.factorization 11) →
    (∃ d r : ℕ, d∣m ∧ Squarefree d ∧ 1<d ∧ r∈n.primeFactors ∧ r%24=13 ∧
      orderOf (4:ZMod r)=2*d ∧ r∣4^m+1 ∧ 127∣r+1 ∧ r%3048=253 ∧ 1000000≤r) →
    2^m.primeFactors.card-1 ≤ (n.primeFactors.filter fun s =>
      43 ≤ s ∧ s%12=7 ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^n.factorization 11).card →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    6≤n.factorization 11 → n.factorization 11%4=2 →
    padicValNat 2 n%4=2 → padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 →
    7∣n → ¬13∣n → 12≤padicValNat 2 n → 127∣n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    307∣n → let m := padicValNat 2 n/2
    (∀ d, d∣m → Squarefree d → 1<d → ∃ r s : ℕ, r∈n.primeFactors ∧ s∈n.primeFactors ∧
      r%24=13 ∧ s%12=7 ∧ orderOf (4:ZMod r)=2*d ∧ r∣4^m+1 ∧ s∣r+1 ∧
      43 ≤ s ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^n.factorization 11) →
    (¬∃ d r : ℕ, d∣m ∧ Squarefree d ∧ 1<d ∧ r∈n.primeFactors ∧ r%24=13 ∧
      orderOf (4:ZMod r)=2*d ∧ r∣4^m+1 ∧ 127∣r+1) →
    2^m.primeFactors.card-1 ≤ (n.primeFactors.filter fun s =>
      43 ≤ s ∧ s%12=7 ∧ ¬s∣4^m+1 ∧ ¬s∣1+11^n.factorization 11 ∧ s≠127).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n up only e6 e4 h4 h20 h28 h7 no13 low h127 source h307
  let m := padicValNat 2 n/2
  have mo : Odd m := ⟨padicValNat 2 n/4,by dsimp [m]; omega⟩
  have ma : padicValNat 2 n=2*m := by dsimp [m]; omega
  have allPairs := pairs up only mo ma e4 h307
  by_cases found : ∃ d r : ℕ, d∣m ∧ Squarefree d ∧ 1<d ∧ r∈n.primeFactors ∧ r%24=13 ∧
      orderOf (4:ZMod r)=2*d ∧ r∣4^m+1 ∧ 127∣r+1
  · obtain ⟨d,r,dm,sf,one,rm,rr,ord,rd,dv⟩ := found
    obtain ⟨crt,large⟩ := donor_bound up only h4 e4 h307 no13 source rr rm dv
    apply le_trans (hA n up only e6 e4 h4 h20 h28 h7 no13 low h127 source h307 allPairs
      ⟨d,r,dm,sf,one,rm,rr,ord,rd,dv,crt,large⟩ ?_) (le_max_left A B)
    simpa only [and_true] using budget up only mo ma e4 h307 (fun _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
  · apply le_trans (hB n up only e6 e4 h4 h20 h28 h7 no13 low h127 source h307 allPairs found ?_) (le_max_right A B)
    apply budget up only mo ma e4 h307 (fun q => q≠127)
    rintro d dm sf one r rm rr ord rd s dv rfl
    exact found ⟨d,r,dm,sf,one,rm,rr,ord,rd,dv⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H2_R1
