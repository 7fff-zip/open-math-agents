import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1
import Mathlib

/-! Write e=v11(n)=2^t w with w odd. A prime p from the 11-component
whose successor has no odd prime aside from 11 must satisfy
p+1=2·11^(2^(t−2)u) for an odd u, and p divides 2^(4w)+1.
All these primes share this auxiliary seed with 17. Their exponents have
distinct positive odd multipliers, giving the quadratic cardinality bound.
All other odd core primes have different children outside both seeds,
and the two prescribed configurations ensure those children omit 7 and 13.

The parent is due to @ChristFollower873461 using the frontier searches
of @cristian-frunze and @aroth01, with configuration splitting after
@Kay0k1. The sharp dyadic reciprocity layer specializes @Acelogic's
ReciprocalDonor.layer in PR #56360, which credits @7fff-zip. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1
open Finset
open scoped Classical
set_option maxHeartbeats 1200000 in
/-- The sharp dyadic return layer specializes @Acelogic's reciprocal-donor argument to 11. -/
lemma layer {p e t w : ℕ} (pp : p.Prime) (p2 : p≠2) (de : e=2^t*w) (wo : Odd w)
    (pm : p%4=1) (gives : 11∣p+1) (gets : p∣11^e+1) :
    padicValNat 2 (p-1)=t+1 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have opp : (-1:ZMod p)≠1 := by
    intro h
    have z : (2:ZMod p)=0 := by linear_combination -h
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)))
  have ret : (p:ZMod 11) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ 11).mpr gives
    push_cast at eq; linear_combination eq
  have euler := legendreSym.eq_pow p (11:ℤ)
  have leg : legendreSym 11 (p:ℤ) = -1 := by
    have eq : legendreSym 11 (p:ℤ)=legendreSym 11 (-1) := by
      simp only [legendreSym,Int.cast_natCast,Int.cast_neg,Int.cast_one,ret]
    rw [eq,legendreSym.at_neg_one (by decide),ZMod.χ₄_nat_three_mod_four (by decide)]
  have reciproc := legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=11) pm (by decide)
  norm_num only [Nat.cast_ofNat] at reciproc
  rw [←reciproc,leg] at euler
  push_cast at euler
  let z := (11:ZMod p)^w
  have neg : z^(2^t)= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr gets
    push_cast at h
    dsimp [z]; rw [←pow_mul,mul_comm,←de]; exact eq_neg_of_add_eq_zero_left h
  have ord : orderOf z=2^(t+1) := orderOf_eq_prime_pow (neg ▸ opp)
    (by rw [pow_succ,pow_mul,neg]; simp)
  have nz : z≠0 := by intro h; rw [h,zero_pow (by positivity)] at neg; exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have lo : 2^(t+1)∣p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have hi : ¬2^(t+2)∣p-1 := by
    rintro ⟨v,hv⟩
    have half : p/2=2^(t+1)*v := by
      rw [show t+2=t+1+1 by omega,pow_succ,Nat.mul_right_comm (2^(t+1)) 2 v] at hv
      have := pp.two_le; omega
    have yes : z^(p/2)=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [half,ord]; exact dvd_mul_right _ _)
    have no : z^(p/2)= -1 := by dsimp [z]; rw [←pow_mul,mul_comm,pow_mul,←euler,wo.neg_one_pow]
    exact opp (no.symm.trans yes)
  have pos : p-1≠0 := by have := pp.one_lt; omega
  rw [padicValNat_dvd_iff_le pos] at lo hi
  omega

set_option maxHeartbeats 1200000 in
theorem terminal {p e t w k : ℕ} (pp : p.Prime) (p2 : p≠2) (t6 : 6≤t)
    (de : e=2^t*w) (wo : Odd w) (gets : p∣11^e+1) (pure : p+1=2*11^k) :
    ∃ u : ℕ, Odd u ∧ k=2^(t-2)*u ∧ p∣2^(4*w)+1 := by
  have pk : 0<k := by
    by_contra! h
    have zero : k=0 := Nat.eq_zero_of_le_zero h
    rw [zero,pow_zero,mul_one] at pure
    have := pp.one_lt
    omega
  have gives : 11∣p+1 := pure ▸ (dvd_pow_self 11 pk.ne').mul_left 2
  have epos : 0<e := de ▸ Nat.mul_pos (pow_pos (by decide) t) wo.pos
  have eEven : Even e := by rw [de]; exact (Even.pow_of_ne_zero (by decide : Even 2) (by omega : t≠0)).mul_right _
  obtain ⟨i,hi⟩ := eEven
  have pm : p%4=1 := by
    let : Fact p.Prime := ⟨pp⟩
    have eq := (ZMod.natCast_eq_zero_iff _ p).mpr gets
    push_cast at eq
    have sq : ((11:ZMod p)^i)^2= -(1:ZMod p)^2 := by
      rw [one_pow,←pow_mul,show i*2=e by omega]
      exact eq_neg_of_add_eq_zero_left eq
    have z := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' one_ne_zero sq
    obtain ⟨j,hj⟩ := pp.odd_of_ne_two p2
    omega
  have dy := layer pp p2 de wo pm gives gets
  have kEven : Even k := by
    by_contra h
    have odd := Nat.not_even_iff_odd.mp h
    have mod : (11^k)%4=3 := by
      have h1 : (11:ZMod 4)=-1 := by decide
      have out := odd.neg_one_pow (α:=ZMod 4)
      have v : (11:ZMod 4)^k=3 := by rw [h1,out]; decide
      exact (ZMod.natCast_eq_natCast_iff' _ 3 4).mp (by push_cast; exact v)
    have high : 8∣p-1 := by
      have lb : 3≤padicValNat 2 (p-1) := by omega
      exact (padicValNat_dvd_iff_le (p:=2) (show p-1≠0 by have := pp.one_lt; omega)).mpr lb
    omega
  have lte := padicValNat.pow_two_sub_one (x:=11) (by decide) (by decide) pk.ne' kEven
  have xbig : 1<11^k := one_lt_pow₀ (by decide) pk.ne'
  have eq : p-1=2*(11^k-1) := by omega
  rw [eq,padicValNat.mul (by decide) (by omega : 11^k-1≠0)] at dy
  rw [show padicValNat 2 2=1 by decide +kernel] at dy
  rw [show padicValNat 2 (11+1)=2 by decide +kernel,show padicValNat 2 (11-1)=1 by decide +kernel] at lte
  have v : k.factorization 2=t-2 := by
    rw [Nat.factorization_def _ Nat.prime_two]; omega
  let u := ordCompl[2] k
  have uo : Odd u := Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two pk.ne')
  have dk : k=2^(t-2)*u := by simpa only [u,v] using (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
  have ae : k*(4*w)=e*u := by
    have fac : 2^t = 2^(t-2)*4 := by
      calc
        2^t = 2^((t-2)+2) := congrArg (2^·) (by omega)
        _ = 2^(t-2)*4 := by rw [pow_add]; rfl
    rw [dk,de,fac]; ring
  have inv : (2:ZMod p)*11^k=1 := by
    have z := congrArg (fun a : ℕ => (a:ZMod p)) pure
    push_cast at z
    simpa using z.symm
  have minus : (11:ZMod p)^e= -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr gets
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have lift := congrArg (·^(4*w)) inv
  rw [mul_pow,←pow_mul,ae,pow_mul (11:ZMod p) e u,minus,uo.neg_one_pow,one_pow,mul_neg_one] at lift
  refine ⟨u,uo,dk,(ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast
  linear_combination -lift

lemma sum_odd_lower (S : Finset ℕ) (h : ∀ p∈S, Odd p) : S.card^2 ≤ ∑ p∈S,p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert b S prior ih =>
    have bv := h b (mem_insert_self _ _)
    have hh (p) (pm : p∈S) := h p (mem_insert_of_mem pm)
    have fm : Set.MapsTo (fun i : ℕ => i/2) S (Finset.range (b/2)) := by
      intro p pm
      obtain ⟨u,hu⟩ := hh p pm
      obtain ⟨v,hv⟩ := bv
      have lb := prior p pm
      apply mem_range.mpr; change p/2 < b/2; omega
    have inj : Set.InjOn (fun i : ℕ => i/2) S := by
      intro p pm q qm eq
      obtain ⟨u,hu⟩ := hh p pm
      obtain ⟨v,hv⟩ := hh q qm
      change p/2=q/2 at eq
      omega
    have sm := Finset.card_le_card_of_injOn _ fm inj
    rw [Finset.card_range] at sm
    have bn : b∉S := fun t => (prior b t).false
    rw [sum_insert bn,card_insert_of_notMem bn]
    obtain ⟨v,hv⟩ := bv
    have bmin : 2*S.card+1≤b := by omega
    nlinarith only [bmin,ih hh]

theorem quadratic_bound {w t : ℕ} (wo : Odd w) (t6 : 6≤t) (T : Finset ℕ) (U : ℕ → ℕ)
    (props : ∀ p∈T, p.Prime ∧ Odd (U p) ∧ p+1=2*11^(2^(t-2)*U p) ∧ p∣2^(4*w)+1) :
    3*2^(t-2)*T.card^2+4 ≤ 4*w := by
  classical
  let D := 2^(t-2)
  let N := 2^(4*w)+1
  have pos : 0<N := by dsimp [N]; positivity
  have f17 := Odd.nat_add_dvd_pow_add_pow (2^4:ℕ) 1 wo
  rw [one_pow,←pow_mul] at f17
  have seventeen : 17∉T := by
    intro v
    have eq := (props 17 v).2.2.1
    have loD : 16≤D := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t-2 by omega)
    have h1 := (props 17 v).2.1.pos
    have lg : 2≤D*U 17 := by nlinarith only [h1,loD,Nat.mul_le_mul_left D h1]
    have pow := Nat.pow_le_pow_right (by decide : 0<11) lg
    change 17+1=2*11^(D*U 17) at eq
    norm_num at pow; omega
  have sub : insert 17 T ⊆ N.primeFactors := by
    intro p pm
    rcases mem_insert.mp pm with rfl|pv
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num,f17,pos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨(props p pv).1,(props p pv).2.2.2,pos.ne'⟩
  have div := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd N)
  have cap := Nat.le_of_dvd pos div
  simp only [prod_insert seventeen,id] at cap
  have mapinj : Set.InjOn U T := by
    intro p pm q qm eq
    have a := (props p pm).2.2.1
    have b := (props q qm).2.2.1
    rw [eq] at a
    omega
  have odd : ∀ x∈T.image U, Odd x := by
    intro x hx; obtain ⟨p,pm,rfl⟩ := mem_image.mp hx; exact (props p pm).2.1
  have cost := sum_odd_lower _ odd
  rw [card_image_of_injOn mapinj,sum_image mapinj] at cost
  have point (p : ℕ) (pm : p∈T) : 2^(3*(D*U p))≤p := by
    have eq := (props p pm).2.2.1
    change p+1=2*11^(D*U p) at eq
    have le' := Nat.pow_le_pow_left (by decide : 8≤11) (D*U p)
    have pos' : 0<11^(D*U p) := by positivity
    rw [pow_mul]; change 8^(D*U p)≤p
    omega
  have prodBound := Finset.prod_le_prod' point
  rw [prod_pow_eq_pow_sum] at prodBound
  have exps : (∑ p∈T,3*(D*U p))=3*D*(∑ p∈T,U p) := by
    simp only [←Nat.mul_assoc,Finset.mul_sum]
  rw [exps] at prodBound
  have sPos : 0<∏ p∈T,p := Finset.prod_pos fun p pm => (props p pm).1.pos
  have compare : 2^(3*D*(∑ p∈T,U p)+4) ≤ 2^(4*w) := by
    rw [pow_add]
    change 17*(∏ p∈T,p)≤2^(4*w)+1 at cap
    norm_num; omega
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp compare
  change 3*D*T.card^2+4≤4*w
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _) ex

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem odd_part_large {p t w u : ℕ} (uo : Odd u) (wo : Odd w) (t6 : 6≤t)
    (ep : p+1=2*11^(2^(t-2)*u)) (dv : p∣2^(4*w)+1) : 1025≤w := by
  let k := 2^(t-2)*u
  change p+1=2*11^k at ep
  have kp : 0<k := Nat.mul_pos (by positivity) uo.pos
  have cut : 3*k≤4*w := by
    have pp := Nat.le_of_dvd (by positivity : 0<2^(4*w)+1) dv
    have left := Nat.pow_le_pow_left (by decide : 8≤11) k
    have side := Nat.pow_le_pow_right (by decide : 0<11) (show 1≤k by omega)
    have pow : 2^(3*k)≤2^(4*w) := by
      rw [pow_mul]; change 8^k≤2^(4*w)
      norm_num at side
      omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow
  by_contra! low
  have sixteen : 16∣k := (pow_dvd_pow 2 (by omega : 4≤t-2)).mul_right u
  obtain ⟨j,ej⟩ := sixteen
  obtain ⟨v,ev⟩ := wo
  have cover : ∀ z : Fin 85, ∀ b : Fin 512,
      ¬(2*11^(16*(z.val+1))-1)∣2^(4*(2*b.val+1))+1 := by decide +kernel
  let z : Fin 85 := ⟨j-1,by omega⟩
  let b : Fin 512 := ⟨v,by omega⟩
  have zk : 16*(z.val+1)=k := by dsimp [z]; omega
  have bw : 2*b.val+1=w := by dsimp [b]; omega
  have forbid := cover z b
  rw [zk,bw,←ep,Nat.add_sub_cancel] at forbid
  exact forbid dv

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

lemma floor_layer {p e t w : ℕ} (pp : p.Prime) (p2 : p≠2) (de : e=2^t*w)
    (gets : p∣11^e+1) : 2^(t+1)∣p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  let z := (11:ZMod p)^w
  have neg : z^(2^t)= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr gets
    push_cast at h; dsimp [z]; rw [←pow_mul,mul_comm,←de]; exact eq_neg_of_add_eq_zero_left h
  have opp : (-1:ZMod p)≠1 := by
    intro h
    have z : (2:ZMod p)=0 := by linear_combination -h
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)))
  have ord : orderOf z=2^(t+1) := orderOf_eq_prime_pow (neg ▸ opp) (by rw [pow_succ,pow_mul,neg]; simp)
  have nz : z≠0 := by intro h; rw [h,zero_pow (by positivity)] at neg; exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

open scoped Classical in
theorem allocation {n e t w : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (en : e=n.factorization 11)
    (de : e=2^t*w) (wo : Odd w) (t6 : 6≤t) (a4 : padicValNat 2 n%4=2) (h13 : 13∣n)
    (donor13 : ∃ h∈n.primeFactors, h%4=3 ∧ 13∣h+1 ∧ h≠11) :
    let C := (11^e+1).primeFactors.erase 2
    let T := C.filter fun p => ∃ k : ℕ, p+1=2*11^k
    (∀ p∈T, ∃ u : ℕ, Odd u ∧ p+1=2*11^(2^(t-2)*u) ∧ p∣2^(4*w)+1) ∧
    3*2^(t-2)*T.card^2+4≤4*w ∧
    (C\T).card ≤ (n.primeFactors.filter fun q => q%3=1 ∧ q≠7 ∧ q≠13 ∧ q≠11 ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣11^e+1).card ∧
    (∀ p∈C\T, ∃ q∈n.primeFactors, q%3=1 ∧ q≠7 ∧ q≠13 ∧ q≠11 ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣11^e+1 ∧ q∣p+1) := by
  classical
  intro C T
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨d11,simp'⟩ := simple_of_unique_repeated up.2.ne' only
  have h11 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),d11,up.2.ne'⟩
  obtain ⟨pk,bal⟩ := kernel_balance_one up h11 (by decide) simp'
  change ∀ p∈P,p.Prime ∧ p≠2 at pk
  rw [Nat.factorization_def n Nat.prime_two,←en] at bal
  obtain ⟨step,seed,uniq,no1,_,_,inc,no2⟩ := facts pk (prime_dvd_prime_pow (e:=e) (z:=11) (by norm_num)) bal
  have fc : 1+11^e=11^e+1 := Nat.add_comm _ _
  rw [fc] at inc no2
  have m5 := seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one a4)
  have mem {p : ℕ} (pm : p∈n.primeFactors) (p2 : p≠2) (p11 : p≠11) : p∈P := by
    simpa only [P,mem_filter,mem_erase,mem_singleton] using And.intro ⟨p2,pm⟩ p11
  have m13 := mem (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 13),h13,up.2.ne'⟩) (by decide) (by decide)
  obtain ⟨h,hm,h4,hd,h11'⟩ := donor13
  have mh := mem hm (by omega) h11'
  have source {p : ℕ} (pc : p∈C) : p∈P ∧ p.Prime ∧ p≠2 ∧ p∣11^e+1 ∧ p%4=1 ∧ 128<p := by
    obtain ⟨p2,pm⟩ := mem_erase.mp pc
    obtain ⟨pp,gets,_⟩ := Nat.mem_primeFactors.mp pm
    have f := floor_layer pp p2 de gets
    have div : 128∣p-1 := (pow_dvd_pow 2 (by omega : 7≤t+1)).trans f
    have pos := pp.one_lt
    have size := Nat.le_of_dvd (by omega : 0<p-1) div
    exact ⟨inc p pp p2 (by simp only [mem_singleton]; omega) gets,pp,p2,gets,by omega,by omega⟩
  have term (p : ℕ) (pt : p∈T) : ∃ u : ℕ, p.Prime ∧ Odd u ∧
      p+1=2*11^(2^(t-2)*u) ∧ p∣2^(4*w)+1 := by
    obtain ⟨pc,k,eq⟩ := mem_filter.mp pt
    obtain ⟨_,pp,p2,gets,_⟩ := source pc
    obtain ⟨u,uo,ku,dv⟩ := terminal pp p2 t6 de wo gets eq
    exact ⟨u,pp,uo,ku ▸ eq,dv⟩
  refine ⟨fun p pm => by obtain ⟨u,_,a⟩ := term p pm; exact ⟨u,a⟩,?_,?_⟩
  · let U (p : ℕ) := if h : p∈T then (term p h).choose else 1
    exact quadratic_bound wo t6 T U (fun p pm => by simpa only [U,dif_pos pm] using (term p pm).choose_spec)
  · let D := C\T
    let V := n.primeFactors.filter fun q => q%3=1 ∧ q≠7 ∧ q≠13 ∧ q≠11 ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣11^e+1
    have child (p : D) : ∃ q, q∈V ∧ q∣p.val+1 := by
      obtain ⟨pc,nt⟩ := mem_sdiff.mp p.2
      obtain ⟨pm,_,_,_,p4,large⟩ := source pc
      let y := (p.val+1)/2
      have yy : p.val+1=2*y := by dsimp [y]; omega
      have ne : ∃ q : ℕ,q.Prime ∧ q∣y ∧ q≠11 := by
        by_contra! no
        have pure := Nat.eq_prime_pow_of_unique_prime_dvd (show y≠0 by dsimp [y]; omega) (fun pr dv => no _ pr dv)
        exact nt (mem_filter.mpr ⟨pc,_,yy.trans (congrArg (2*·) pure)⟩)
      obtain ⟨q,qp,qy,q11⟩ := ne
      have q2 : q≠2 := by rintro rfl; dsimp [y] at qy; omega
      have qz : q∉({11}:Finset ℕ) := by simpa only [mem_singleton]
      have edge : q∣p.val+1 := yy ▸ qy.mul_left 2
      have qm := step q qp q2 qz p pm edge
      have z3 : q%3≠0 := by
        intro z
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero z)
        subst q
        have peq := uniq 3 (by decide) (by decide) (by decide) p pm 5 m5 edge (by decide)
        omega
      have z5 : q≠5 := fun eq => no1 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one a4) p pm (eq ▸ edge)
      have zmod : q%3≠2 := fun v => z5 (uniq 3 (by decide) (by decide) (by decide) q qm 5 m5 (by omega) (by decide))
      have q7 : q≠7 := by
        rintro rfl
        have eq := uniq 7 (by decide) (by decide) (by decide) p pm 13 m13 edge (by decide)
        omega
      have q13 : q≠13 := by
        rintro rfl
        have eq := uniq 13 (by decide) (by decide) (by decide) p pm h mh edge hd
        omega
      exact ⟨q,mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp qm).1,by omega,q7,q13,q11,
        fun d => no1 q qp q2 qz d p pm edge,fun d => no2 q qp q2 qz d p pm edge⟩,edge⟩
    choose Q hs using child
    let f : D → V := fun p => ⟨Q p,(hs p).1⟩
    have inj : Function.Injective f := by
      intro p r eq
      have v : Q p=Q r := congrArg Subtype.val eq
      have ⟨qmem,q3,_,_,q11,_⟩ := mem_filter.mp (hs p).1
      exact Subtype.ext (uniq (Q p) (Nat.prime_of_mem_primeFactors qmem) (by omega) (by simpa only [mem_singleton]) p
        (source (mem_sdiff.mp p.2).1).1 r (source (mem_sdiff.mp r.2).1).1 (hs p).2 (v ▸ (hs r).2))
    constructor
    · simpa only [Fintype.card_coe,D,V] using Fintype.card_le_of_injective f inj
    · intro p pm
      let x : D := ⟨p,pm⟩
      obtain ⟨qm,q3,q7,q13,q11,qb,qc⟩ := mem_filter.mp (hs x).1
      exact ⟨Q x,qm,q3,q7,q13,q11,qb,qc,(hs x).2⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    64∣n.factorization 11 → padicValNat 2 n%4=2 →
    padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 → 13∣n → ¬31∣n →
    (∃ C ∈ ([{7,13,103,241,967,1933},{7,13,127,241,571,967}] : List (Finset ℕ)),
      ∀ p ∈ C, p∣n) →
    let e := n.factorization 11
    let t := e.factorization 2
    let w := e / 2^t
    let C := (11^e+1).primeFactors.erase 2
    let T := C.filter fun p => ∃ k : ℕ, p+1=2*11^k
    let V := n.primeFactors.filter fun q => q%3=1 ∧ q≠7 ∧ q≠13 ∧ q≠11 ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣11^e+1
    T.Nonempty → 1025≤w →
    (∀ p∈T, ∃ u : ℕ, Odd u ∧ p+1=2*11^(2^(t-2)*u) ∧ p∣2^(4*w)+1) →
    3*2^(t-2)*T.card^2+4≤4*w →
    (C\T).card≤V.card → (∀ p∈C\T, ∃ q∈V,q∣p+1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    64∣n.factorization 11 → padicValNat 2 n%4=2 →
    padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 → 13∣n → ¬31∣n →
    (∃ C ∈ ([{7,13,103,241,967,1933},{7,13,127,241,571,967}] : List (Finset ℕ)),
      ∀ p ∈ C, p∣n) →
    let e := n.factorization 11
    let C := (11^e+1).primeFactors.erase 2
    let T := C.filter fun p => ∃ k : ℕ, p+1=2*11^k
    let V := n.primeFactors.filter fun q => q%3=1 ∧ q≠7 ∧ q≠13 ∧ q≠11 ∧
      ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣11^e+1
    T=∅ → C.card≤V.card → (∀ p∈C, ∃ q∈V,q∣p+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n up only h64 a4 a20 a28 h13 n31 families
  let e := n.factorization 11
  let t := e.factorization 2
  let w := e/2^t
  let C := (11^e+1).primeFactors.erase 2
  let T := C.filter fun p => ∃ k : ℕ, p+1=2*11^k
  let V := n.primeFactors.filter fun q => q%3=1 ∧ q≠7 ∧ q≠13 ∧ q≠11 ∧
    ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣11^e+1
  have pos : 0<e := by
    have d := ((only 11).mpr rfl).2.2
    have h := (show Nat.Prime 11 by norm_num).pow_dvd_iff_le_factorization up.2.ne' |>.mp d
    change 2≤e at h
    omega
  have t6 : 6≤t := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp h64
  have wo : Odd w := Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two pos.ne')
  have de : e=2^t*w := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have donor : ∃ h∈n.primeFactors,h%4=3 ∧ 13∣h+1 ∧ h≠11 := by
    obtain ⟨F,mem,parts⟩ := families
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨103,Nat.mem_primeFactors.mpr ⟨by norm_num,parts 103 (by decide),up.2.ne'⟩,by decide,by decide,by decide⟩
    · exact ⟨571,Nat.mem_primeFactors.mpr ⟨by norm_num,parts 571 (by decide),up.2.ne'⟩,by decide,by decide,by decide⟩
  have ⟨term,cost,num,edges⟩ := allocation up only (show e=n.factorization 11 from rfl) de wo t6 a4 h13 donor
  have all : ∀ p∈C\T,∃ q∈V,q∣p+1 := by
    intro p pm
    obtain ⟨q,qm,q3,q7,q13,q11,qb,qc,dv⟩ := edges p pm
    exact ⟨q,mem_filter.mpr ⟨qm,q3,q7,q13,q11,qb,qc⟩,dv⟩
  change (C\T).card≤V.card at num
  by_cases ne : T.Nonempty
  · obtain ⟨p,pm⟩ := ne
    obtain ⟨u,uo,ep,dv⟩ := term p pm
    have large := odd_part_large uo wo t6 ep dv
    exact (hA n up only h64 a4 a20 a28 h13 n31 families ⟨p,pm⟩ large term cost num all).trans (le_max_left A B)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    rw [empty,Finset.sdiff_empty] at num all
    exact (hB n up only h64 a4 a20 a28 h13 n31 families empty num all).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1
