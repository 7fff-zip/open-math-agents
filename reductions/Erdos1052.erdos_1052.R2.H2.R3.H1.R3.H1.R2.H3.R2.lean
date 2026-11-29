import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-! The two Aurifeuillian factors of 2^(4s+2)+1 are 2z²−2z+1 and
2z²+2z+1, where z=2^s. Partitioning the balance at these factors
assigns an odd divisor of the core to each. When s≥28 and z≥4(c+1),
both divisors are greater than one.

For an odd prime-square core other than 25, both divisors must equal
the prime. The dyadic intervals for their outputs force a contradiction.
This bounds the whole seed in that family. A separate count of charged
prime factors rules out the cores 7^(4k+2) at every positive exponent.
The registered residual bounds are for the two factors separately.
The source partition and the cubic obstruction come from the merged
reduction in PR #49716. -/
namespace SeedHalves
open Finset LeafArithmetic


theorem seed_split (s:ℕ) :
    2^(4*s+2)+1=(2*((2^s)*((2^s)-1))+1)*(2*(2^s)*(2^s)+2*(2^s)+1) := by
  have e:4*s+2=s+s+s+s+2:=by omega
  rw [e,pow_add,pow_add,pow_add,pow_add]
  have pos:0<(2:ℕ)^s:=by positivity
  generalize (2:ℕ)^s=z at *
  cases z with
  | zero => omega
  | succ z => simp <;> ring

theorem source_le {P:Finset ℕ} {F M:ℕ} (pos:∀p∈P,0<p)
    (eq:F*(∏p∈P,(p+1))=M*(∏p∈P,p)) : F ≤ M :=
  Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F
    (prod_le_prod' (fun p (_:p∈P)=>Nat.le_succ p))).trans_eq eq) (prod_pos pos)

theorem larger_pure {P:Finset ℕ} {F j:ℕ} (pos:∀p∈P,0<p) (hf:1<F) (odd:¬2∣F)
    (eq:F*(∏p∈P,(p+1))=2^j*(∏p∈P,p)) : F+1 ≤ 2^j := by
  have h:=source_le pos eq
  by_contra! no
  have e:F=2^j:=by omega
  by_cases z:j=0
  · simp [z] at e; omega
  exact odd (e ▸ dvd_pow_self 2 z)

/-- Factoring a source also factors its output. If the output is a power
of two, each nontrivial odd source factor must increase by at least one. -/
theorem composite_cost {S:Finset ℕ} {x y j:ℕ}
    (pr:∀p∈S,p.Prime ∧ 2<p) (hx:1<x) (hy:1<y) (odd:¬2∣x*y)
    (eq:x*y*(∏p∈S,(p+1))=2^j*(∏p∈S,p)) : (x+1)*(y+1) ≤ 2^j := by
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source _ _ _ _ pr eq
  have ls:L⊆S:=un ▸ subset_union_left
  have rs:R⊆S:=un ▸ subset_union_right
  obtain ⟨i,_,ci⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (show C∣2^j from ⟨D,cd.symm⟩)
  obtain ⟨k,_,dk⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (show D∣2^j from ⟨C,by rw [←cd,mul_comm]⟩)
  have xl:=larger_pure (fun p h=>(pr p (ls h)).1.pos) hx (fun d=>odd (dvd_mul_of_dvd_left d _)) (ci ▸ left)
  have yl:=larger_pure (fun p h=>(pr p (rs h)).1.pos) hy (fun d=>odd (dvd_mul_of_dvd_right d _)) (dk ▸ right)
  rw [←cd,ci,dk]
  exact Nat.mul_le_mul xl yl

/-- The smaller half would have to be prime. Removing that prime leaves
the cubic source 2^s(2^s−1)+1, which also needs an odd output factor. -/
theorem lower_needs_odd {s j:ℕ} {S:Finset ℕ} (large:28 ≤ s) (pr:∀p∈S,p.Prime ∧ 2<p)
    (cap:(∏p∈S,(p+1))<2*(∏p∈S,p))
    (eq:(2*((2^s)*((2^s)-1))+1)*(∏p∈S,(p+1))=2^j*(∏p∈S,p)) : False := by
  let z:=(2:ℕ)^s
  let A:=(2*(z*(z-1))+1)
  change A*_=_ at eq
  have zp:3 ≤ z:= (by decide : 3 ≤ 2^28).trans (Nat.pow_le_pow_right (by decide) large)
  have num:A+2*z=2*z*z+1 := by
    dsimp [A]
    have e:=Nat.sub_add_cancel (show 1 ≤ z by omega)
    nlinarith only [congrArg (z*·) e]
  have sq:2^(s+s)=z*z:=(pow_add _ _ _)
  have mid:2^(s+s+1)=2*z*z:=by rw [pow_succ,sq]; ring
  have a2:z*z<A:=by nlinarith only [num,zp, Nat.mul_le_mul_right z zp]
  have ao:¬2∣A := by dsimp [A]; omega
  have low:=source_le (fun p h=>(pr p h).1.pos) eq
  have up:2^j<2*A:=by
    have h:=Nat.mul_lt_mul_of_pos_left cap (show 0<A by omega)
    rw [eq] at h
    exact Nat.lt_of_mul_lt_mul_right (by convert h using 1 <;> ring)
  have je:j=s+s+1 := by
    by_cases le:j ≤ s+s
    · have v:=(Nat.pow_le_pow_right (by decide : 0<2) le)
      rw [sq] at v
      omega
    by_contra ne
    have v:=Nat.pow_le_pow_right (by decide : 0<2) (show s+s+1+1 ≤ j by omega)
    rw [pow_succ,mid] at v
    omega
  have prime:A.Prime := by
    by_contra no
    obtain ⟨x,⟨y,xy⟩,hx,lt⟩:= (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp no
    have hy:1<y := by
      by_contra! bad
      interval_cases y <;> simp only [mul_zero,mul_one] at xy <;> omega
    have cost:=composite_cost pr hx hy (xy ▸ ao) (xy ▸ eq)
    rw [je,mid] at cost
    have small:x+y ≤ 2*z := by nlinarith only [num,xy,cost]
    have sqsum:=Nat.pow_le_pow_left small 2
    have amgm:4*(x*y) ≤ (x+y)^2 := by
      zify
      nlinarith only [sq_nonneg ((x:ℤ)-y)]
    nlinarith only [amgm,sqsum,xy,a2]
  have mem:A∈S := by
    have d : A∣2^j*(∏p∈S,p) := eq ▸ dvd_mul_right _ _
    have no : ¬A∣2^j := by
      intro h
      have h2: A=2 := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h)
      exact ao (by rw [h2])
    obtain ⟨p,hp,h⟩:=(prime.prime.dvd_finsetProd_iff _).mp ((prime.dvd_mul.mp d).resolve_left no)
    exact (Nat.prime_dvd_prime_iff_eq prime (pr p hp).1).mp h ▸ hp
  have rm:=eq
  rw [←mul_prod_erase S (fun p=>p+1) mem,←mul_prod_erase S (fun p=>p) mem,je,pow_succ] at rm
  have e:(A+1)*(∏p∈S.erase A,(p+1))=(2^(s+s)*2)*(∏p∈S.erase A,p) :=
    Nat.eq_of_mul_eq_mul_left prime.pos (by linear_combination rm)
  have shift:A+1=2*(z*(z-1)+1):=by dsimp [A]; ring
  rw [shift] at e
  exact cubic_needs_odd_factor (m:=s+s) large (fun p h=>pr p (mem_of_mem_erase h))
    (cap_subset (erase_subset _ _) (fun p h=>(pr p h).1.pos) cap)
    (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (by change 2*((z*(z-1)+1)*_)=_; linear_combination e))
end SeedHalves

namespace SeedHalves
open Finset LeafArithmetic


theorem core_le {c:ℕ} (hc:0<c) : c ≤ (∏u∈(c).primeFactors,(1+u^(c).factorization u)) := by
  calc c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
       _ ≤ (∏u∈(c).primeFactors,(1+u^(c).factorization u)) := prod_le_prod' fun p (_:p∈c.primeFactors)=>by omega

theorem core_lt {c:ℕ} (hc:1<c) : c<(∏u∈(c).primeFactors,(1+u^(c).factorization u)) := by
  calc c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self (by omega)).symm
       _ < (∏u∈(c).primeFactors,(1+u^(c).factorization u)) := prod_lt_prod_of_nonempty
           (fun p hp=>pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
           (fun p (_:p∈c.primeFactors)=>by omega)
           (Nat.nonempty_primeFactors.mpr hc)


theorem total_eq (s:ℕ) : (2^(2*s+1))=2*(2^s)*(2^s) := by
  rw [show 2*s+1=s+s+1 by omega,pow_succ,pow_add]; ring

theorem total_sq (s:ℕ) : 2^(4*s+2)=((2^(2*s+1)))^2 := by
  rw [←pow_mul]; congr 1; omega

theorem lower_sum (s:ℕ) : (2*((2^s)*((2^s)-1))+1)+2*2^s=(2^(2*s+1))+1 := by
  rw [total_eq]
  have e:=Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide))
  nlinarith only [congrArg ((2^s)*·) e]

/-- For a large exponent the two source factors must have nontrivial odd
parts in their outputs. Their odd parts multiply to a divisor of the core. -/
theorem split_exists {s c:ℕ} {S:Finset ℕ} (large:28 ≤ s) (gap:4*(c+1) ≤ 2^s)
    (odd:Odd c) (pr:∀p∈S,p.Prime ∧ 2<p)
    (bal:((2^(4*s+2)+1)*(∏u∈(c).primeFactors,(1+u^(c).factorization u)))*(∏p∈S,(p+1))=
      (2*2^(4*s+2)*c)*(∏p∈S,p)) : (
  let small:=(2*((2^s)*((2^s)-1))+1)
  let big:=(2*(2^s)*(2^s)+2*(2^s)+1)
  ∃L R:Finset ℕ,∃i j d e:ℕ, Odd d ∧ Odd e ∧ 1<d ∧ 1<e ∧ d*e∣c ∧
    (∀p∈L,p.Prime ∧ 2<p) ∧ (∀p∈R,p.Prime ∧ 2<p) ∧
    small*(∏p∈L,(p+1))=(2^i*d)*(∏p∈L,p) ∧ big*(∏p∈R,(p+1))=(2^j*e)*(∏p∈R,p) ∧
    (∏p∈L,(p+1))<2*(∏p∈L,p) ∧ (∏p∈R,(p+1))<2*(∏p∈R,p) ∧
    ((2^i*d)*(2^j*e))*(∏u∈(c).primeFactors,(1+u^(c).factorization u)) ≤ (2*((2^(2*s+1)))^2)*c) := by
  let A:=(2*((2^s)*((2^s)-1))+1)
  let B:=(2*(2^s)*(2^s)+2*(2^s)+1)
  let U:=(∏u∈(c).primeFactors,(1+u^(c).factorization u))
  let T:=(2^(2*s+1))
  have eq:=bal
  rw [seed_split,total_sq] at eq
  change (A*B)*U*(∏p∈S,(p+1))=(2*T^2*c)*(∏p∈S,p) at eq
  have core:c ≤ U:=core_le odd.pos
  have src:(T^2+1)*U*(∏p∈S,(p+1))=(2*T^2*c)*(∏p∈S,p):=by simpa only [total_sq] using bal
  have less:T^2*c<(T^2+1)*U:=lt_of_lt_of_le (by nlinarith only [odd.pos] : T^2*c<(T^2+1)*c) (Nat.mul_le_mul_left _ core)
  have cap:(∏p∈S,(p+1))<2*(∏p∈S,p):=by
    have pos:0<∏p∈S,p:=prod_pos (fun p h=>(pr p h).1.pos)
    by_contra! bad
    have v:=Nat.mul_le_mul_left ((T^2+1)*U) bad
    have q:=Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏p∈S,p) by positivity)
    nlinarith only [v,q,src]
  obtain ⟨P,Q,_,pq,M,N,mn,hP,hQ⟩:=partition_source S (A*B) U _ pr eq
  have ps:P⊆S:=pq ▸ subset_union_left
  have qs:Q⊆S:=pq ▸ subset_union_right
  obtain ⟨L,R,_,lr,V,W,vw,hL,hR⟩:=partition_source P A B _ (fun p h=>pr p (ps h)) hP
  have ls:L⊆S:=(show L⊆P from lr ▸ subset_union_left).trans ps
  have rs:R⊆S:=(show R⊆P from lr ▸ subset_union_right).trans ps
  have lc:=cap_subset ls (fun p h=>(pr p h).1.pos) cap
  have rc:=cap_subset rs (fun p h=>(pr p h).1.pos) cap
  have all:V*W*N=2*T^2*c:=by rw [vw,mn]
  have tp:0<T:=by dsimp [T]; positivity
  have cpos:=odd.pos
  have nz:V*W*N≠0:=all ▸ (by positivity)
  have vp:V≠0:=fun h=>nz (by simp [h])
  have wp:W≠0:=fun h=>nz (by simp [h])
  have vo:=Nat.ordProj_mul_ordCompl_eq_self V 2
  have wo:=Nat.ordProj_mul_ordCompl_eq_self W 2
  let d:=ordCompl[2] V
  let e:=ordCompl[2] W
  change 2^(V.factorization 2)*d=V at vo
  change 2^(W.factorization 2)*e=W at wo
  have od:Odd d:=by have h:=Nat.not_dvd_ordCompl Nat.prime_two vp; change ¬2∣d at h; exact Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using h)
  have oe:Odd e:=by have h:=Nat.not_dvd_ordCompl Nat.prime_two wp; change ¬2∣e at h; exact Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using h)
  have mult:d*e∣c := by
    have f:=congrArg (fun n:ℕ=>ordCompl[2] n) all
    change ordCompl[2] (V*W*N)=ordCompl[2] (2*T^2*c) at f
    rw [show 2*T^2=2^(4*s+2+1) by rw [pow_succ 2 (4*s+2),total_sq]; exact mul_comm ..,
      Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr (by obtain ⟨k,hk⟩:=odd; omega)),
      Nat.ordCompl_mul,Nat.ordCompl_mul] at f
    exact ⟨_,f.symm⟩
  have dl:1<d := by
    by_contra! h
    have one:d=1:=by have:=od.pos; omega
    have v:V=2^(V.factorization 2):=by simpa [one] using vo.symm
    exact lower_needs_odd large (fun p h=>pr p (ls h)) lc (v ▸ hL)
  have bound:V*W*U ≤ 2*T^2*c := (Nat.mul_le_mul_left _ (source_le (fun p h=>(pr p (qs h)).1.pos) hQ)).trans_eq all
  have er:1<e := by
    by_contra! h
    have one:e=1:=by have:=oe.pos; omega
    have w:W=2^(W.factorization 2):=by simpa [one] using wo.symm
    have tb:T<B := by dsimp [T,B]; rw [total_eq]; omega
    have big:=tb.trans_le (source_le (fun p h=>(pr p (rs h)).1.pos) hR)
    have exp:2*s+1<W.factorization 2 := by
      rw [w] at big; exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp big
    have twice:=Nat.pow_le_pow_right (by decide : 0<2) (show 2*s+1+1 ≤ W.factorization 2 by omega)
    rw [pow_succ,←w] at twice
    change T*2 ≤ W at twice
    have cost:=Nat.le_of_dvd cpos mult
    have cc:1<c:=by have :=Nat.le_mul_of_pos_right d oe.pos; omega
    have strong:c+1 ≤ U:=core_lt cc
    have av:=source_le (fun p h=>(pr p (ls h)).1.pos) hL
    have small: (A*(T*2))*(c+1) ≤ (2*T^2)*c:=(Nat.mul_le_mul (Nat.mul_le_mul av twice) strong).trans bound
    have cancel:(2*T)*(A*(c+1)) ≤ (2*T)*(T*c):=by nlinarith only [small]
    have cut:A*(c+1) ≤ T*c:=Nat.le_of_mul_le_mul_left cancel (by positivity)
    let z:=2^s
    have l:A+2*z=T+1 := lower_sum s
    have t:T=2*z*z:= total_eq s
    have g:4*(c+1) ≤ z:=gap
    have zz:=Nat.mul_le_mul_left z g
    nlinarith only [cut,l,t,congrArg (·*c) l,zz,g,cpos]
  exact ⟨L,R,_,_,d,e,od,oe,dl,er,mult,(fun p h=>pr p (ls h)),(fun p h=>pr p (rs h)),
    vo.symm ▸ hL,wo.symm ▸ hR,lc,rc,by rwa [vo,wo]⟩
end SeedHalves

namespace SeedHalves
open Finset LeafArithmetic

theorem band_excludes_odd {s p k:ℕ} (large:4*(p+1) ≤ 2^s) (hp:1<p) (odd:Odd p)
    (lo:(2*((2^s)*((2^s)-1))+1) ≤ 2^k*p) (hi:2^k*p ≤ (2*(2^s)*(2^s)+2*(2^s)+1)) : False := by
  let z:=2^s
  let T:=(2^(2*s+1))
  let v:=(2:ℕ)^k
  have a:(2*(z*(z-1))+1)+2*z=T+1:=lower_sum s
  have b:(2*z*z+2*z+1)=T+2*z+1:=by rw [show T=2*z*z from total_eq s]
  have t:T=2*z*z:=total_eq s
  change (2*(z*(z-1))+1) ≤ v*p at lo
  change v*p ≤ (2*z*z+2*z+1) at hi
  change 4*(p+1) ≤ z at large
  have vp:0<v:=by dsimp [v]; positivity
  have near:2*z+1<v:=by
    by_contra! bad
    have m:=Nat.mul_le_mul_right p bad
    have n:=Nat.mul_le_mul_left z large
    nlinarith only [lo,a,t,m,n,large,hp]
  have ksmall:k ≤ 2*s+1 := by
    by_contra! h
    have e:=Nat.pow_le_pow_right (by decide : 0<2) (show 2*s+1+1 ≤ k by omega)
    rw [pow_succ] at e
    change T*2 ≤ v at e
    have low:=Nat.le_mul_of_pos_right v (by omega : 0<p)
    have zg:2*z+1<T:=by nlinarith only [t,large,hp,Nat.mul_le_mul_right z (show 2 ≤ z by omega)]
    omega
  let q:=(2:ℕ)^(2*s+1-k)
  have exactT:v*q=T:=by dsimp [v,q,T]; rw [←pow_add,show k+(2*s+1-k)=2*s+1 by omega]
  have pq:p=q := by
    rcases lt_trichotomy p q with lt|e|gt
    · have jump:=Nat.mul_le_mul_left v (show p+1 ≤ q by omega)
      rw [mul_add,mul_one,exactT] at jump
      omega
    · exact e
    · have jump:=Nat.mul_le_mul_left v (show q+1 ≤ p by omega)
      rw [mul_add,mul_one,exactT] at jump
      omega
  have zexp:2*s+1-k≠0 := by intro h; simp [q,h] at pq; omega
  have even:2∣p:=pq ▸ dvd_pow_self 2 zexp
  obtain ⟨u,hu⟩:=odd
  omega

theorem amount_lt {P:Finset ℕ} {F M:ℕ} (pr:∀p∈P,0<p) (f:0<F)
    (eq:F*(∏p∈P,(p+1))=M*(∏p∈P,p)) (cap:(∏p∈P,(p+1))<2*(∏p∈P,p)) : M<2*F := by
  have e:=Nat.mul_lt_mul_of_pos_left cap f
  rw [eq] at e
  exact Nat.lt_of_mul_lt_mul_right (by convert e using 1 <;> ring)

theorem five_three {P:Finset ℕ} {F p k:ℕ} (pp:p.Prime) (n3:p≠3) (n5:p≠5)
    (pr:∀q∈P,q.Prime ∧ 2<q) (div:5∣F)
    (eq:F*(∏q∈P,(q+1))=(2^k*p)*(∏q∈P,q)) : 8*F ≤ 5*(2^k*p) := by
  have feed (q:ℕ) (qp:q.Prime) (q2:q≠2) (ne:p≠q) (d:q∣F*(∏q∈P,(q+1))) : q∈P := by
    rw [eq] at d
    have n:¬q ∣ 2^k*p := by
      intro h
      rcases qp.dvd_mul.mp h with h|h
      · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h))
      · exact ne (((Nat.prime_dvd_prime_iff_eq qp pp).mp h).symm)
    obtain ⟨x,hx,qx⟩:=(qp.prime.dvd_finsetProd_iff _).mp ((qp.dvd_mul.mp d).resolve_left n)
    exact (Nat.prime_dvd_prime_iff_eq qp (pr x hx).1).mp qx ▸ hx
  have f5:=feed 5 (by decide) (by decide) n5 (dvd_mul_of_dvd_left div _)
  have f3:=feed 3 Nat.prime_three (by decide) n3 (dvd_mul_of_dvd_right ((by decide : 3∣5+1).trans (dvd_prod_of_mem (fun q=>q+1) f5)) _)
  let R:=P\{3,5}
  have sub:({3,5}:Finset ℕ)⊆P:=by
    intro q h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact f3
    · exact f5
  have un:({3,5}:Finset ℕ)∪R=P:=union_sdiff_of_subset sub
  have dis:Disjoint ({3,5}:Finset ℕ) R:=disjoint_left.mpr (fun _ h hr=>(mem_sdiff.mp hr).2 h)
  have e:=eq
  rw [←un,prod_union dis,prod_union dis] at e
  norm_num at e
  have pos:0<∏q∈R,q:=prod_pos (fun q h=>(pr q (mem_sdiff.mp h).1).1.pos)
  have inc:(∏q∈R,q) ≤ ∏q∈R,(q+1):=prod_le_prod' (fun q _=>Nat.le_succ q)
  have m:=Nat.mul_le_mul_left (24*F) inc
  have f:(8*F)*(∏q∈R,q) ≤ (5*(2^k*p))*(∏q∈R,q):=by nlinarith only [m,e]
  exact Nat.le_of_mul_le_mul_right f pos

theorem prime_square_excluded {s p:ℕ} (pp:p.Prime) (odd:Odd p) (n3:p≠3) (n5:p≠5)
    (large:4*(p^2+1) ≤ 2^s) (pair:(
  let small:=(2*((2^s)*((2^s)-1))+1)
  let big:=(2*(2^s)*(2^s)+2*(2^s)+1)
  ∃L R:Finset ℕ,∃i j d e:ℕ, Odd d ∧ Odd e ∧ 1<d ∧ 1<e ∧ d*e∣(p^2) ∧
    (∀p∈L,p.Prime ∧ 2<p) ∧ (∀p∈R,p.Prime ∧ 2<p) ∧
    small*(∏p∈L,(p+1))=(2^i*d)*(∏p∈L,p) ∧ big*(∏p∈R,(p+1))=(2^j*e)*(∏p∈R,p) ∧
    (∏p∈L,(p+1))<2*(∏p∈L,p) ∧ (∏p∈R,(p+1))<2*(∏p∈R,p) ∧
    ((2^i*d)*(2^j*e))*(∏u∈((p^2)).primeFactors,(1+u^((p^2)).factorization u)) ≤ (2*((2^(2*s+1)))^2)*(p^2))) : False := by
  obtain ⟨Lset,Rset,iL,iR,dL,dR,odL,odR,costL,costR,divLR,prL,prR,eqL,eqR,capL,capR,joint⟩:=pair
  let z:=2^s
  let T:=(2^(2*s+1))
  let A:=(2*(z*(z-1))+1)
  let B:=(2*z*z+2*z+1)
  have t:T=2*z*z:=total_eq s
  have al:A+2*z=T+1:=lower_sum s
  have bu:B=T+2*z+1:=by rw [t]
  have zp:4*(p^2+1) ≤ z:=large
  have pp2:=pp.two_le
  have sm:p ≤ p^2:=by simpa [pow_two] using Nat.le_mul_of_pos_right p pp.pos
  have ze:4*(p+1) ≤ z:=by omega
  have ap:0<A:=by dsimp [A]; positivity
  have bp:0<B:=by dsimp [B]; positivity
  have ab:A ≤ B:=by omega
  have cd:=divLR
  have dl:=costL
  have er:=costR
  have ct:=Nat.le_of_dvd (pow_pos pp.pos 2) cd
  have same (x y:ℕ) (x1:1<x) (y1:1<y) (dv:x*y∣p^2) : x=p := by
    obtain ⟨k,hk,eq⟩:=(Nat.dvd_prime_pow pp).mp ((dvd_mul_right x y).trans dv)
    have c:=Nat.le_of_dvd (pow_pos pp.pos 2) dv
    have gt:=Nat.mul_lt_mul_of_pos_left y1 (by omega : 0<x)
    interval_cases k <;> simp_all only [pow_zero,pow_one,mul_one] <;> omega
  have d:=same _ _ dl er cd
  have e:=same _ _ er dl (by rwa [mul_comm dR dL])
  have l:=eqL
  have r:=eqR
  rw [d] at l
  rw [e] at r
  have ll:=source_le (fun q h=>(prL q h).1.pos) l
  have rr:=source_le (fun q h=>(prR q h).1.pos) r
  have lu:=amount_lt (fun q h=>(prL q h).1.pos) ap l capL
  have ru:=amount_lt (fun q h=>(prR q h).1.pos) bp r capR
  change A ≤ _ at ll
  change B ≤ _ at rr
  change _<2*A at lu
  change _<2*B at ru
  have ij:iL=iR := by
    rcases lt_trichotomy iL iR with h|h|h
    · have v:=Nat.pow_le_pow_right (by decide : 0<2) (show iL+1 ≤ iR by omega)
      rw [pow_succ] at v
      have m:=Nat.mul_le_mul_right p v
      exact (band_excludes_odd ze pp.one_lt odd ll (by change 2^iL*p ≤ B; nlinarith only [m,ru])).elim
    · exact h
    · have v:=Nat.pow_le_pow_right (by decide : 0<2) (show iR+1 ≤ iL by omega)
      rw [pow_succ] at v
      have m:=Nat.mul_le_mul_right p v
      exact (band_excludes_odd ze pp.one_lt odd (ab.trans rr) (by change 2^iR*p ≤ B; nlinarith only [m,lu,ab])).elim
  let M:=2^iR*p
  rw [ij] at l
  have f5:5∣2^(4*s+2)+1:=by
    apply Nat.dvd_of_mod_eq_zero
    have per (h:ℕ):(2:ℕ)^(4*h)%5=1:=by
      rw [pow_mul]
      induction h with
      | zero => decide
      | succ s ih => rw [pow_succ,Nat.mul_mod,ih]; decide
    rw [pow_add,Nat.add_mod,Nat.mul_mod,per]; decide
  rw [seed_split] at f5
  have cost:8*A ≤ 5*M:=by
    rcases (by decide : Nat.Prime 5).dvd_mul.mp f5 with lo|hi
    · exact five_three pp n3 n5 prL lo l
    · exact (Nat.mul_le_mul_left 8 ab).trans (five_three pp n3 n5 prR hi r)
  have budget:=joint
  rw [d,e,ij] at budget
  change M*M*(∏u∈((p^2)).primeFactors,(1+u^((p^2)).factorization u)) ≤ 2*T^2*p^2 at budget
  have low:=core_le (pow_pos pp.pos 2)
  have sq:M*M ≤ 2*T^2:=Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (M*M) low).trans budget) (pow_pos pp.pos 2)
  have big:3*T ≤ 2*M := by
    have high:16 ≤ z:=by nlinarith only [zp,pp2,Nat.pow_le_pow_left pp2 2]
    have v:=Nat.mul_le_mul_left z high
    nlinarith only [t,al,cost,v]
  have ss:=Nat.pow_le_pow_left big 2
  have tp:0<T:=by dsimp [T]; positivity
  nlinarith only [ss,sq,sq_pos_of_pos tp]
end SeedHalves

namespace SeedHalves
open Finset Polynomial LeafArithmetic


/-- Keep the prime factors of the fixed unitary divisor sum in the balance. -/
theorem joint_weight {a c : ℕ} {S : Finset ℕ} (ha:0<a) (hc:Odd c)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (balance:(∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))
      = (2*(2^a*c))*(∏p∈S,p)) :
    let w := fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
    (2^a+1).primeFactorsList.countP w + ((∏u∈(c).primeFactors,(1+u^(c).factorization u))).primeFactorsList.countP w ≤ c.primeFactorsList.countP w + 1 := by
  classical
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  change (2^a+1).primeFactorsList.countP w + ((∏u∈(c).primeFactors,(1+u^(c).factorization u))).primeFactorsList.countP w ≤ _
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have hU : U≠0 := prod_ne_zero_iff.mpr (fun _ _=>by omega)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at balance
  change ((2^a+1)*U)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p) at balance
  have e:=congrArg (fun n:ℕ=>n.primeFactorsList.countP w) balance
  change (((2^a+1)*U)*(∏p∈S,(1+p))).primeFactorsList.countP w =
    (2*(2^a*c)*(∏p∈S,p)).primeFactorsList.countP w at e
  have up (p) (_ : p∈S) : 1+p≠0 := by omega
  have pn (p) (h:p∈S) := (pr p h).1.ne_zero
  have hn := hc.pos.ne'
  have two : (2:ℕ).primeFactorsList.countP w=0 := by simp [w,Nat.primeFactorsList_prime Nat.prime_two]
  rw [weight_mul w (Nat.mul_ne_zero (by positivity) hU) (prod_ne_zero_iff.mpr up),
      weight_mul w (by positivity) hU, weight_prod w S _ up,
      weight_mul w (by positivity) (prod_ne_zero_iff.mpr pn),weight_mul w (by decide) (by positivity),
      weight_mul w (by positivity) hn,weight_pow w (by decide) a,two,weight_prod w S _ pn] at e
  have sum : (∑p∈S,p.primeFactorsList.countP w) ≤ 
      (∑p∈S,(1+p).primeFactorsList.countP w)+1 := by
    have one : (∑p∈S,p.primeFactorsList.countP w) ≤ 
        ∑p∈S,((1+p).primeFactorsList.countP w + (if p=3 then 1 else 0)) := by
      apply sum_le_sum
      intro p hp
      have no : p≠2 := by
        rintro rfl
        exact (pr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
      simpa [w,Nat.primeFactorsList_prime (pr p hp).1,add_comm p 1] using successor_cost p (pr p hp).1 no
    rw [Finset.sum_add_distrib] at one
    simp at one
    split_ifs at one <;> omega
  change (2^a+1).primeFactorsList.countP w + U.primeFactorsList.countP w ≤ c.primeFactorsList.countP w+1
  omega

theorem seed_charged {a:ℕ} (ha:0<a) : 0<(((2^a+1)).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) := by
  rcases Nat.even_or_odd a with ev|od
  · have m:(2^a+1)%3=2 := by
      have z:((2^a+1:ℕ):ZMod 3)=2:=by push_cast; rw [show (2:ZMod 3)= -1 by decide,ev.neg_one_pow]; decide
      exact congrArg ZMod.val z
    obtain ⟨p,pp,pd,ne⟩:=factor_not_one (n:=2^a+1) (m:=3) (by positivity) (by decide) (by omega)
    have n3:¬3∣p:=fun d=>(show ¬3∣2^a+1 by omega) (d.trans pd)
    have m3:p%3=2:=by omega
    have n2:p≠2:=by
      rintro rfl
      obtain ⟨t,h⟩:=Even.pow_of_ne_zero (by decide : Even 2) ha.ne'
      omega
    exact weight_positive _ pp (by positivity) pd (by simp [m3,n2])
  · have dv:3∣2^a+1:=by simpa using od.nat_add_dvd_pow_add_pow 2 1
    exact weight_positive _ Nat.prime_three (by positivity) dv (by decide)

theorem core_charge_le {a c:ℕ} {S:Finset ℕ} (ha:0<a) (hc:Odd c)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal:(∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))
      =(2*(2^a*c))*(∏p∈S,p)) : ((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) := by
  have e:=joint_weight ha hc pr bal
  change (((2^a+1)).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))+((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))+1 at e
  have :=seed_charged ha
  omega

/-- For odd exponents a separate charged factor comes from each squarefree
divisor. This also excludes all odd a>1 whenever both core weights agree. -/
theorem odd_charge {a c:ℕ} {S:Finset ℕ} (od:Odd a) (hc:Odd c)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal:(∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))
      =(2*(2^a*c))*(∏p∈S,p)) : 2^a.primeFactors.card+((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))+1 := by
  classical
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  let B:=fun d:ℕ=>((cyclotomic d ℤ).eval (-2)).natAbs
  have fac : (∏d∈a.divisors,B d)=2^a+1 := cyclo_seed od
  have nonzero : ∀d∈a.divisors,B d≠0 := prod_ne_zero_iff.mp (fac ▸ (by positivity : 2^a+1≠0))
  have one (d) (hd:d∈a.divisors) (sq:Squarefree d) : 1 ≤ (B d).primeFactorsList.countP w := by
    have od := od.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    have mod4:B d%4=3:=cyclo_squarefree_mod od sq
    obtain ⟨p,pp,pd,ne⟩:=factor_not_one (n:=B d) (m:=4) (nonzero d hd) (by decide) (by omega)
    have no2:p≠2 := by rintro rfl; omega
    have seed:p∣2^a+1 := fac ▸ pd.trans (dvd_prod_of_mem B hd)
    have ne7:=seed_not_seven pp seed
    have op:=pp.mod_two_eq_one_iff_ne_two.mpr no2
    have p8:p%8=3 := by omega
    exact weight_positive w pp (nonzero d hd) pd (by simp [w,p8,no2])
  have x:=joint_weight od.pos hc pr bal
  change (2^a+1).primeFactorsList.countP w+((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))+1 at x
  rw [←fac,weight_prod w a.divisors B nonzero] at x
  have cost:2^a.primeFactors.card ≤ ∑d∈a.divisors,(B d).primeFactorsList.countP w := by
    calc 2^a.primeFactors.card = (a.divisors.filter Squarefree).card := (squarefree_count od.pos.ne').symm
         _ = ∑_d∈a.divisors.filter Squarefree,1 := by simp
         _ ≤ ∑d∈a.divisors.filter Squarefree,(B d).primeFactorsList.countP w :=
           sum_le_sum fun d hd=>one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
         _ ≤ ∑d∈a.divisors,(B d).primeFactorsList.countP w :=
           sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  omega

theorem seven_family (k:ℕ) : (((7^(4*k+2))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) < ((((∏u∈((7^(4*k+2))).primeFactors,(1+u^((7^(4*k+2))).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) := by
  let v:=4*k+2
  have pos:0<v:=by dsimp [v]; omega
  have p7:Nat.Prime 7:=by decide
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  have seven:(7:ℕ).primeFactorsList.countP w=0:=by rw [Nat.primeFactorsList_prime p7]; decide
  have zero:(((7^v)).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))=0:=by change (7^v).primeFactorsList.countP w=0;rw [weight_pow w (by decide),seven,mul_zero]
  have u:(∏u∈((7^v)).primeFactors,(1+u^((7^v)).factorization u))=1+7^v:=by
    simp [Nat.primeFactors_prime_pow pos.ne' p7,p7.factorization]
  have modp (i:ℕ):(7:ℕ)^(4*i)%5=1:=by
    rw [pow_mul]
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih]; decide
  have dv:5∣1+7^v:=by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [v]
    rw [pow_add,Nat.add_mod,Nat.mul_mod,modp]; decide
  change (((7^v)).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))<((((∏u∈((7^v)).primeFactors,(1+u^((7^v)).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))))
  rw [zero,u]
  exact weight_positive _ (by decide : Nat.Prime 5) (by positivity) dv (by decide)
end SeedHalves

namespace SeedHalves
open Finset LeafArithmetic

theorem nine_excluded {s:ℕ} (large:28 ≤ s) (pair:(
  let small:=(2*((2^s)*((2^s)-1))+1)
  let big:=(2*(2^s)*(2^s)+2*(2^s)+1)
  ∃L R:Finset ℕ,∃i j d e:ℕ, Odd d ∧ Odd e ∧ 1<d ∧ 1<e ∧ d*e∣9 ∧
    (∀p∈L,p.Prime ∧ 2<p) ∧ (∀p∈R,p.Prime ∧ 2<p) ∧
    small*(∏p∈L,(p+1))=(2^i*d)*(∏p∈L,p) ∧ big*(∏p∈R,(p+1))=(2^j*e)*(∏p∈R,p) ∧
    (∏p∈L,(p+1))<2*(∏p∈L,p) ∧ (∏p∈R,(p+1))<2*(∏p∈R,p) ∧
    ((2^i*d)*(2^j*e))*(∏u∈(9).primeFactors,(1+u^(9).factorization u)) ≤ (2*((2^(2*s+1)))^2)*9)) : False := by
  obtain ⟨Lset,Rset,iL,iR,dL,dR,odL,odR,costL,costR,divLR,prL,prR,eqL,eqR,capL,capR,joint⟩:=pair
  have ct:=Nat.le_of_dvd (by decide : 0<9) divLR
  have dl:=costL
  have er:=costR
  have de:dL=3 ∧ dR=3 := by
    have od:=odL
    have oe:=odR
    obtain ⟨u,hu⟩:=od
    obtain ⟨v,hv⟩:=oe
    have d3:3 ≤ dL:=by omega
    have e3:3 ≤ dR:=by omega
    have x:=Nat.mul_le_mul_left dL e3
    have y:=Nat.mul_le_mul_right dR d3
    omega
  let z:=2^s
  let T:=(2^(2*s+1))
  have t:T=2*z*z:=total_eq s
  have l:(2*(z*(z-1))+1)+2*z=T+1:=lower_sum s
  have u:(2*z*z+2*z+1)=T+2*z+1:=by rw [t]
  have z8:8 ≤ z:=(by decide : 8 ≤ 2^28).trans (Nat.pow_le_pow_right (by decide) large)
  have mass (k:ℕ) (h:(2*(z*(z-1))+1) ≤ 2^k*3) : T ≤ 2*(2^k) := by
    have hi:2*s ≤ k := by
      by_contra! bad
      have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ 2*s by omega)
      have mid:2^(2*s)*2=T:=(pow_succ _ _).symm
      rw [pow_succ] at pow
      have v:=Nat.mul_le_mul_right z z8
      nlinarith only [l,t,h,v,pow,mid]
    have pow:=Nat.pow_le_pow_right (by decide : 0<2) hi
    have mid:2^(2*s)*2=T:=(pow_succ _ _).symm
    omega
  have left:=source_le (fun p h=>(prL p h).1.pos) eqL
  have right:=source_le (fun p h=>(prR p h).1.pos) eqR
  rw [de.1] at left
  rw [de.2] at right
  have lb:=mass _ left
  have rb:=mass _ ((show (2*(z*(z-1))+1) ≤ (2*z*z+2*z+1) by omega).trans right)
  have both:=Nat.mul_le_mul lb rb
  have budget:=joint
  rw [de.1,de.2] at budget
  have low:9 ≤ (∏u∈(9).primeFactors,(1+u^(9).factorization u)):=core_le (by decide)
  have b:=Nat.mul_le_mul_left ((2^iL*3)*(2^iR*3)) low
  change _ ≤ 2*T^2*9 at budget
  have tp:0<T:=by dsimp [T]; positivity
  nlinarith only [both,b.trans budget,sq_pos_of_pos tp]


theorem early_bound {s c:ℕ} (early:s<(max 28 (4*(c+1)))) :
    (2^(4*s+2)+1).primeFactorsList.length ≤ (∑v∈Finset.range (max 28 (4*(c+1))),(2^(4*v+2)+1).primeFactorsList.length) :=
  single_le_sum (f:=fun s:ℕ=>(2^(4*s+2)+1).primeFactorsList.length)
    (fun _ _=>Nat.zero_le _) (mem_range.mpr early)

theorem normalize {s c:ℕ} {S:Finset ℕ} (odd:Odd c)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^(4*s+2)*c)
    (bal:(∏p∈(2^(4*s+2)*c).primeFactors,(1+p^(2^(4*s+2)*c).factorization p))*(∏p∈S,(1+p))=
       (2*(2^(4*s+2)*c))*(∏p∈S,p)) (large:28 ≤ s) (gap:4*(c+1) ≤ 2^s) :
    (
  let small:=(2*((2^s)*((2^s)-1))+1)
  let big:=(2*(2^s)*(2^s)+2*(2^s)+1)
  ∃L R:Finset ℕ,∃i j d e:ℕ, Odd d ∧ Odd e ∧ 1<d ∧ 1<e ∧ d*e∣c ∧
    (∀p∈L,p.Prime ∧ 2<p) ∧ (∀p∈R,p.Prime ∧ 2<p) ∧
    small*(∏p∈L,(p+1))=(2^i*d)*(∏p∈L,p) ∧ big*(∏p∈R,(p+1))=(2^j*e)*(∏p∈R,p) ∧
    (∏p∈L,(p+1))<2*(∏p∈L,p) ∧ (∏p∈R,(p+1))<2*(∏p∈R,p) ∧
    ((2^i*d)*(2^j*e))*(∏u∈(c).primeFactors,(1+u^(c).factorization u)) ≤ (2*((2^(2*s+1)))^2)*c) := by
  have ha:0<4*s+2:=by omega
  have ps (p) (hp:p∈S):p.Prime ∧ 2<p := by
    have ne:p≠2:=by rintro rfl; exact (pr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
    exact ⟨(pr p hp).1,lt_of_le_of_ne (pr p hp).1.two_le ne.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha odd] at bal
  have sh:(∏p∈S,(1+p))=∏p∈S,(p+1):=prod_congr rfl (fun p _=>add_comm 1 p)
  rw [sh,←mul_assoc 2] at bal
  exact split_exists large gap odd ps bal

theorem late_not_square {s c:ℕ} (large:28 ≤ s) (gap:4*(c+1) ≤ 2^s)
    (od:Odd c) (pair:(
  let small:=(2*((2^s)*((2^s)-1))+1)
  let big:=(2*(2^s)*(2^s)+2*(2^s)+1)
  ∃L R:Finset ℕ,∃i j d e:ℕ, Odd d ∧ Odd e ∧ 1<d ∧ 1<e ∧ d*e∣c ∧
    (∀p∈L,p.Prime ∧ 2<p) ∧ (∀p∈R,p.Prime ∧ 2<p) ∧
    small*(∏p∈L,(p+1))=(2^i*d)*(∏p∈L,p) ∧ big*(∏p∈R,(p+1))=(2^j*e)*(∏p∈R,p) ∧
    (∏p∈L,(p+1))<2*(∏p∈L,p) ∧ (∏p∈R,(p+1))<2*(∏p∈R,p) ∧
    ((2^i*d)*(2^j*e))*(∏u∈(c).primeFactors,(1+u^(c).factorization u)) ≤ (2*((2^(2*s+1)))^2)*c)) (p:ℕ) (pp:p.Prime) (ne:p≠5) : c≠p^2 := by
  rintro rfl
  have odd:Odd p:=by
    apply pp.odd_of_ne_two
    rintro rfl
    exact (by decide : ¬ Odd (2^2:ℕ)) od
  by_cases small:p=3
  · subst p; exact nine_excluded large pair
  · exact prime_square_excluded pp odd small ne gap pair

/-- The whole seed, including both requested residue classes, is bounded
for every odd prime-square core except 25 on the 2 mod 4 exponent slice. -/
theorem prime_square_bound (p:ℕ) (pp:p.Prime) (ne:p≠5) (odd:Odd (p^2))
    (s:ℕ) (S:Finset ℕ) (pr:∀q∈S,q.Prime ∧ ¬q∣2^(4*s+2)*p^2)
    (bal:(∏q∈(2^(4*s+2)*p^2).primeFactors,(1+q^(2^(4*s+2)*p^2).factorization q))*
      (∏q∈S,(1+q))=(2*(2^(4*s+2)*p^2))*(∏q∈S,q)) :
    (2^(4*s+2)+1).primeFactorsList.length ≤ (∑v∈Finset.range (max 28 (4*((p^2)+1))),(2^(4*v+2)+1).primeFactorsList.length) := by
  by_cases h:s<(max 28 (4*((p^2)+1)))
  · exact early_bound h
  have lo:28 ≤ s:=by omega
  have g:4*(p^2+1) ≤ 2^s := (by omega : 4*(p^2+1) ≤ s).trans (s.lt_two_pow_self.le)
  exact (late_not_square lo g odd (normalize odd pr bal lo g) p pp ne rfl).elim

theorem no_seven_completion {a k:ℕ} {S:Finset ℕ} (ha:0<a)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*7^(4*k+2))
    (bal:(∏p∈(2^a*7^(4*k+2)).primeFactors,(1+p^(2^a*7^(4*k+2)).factorization p))*(∏p∈S,(1+p))=
       (2*(2^a*7^(4*k+2)))*(∏p∈S,p)) : False :=
  (seven_family k).not_ge (core_charge_le ha ((by decide : Odd 7).pow) pr bal)


end SeedHalves

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2
open SeedHalves

/-- Bound the residue count in the smaller factor with its proper core divisor. -/
def H1 : Prop := ∀c:ℕ, Odd c →
    (∀p∈c.primeFactors,2 ≤ c.factorization p) → ((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) →
    (∀p:ℕ,p.Prime → p≠5 → c≠p^2) →
    ∃K:ℕ,∀s j d:ℕ,∀P:Finset ℕ,28 ≤ s → 4*(c+1) ≤ 2^s →
      Odd d → 1<d → d<c → d∣c → (∀p∈P,p.Prime ∧ 2<p) →
      (∏p∈P,(p+1))<2*(∏p∈P,p) →
      (2*((2^s)*((2^s)-1))+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p) →
      ((2*((2^s)*((2^s)-1))+1)).primeFactorsList.countP (fun p=>decide (p%24=13)) ≤ K
/-- Bound the residue count in the larger factor with its proper core divisor. -/
def H2 : Prop := ∀c:ℕ, Odd c →
    (∀p∈c.primeFactors,2 ≤ c.factorization p) → ((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) →
    (∀p:ℕ,p.Prime → p≠5 → c≠p^2) →
    ∃K:ℕ,∀s j d:ℕ,∀P:Finset ℕ,28 ≤ s → 4*(c+1) ≤ 2^s →
      Odd d → 1<d → d<c → d∣c → (∀p∈P,p.Prime ∧ 2<p) →
      (∏p∈P,(p+1))<2*(∏p∈P,p) →
      (2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p) →
      ((2*(2^s)*(2^s)+2*(2^s)+1)).primeFactorsList.countP (fun p=>decide (p%24=13)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H3 := by
  intro h1 h2 c odd powerful
  by_cases eligible:((((∏u∈(c).primeFactors,(1+u^(c).factorization u)))).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ≤ ((c).primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))) ∧ ∀p:ℕ,p.Prime → p≠5 → c≠p^2
  · obtain ⟨B,lb⟩:=h1 c odd powerful eligible.1 eligible.2
    obtain ⟨C,rb⟩:=h2 c odd powerful eligible.1 eligible.2
    refine ⟨(∑v∈Finset.range (max 28 (4*(c+1))),(2^(4*v+2)+1).primeFactorsList.length)+B+C,?_⟩
    intro a S b u high card range pr bal res _ _
    let s:=a/4
    have af:4*s+2=a:=by dsimp [s]; omega
    have l:(2^a+1).primeFactorsList.countP (fun q=>decide (q%24=13)) ≤ (2^a+1).primeFactorsList.length:=List.countP_le_length
    by_cases early:s<(max 28 (4*(c+1)))
    · have e:=early_bound early
      rw [af] at e
      omega
    have lo:28 ≤ s:=by omega
    have gap:4*(c+1) ≤ 2^s:=(by omega : 4*(c+1) ≤ s).trans s.lt_two_pow_self.le
    have pair:=normalize (s:=s) (S:=S) odd (by simpa only [af] using pr) (by simpa only [af] using bal) lo gap
    obtain ⟨Lset,Rset,iL,iR,dL,dR,odL,odR,costL,costR,divLR,prL,prR,eqL,eqR,capL,capR,joint⟩:=pair
    have cost:=Nat.le_of_dvd odd.pos divLR
    have lt1:=Nat.mul_lt_mul_of_pos_left costR odL.pos
    have lt2:=Nat.mul_lt_mul_of_pos_right costL odR.pos
    have vl:=lb s iL dL Lset lo gap odL costL (by simpa using lt1.trans_le cost)
      ((dvd_mul_right ..).trans divLR) prL capL eqL
    have vr:=rb s iR dR Rset lo gap odR costR (by simpa using lt2.trans_le cost)
      ((dvd_mul_left ..).trans divLR) prR capR eqR
    rw [←af,seed_split,LeafArithmetic.weight_mul _ (by positivity) (by positivity)]
    omega
  · refine ⟨(∑v∈Finset.range (max 28 (4*(c+1))),(2^(4*v+2)+1).primeFactorsList.length),?_⟩
    intro a S b u high card range pr bal res _ _
    let s:=a/4
    have af:4*s+2=a:=by dsimp [s];omega
    by_cases early:s<(max 28 (4*(c+1)))
    · exact List.countP_le_length.trans (af ▸ early_bound early)
    have lo:28 ≤ s:=by omega
    have gap:4*(c+1) ≤ 2^s:=(by omega : 4*(c+1) ≤ s).trans s.lt_two_pow_self.le
    have pair:=normalize (s:=s) (S:=S) odd (by simpa only [af] using pr) (by simpa only [af] using bal) lo gap
    exact (eligible ⟨core_charge_le (by omega : 0<a) odd pr bal,late_not_square lo gap odd pair⟩).elim
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2
