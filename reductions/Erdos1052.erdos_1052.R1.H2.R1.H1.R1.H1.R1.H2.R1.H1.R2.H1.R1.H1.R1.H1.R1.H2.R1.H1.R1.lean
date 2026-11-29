import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# The ordinary successor tree of a prime child

A uniform cap on the binary valuations bounds the number of branching vertices, leaves
and vertices carrying a ternary valuation. Between these exceptions an ordinary prime
with one child is obtained from its child by multiplying by an odd power of two and
subtracting one. The two bounds below remain open.

This uses the unique-source lemma of @MacChan1203 (#57144) and the unitary valuation
identity of @adammcarter. See notes #292647, #299196 and #330577.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1 (ordinary_prime_exponent ordinary_prime_unique_source)

/-- Bound the binary valuations along the ordinary successor tree. -/
def H1 : Prop :=
  ∃ H : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000^6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3*S = 2^a+1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬t*t ∣ S ∧ 2*a ∣ t-1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r+1)/4) → q.Prime → q ∣ (r+1)/4 →
    ¬q ∣ S → q ∣ n → q+1 ∣ 2*n → q % 3 = 1 → ∀ t : ℕ,
      Relation.ReflTransGen (fun p v : ℕ => v∈(p+1).primeFactors.filter (3<·)) q t → (t+1).factorization 2≤H

/-- Bound the endpoints of prime chains from bounded starts and bounded odd exponents. -/
def H2 : Prop :=
  ∀ H L : ℕ, ∃ K : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000^6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3*S = 2^a+1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬t*t ∣ S ∧ 2*a ∣ t-1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r+1)/4) → q.Prime → q ∣ (r+1)/4 →
    ¬q ∣ S → q ∣ n → q+1 ∣ 2*n → q % 3 = 1 → ∀ b t : ℕ,
      b≤L → Relation.ReflTransGen (fun p v : ℕ => v∈(p+1).primeFactors.filter (3<·)) q t →
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ y.Prime ∧ x%3=1 ∧ y%3=1 ∧ ∃ h : ℕ, 0<h ∧ h≤H ∧ Odd h ∧ y+1=2^h*x) b t → t≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  let children (p : ℕ) := (p+1).primeFactors.filter (3<·)
  let down (q t : ℕ) := Relation.ReflTransGen (fun p t=>t∈children p) q t
  let tree (q : ℕ) : Finset ℕ := by classical exact (range (q+1)).filter (down q)
  let height (p : ℕ) := (p+1).factorization 2
  let charge (p : ℕ) := (p+1).factorization 3

  have decr {p t : ℕ} (pr : p.Prime) (big : 3<p) (m : t∈children p) : t<p := by
    obtain ⟨mt,gt⟩:=mem_filter.mp m
    have tp:=Nat.prime_of_mem_primeFactors mt
    have dv:=Nat.dvd_of_mem_primeFactors mt
    obtain ⟨h,hh⟩:=dv
    have even : Even h := (Nat.even_mul.mp (hh ▸ (pr.odd_of_ne_two (by omega)).add_one)).resolve_left
      (Nat.not_even_iff_odd.mpr (tp.odd_of_ne_two (by omega)))
    have nz : h≠0 := by rintro rfl;simp at hh
    have ee:=Nat.even_iff.mp even
    have ge:=Nat.mul_le_mul_left t (show 2≤h by omega)
    omega

  have down_props {q t : ℕ} (pr : q.Prime) (big : 3<q) (d : down q t) :
      t.Prime ∧ 3<t ∧ t≤q := by
    induction d with
    | refl => exact ⟨pr,big,le_rfl⟩
    | tail _ e ih => exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp e).1,
        (mem_filter.mp e).2,(decr ih.1 ih.2.1 e).le.trans ih.2.2⟩

  have mem_tree {q t : ℕ} (pr : q.Prime) (big : 3<q) : t∈tree q ↔ down q t := by
    classical
    exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr
      ⟨mem_range.mpr (by have := (down_props pr big h).2.2;omega),h⟩⟩

  have tree_closed {q p : ℕ} (pr : q.Prime) (big : 3<q) (m : p∈tree q) :
      children p⊆tree q := fun _ h => (mem_tree pr big).mpr (((mem_tree pr big).mp m).tail h)

  have successor {n p : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (ker : ∀x:ℕ,x.Prime ∧ x≠2 ∧ x^2∣n ↔ x=3)
      (pr : p.Prime) (gt : 3<p) (div : p∣n) : p+1∣2*n := by
    have e:=ordinary_prime_exponent good ker pr (by omega) (by omega) div
    rw [←prod_eq_two_mul good]
    have d:=dvd_prod_of_mem (fun u=>1+u^n.factorization u) (Nat.mem_primeFactors.mpr ⟨pr,div,good.2.ne'⟩)
    simpa [e,add_comm] using d

  have tree_div {n q t : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (ker : ∀x:ℕ,x.Prime ∧ x≠2 ∧ x^2∣n ↔ x=3)
      (pr : q.Prime) (gt : 3<q) (qd : q∣n) (d : down q t) : t∣n := by
    induction d with
    | refl => exact qd
    | @tail p t prev edge ih =>
      have h:=down_props pr gt prev
      have dv:=(Nat.dvd_of_mem_primeFactors (mem_filter.mp edge).1).trans (successor good ker h.1 h.2.1 ih)
      have tp:=Nat.prime_of_mem_primeFactors (mem_filter.mp edge).1
      exact (tp.dvd_mul.mp dv).resolve_left fun h=>by
        have eq:=(Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h
        have := (mem_filter.mp edge).2
        omega

  have owner {n q p v t : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (ker : ∀x:ℕ,x.Prime ∧ x≠2 ∧ x^2∣n ↔ x=3) (pr : q.Prime) (gt : 3<q)
      (qd : q∣n) (pm : p∈tree q) (vm : v∈tree q) (tp : t∈children p) (tv : t∈children v) :
      p=v := by
    have h (u) (m : u∈tree q) := down_props pr gt ((mem_tree pr gt).mp m)
    have d (u) (m : u∈tree q) := tree_div good ker pr gt qd ((mem_tree pr gt).mp m)
    have e (u) (m : u∈tree q) : n.factorization u=1 := ordinary_prime_exponent good ker (h u m).1
      (by have := (h u m).2.1;omega) (by have := (h u m).2.1;omega) (d u m)
    have m (u) (mu : u∈tree q) := Nat.mem_primeFactors.mpr ⟨(h u mu).1,d u mu,good.2.ne'⟩
    have big:=(mem_filter.mp tp).2
    apply ordinary_prime_unique_source good ker (Nat.prime_of_mem_primeFactors (mem_filter.mp tp).1)
      (by omega) (by omega) (m _ pm) (m _ vm)
    · simpa [e _ pm,add_comm] using Nat.dvd_of_mem_primeFactors (mem_filter.mp tp).1
    · simpa [e _ vm,add_comm] using Nat.dvd_of_mem_primeFactors (mem_filter.mp tv).1

  have factor {n p : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (ker : ∀x:ℕ,x.Prime ∧ x≠2 ∧ x^2∣n ↔ x=3)
      (pr : p.Prime) (gt : 3<p) (pd : p∣n) :
      p+1 = 2^height p * 3^charge p * ∏t∈children p,t := by
    classical
    let N:=p+1
    have nz : N≠0 := Nat.succ_ne_zero _
    let U:=insert 2 (insert 3 (children p))
    have su : N.primeFactors⊆U := by
      intro v mv
      have vp:=Nat.prime_of_mem_primeFactors mv
      by_cases eq : v=2
      · exact mem_insert.mpr (Or.inl eq)
      by_cases e3 : v=3
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl e3)))
      have lo:=vp.two_le
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mv,by omega⟩))))
    have ext := prod_subset (f:=fun v=>v^N.factorization v) su (fun v _ no=>by
      have f : N.factorization v=0 := by rwa [←Nat.support_factorization,Finsupp.notMem_support_iff] at no
      simp [f])
    have eq:=(Nat.prod_primeFactors_pow_factorization nz).trans ext
    have n2 : 2∉children p := fun h=>by have := (mem_filter.mp h).2;omega
    have n3 : 3∉children p := fun h=>by have := (mem_filter.mp h).2;omega
    have f (v) (m : v∈children p) : N.factorization v=1 := by
      obtain ⟨mN,vg⟩:=mem_filter.mp m
      have vp:=Nat.prime_of_mem_primeFactors mN
      have vd:=Nat.dvd_of_mem_primeFactors mN
      have dd:=successor good ker pr gt pd
      have tw : (2*n)≠0 := Nat.mul_ne_zero (by decide) good.2.ne'
      have le := (Nat.factorization_le_iff_dvd nz tw).mpr dd v
      have ev:=Nat.factorization_eq_zero_of_not_dvd (n:=2) (p:=v) (fun dv=>by
        have :=(Nat.prime_dvd_prime_iff_eq vp Nat.prime_two).mp dv;omega)
      have vn := (vp.dvd_mul.mp (vd.trans dd)).resolve_left (fun h=>by
        have :=(Nat.prime_dvd_prime_iff_eq vp Nat.prime_two).mp h;omega)
      have one:=ordinary_prime_exponent good ker vp (by omega) (by omega) vn
      rw [Nat.factorization_mul (by decide) good.2.ne',Finsupp.add_apply,ev,one] at le
      have pos:=vp.factorization_pos_of_dvd nz vd
      omega
    change p+1=∏v∈insert 2 (insert 3 (children p)),v^N.factorization v at eq
    rw [prod_insert (by simp [n2]),prod_insert n3] at eq
    have inner : (∏v∈children p,v^N.factorization v)=∏v∈children p,v :=
      prod_congr rfl fun v m=>by rw [f v m,pow_one]
    rw [inner] at eq
    exact eq.trans (by simp [height,charge,N,mul_assoc])

  /- Counting charged vertices, leaves and branching vertices in a single successor tree. -/
  let marked (U : Finset ℕ) := U.filter (fun p=>0<charge p)
  let leaves (U : Finset ℕ) := U.filter (fun p=>(children p).card=0)
  let forks (U : Finset ℕ) := U.filter (fun p=>2≤(children p).card)
  let exceptional (U : Finset ℕ) := (marked U∪leaves U)∪forks U

  have charge_budget {n q : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (ker : ∀x:ℕ,x.Prime ∧ x≠2 ∧ x^2∣n ↔ x=3) (three : n.factorization 3=11)
      (pr : q.Prime) (gt : 3<q) (qd : q∣n) :
      ∑t∈tree q,charge t ≤ 11 := by
    classical
    let f (t : ℕ) := (1+t^n.factorization t).factorization 3
    have total:=congrArg (fun x:ℕ=>x.factorization 3) (prod_eq_two_mul good)
    rw [Nat.factorization_prod_apply (fun p _ => (by positivity : 1+p^n.factorization p≠0)),
      Nat.factorization_mul (by decide) good.2.ne',Finsupp.add_apply,three] at total
    have two : (2:ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [two,zero_add] at total
    have sub : tree q⊆n.primeFactors := by
      intro t mt
      have d:=(mem_tree pr gt).mp mt
      exact Nat.mem_primeFactors.mpr ⟨(down_props pr gt d).1,tree_div good ker pr gt qd d,good.2.ne'⟩
    calc
      _ = ∑t∈tree q,f t := by
        apply sum_congr rfl;intro t mt
        have d:=(mem_tree pr gt).mp mt
        have h:=down_props pr gt d
        have one:=ordinary_prime_exponent good ker h.1 (by omega) (by omega) (tree_div good ker pr gt qd d)
        simp [charge,f,one,add_comm]
      _ ≤ ∑t∈n.primeFactors,f t := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = _ := total

  have branching {U : Finset ℕ} (closed : ∀p∈U,children p⊆U)
      (uniq : ∀p∈U,∀v∈U,∀t∈children p,t∈children v → p=v) :
      (forks U).card≤(leaves U).card := by
    classical
    have dis : (U:Set ℕ).PairwiseDisjoint children := by
      intro p mp v mv ne
      exact disjoint_left.mpr (fun _ mt nt=>ne (uniq p mp v mv _ mt nt))
    have cap : ∑p∈U,(children p).card≤U.card := by
      rw [←card_biUnion dis]
      exact card_le_card (biUnion_subset.mpr closed)
    have point (p) (_ : p∈U) : 1+(if 2≤(children p).card then 1 else 0)≤
        (children p).card+(if (children p).card=0 then 1 else 0) := by split <;> split <;> omega
    have sum:=sum_le_sum point
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←Finset.card_filter] at sum
    change U.card + (forks U).card ≤ _ + (leaves U).card at sum
    omega

  have exceptions {U : Finset ℕ} {H : ℕ}
      (hgt : ∀p∈U,height p≤H)
      (fac : ∀p∈U,p+1=2^height p*3^charge p*∏t∈children p,t)
      (charges : ∑p∈U,charge p≤11) (branch : (forks U).card≤(leaves U).card) :
      (exceptional U).card≤2*(H+1)+33 := by
    classical
    have markedCap : (marked U).card≤11 := by
      have a : ∀p∈U,(if 0<charge p then 1 else 0)≤charge p := by intros;split <;> omega
      have h:=sum_le_sum a
      rw [←Finset.card_filter] at h
      exact h.trans charges
    let plain:=(leaves U)\marked U
    have shape (p) (m : p∈plain) : p+1=2^height p := by
      obtain ⟨ml,out⟩:=mem_sdiff.mp m
      obtain ⟨mu,leaf⟩:=mem_filter.mp ml
      have z : charge p=0 := by by_contra! pos;exact out (mem_filter.mpr ⟨mu,by omega⟩)
      simpa [z,card_eq_zero.mp leaf] using fac p mu
    have ub : plain.card≤H+1 := by
      rw [←card_range (H+1)]
      apply card_le_card_of_injOn height
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (hgt _ (mem_filter.mp (mem_sdiff.mp hp).1).1))
      · intro p mp t mt eq
        have a:=shape p mp;have b:=shape t mt;rw [eq] at a;omega
    have sl : leaves U⊆plain∪marked U := by
      intro p m;by_cases h : p∈marked U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨m,h⟩)
    have l:=(card_le_card sl).trans (card_union_le ..)
    have b:=card_union_le (marked U∪leaves U) (forks U)
    have c:=card_union_le (marked U) (leaves U)
    unfold exceptional
    omega

  /- Compression to bounded odd-exponent chains. -/
  let step (H x y : ℕ) := x.Prime ∧ y.Prime ∧ x%3=1 ∧ y%3=1 ∧ ∃h:ℕ, 0<h ∧ h≤H ∧ Odd h ∧ y+1=2^h*x

  have mod_three {p : ℕ} (pr : p.Prime) (big : 3<p) (zero : charge p=0) : p%3=1 := by
    have not0 : p%3≠0 := fun h=>by
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have not2 : p%3≠2 := fun h=>by
      have pos:=Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p)
        (Nat.dvd_of_mod_eq_zero (by omega : (p+1)%3=0))
      change (p+1).factorization 3=0 at zero
      exact (Nat.ne_of_gt pos) zero
    omega

  have anchor {U : Finset ℕ} {H : ℕ} (hgt : ∀p∈U,height p≤H)
      (props : ∀p∈U,p.Prime ∧ 3<p) (closed : ∀p∈U,children p⊆U)
      (fac : ∀p∈U,p+1=2^height p*3^charge p*∏t∈children p,t)
      (p : ℕ) (mp : p∈U) :
      ∃ e∈exceptional U,e≤p ∧ ∃b≤2^H*e,Relation.ReflTransGen (step H) b p := by
    classical
    have zero (x) (m : x∈U) (ne : x∉exceptional U) : charge x=0 := by
      by_contra! h
      exact ne (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,by omega⟩)))
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases exc : p∈exceptional U
      · exact ⟨p,exc,le_rfl,p,Nat.le_mul_of_pos_left _ (by positivity),Relation.ReflTransGen.refl⟩
      have one : (children p).card=1 := by
        by_contra ne
        by_cases is0 : (children p).card=0
        · exact exc (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mp,is0⟩)))
        · exact exc (mem_union_right _ (mem_filter.mpr ⟨mp,by omega⟩))
      obtain ⟨t,eq⟩:=card_eq_one.mp one
      have mc : t∈children p := eq ▸ mem_singleton_self _
      have mt:=closed p mp mc
      have lt:=decr (props p mp).1 (props p mp).2 mc
      have form : p+1=2^height p*t := by simpa [eq,zero p mp exc] using fac p mp
      by_cases ex : t∈exceptional U
      · have h:=Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0<2) (hgt p mp))
        exact ⟨t,ex,lt.le,p,by omega,Relation.ReflTransGen.refl⟩
      · obtain ⟨e,me,le,b,lb,path⟩:=ih t lt mt
        have t3:=mod_three (props t mt).1 (props t mt).2 (zero t mt ex)
        have p3:=mod_three (props p mp).1 (props p mp).2 (zero p mp exc)
        have odd : Odd (height p) := by
          rcases Nat.even_or_odd (height p) with ⟨d,hd⟩ | odd
          · have v:=congrArg (fun x:ℕ=>x%3) form
            change (p+1)%3=(2^height p*t)%3 at v
            rw [hd,←two_mul,pow_mul,Nat.mul_mod,Nat.pow_mod (2^2),t3,Nat.add_mod,p3] at v
            norm_num at v
          · exact odd
        exact ⟨e,me,le.trans lt.le,b,lb,path.tail ⟨(props t mt).1,(props p mp).1,t3,p3,height p,
          by have := Nat.odd_iff.mp odd;omega,hgt p mp,odd,form⟩⟩

  let bound (K : ℕ→ℕ) (H i : ℕ) : ℕ := Nat.rec 0 (fun _ v=>K (2^H*(2^H*3^11*(v+1).factorial))) i

  have height_growth {U : Finset ℕ} {H : ℕ} (K : ℕ→ℕ) (hgt : ∀p∈U,height p≤H)
      (props : ∀p∈U,p.Prime ∧ 3<p) (closed : ∀p∈U,children p⊆U)
      (fac : ∀p∈U,p+1=2^height p*3^charge p*∏t∈children p,t)
      (charges : ∑p∈U,charge p≤11)
      (stop : ∀ L b t : ℕ, b≤L → t∈U → Relation.ReflTransGen (step H) b t → t≤K L)
      (i : ℕ) (t : ℕ) (mt : t∈U) (rank : ((exceptional U).filter (· ≤ t)).card ≤ i) :
      t≤bound K H i := by
    classical
    induction i generalizing t with
    | zero =>
      obtain ⟨e,me,le,b,lb,path⟩:=anchor hgt props closed fac t mt
      have ef : e∈(exceptional U).filter (· ≤ t) := mem_filter.mpr ⟨me,le⟩
      have pos:=card_pos.mpr ⟨e,ef⟩
      omega
    | succ i ih =>
      obtain ⟨e,me,le,b,lb,path⟩:=anchor hgt props closed fac t mt
      have em : e∈U := by
        rcases mem_union.mp me with h|h
        · rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
      have ef : e∈(exceptional U).filter (· ≤ t) := mem_filter.mpr ⟨me,le⟩
      let B:=bound K H i
      have kids (p) (m : p∈children e) : p≤B := by
        have small:=decr (props e em).1 (props e em).2 m
        have mu:=closed e em m
        have proper : (exceptional U).filter (· ≤ p) ⊂ (exceptional U).filter (· ≤ t) := by
          apply ssubset_iff_subset_ne.mpr
          refine ⟨(fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans (small.le.trans le)⟩),?_⟩
          intro eq
          have no : e∉(exceptional U).filter (· ≤ p) := fun h=>small.not_ge (mem_filter.mp h).2
          exact no (eq.symm ▸ ef)
        have cut:=card_lt_card proper
        exact ih p mu (by omega)
      have prodBound : (∏p∈children e,p)≤(B+1).factorial := by
        calc
          _ ≤ ∏p∈children e,(p+1) := prod_le_prod' (fun p _=>Nat.le_succ p)
          _ ≤ ∏p∈range (B+1),(p+1) := prod_le_prod_of_subset_of_one_le'
            (fun p m=>mem_range.mpr (by have := kids p m;omega)) (fun _ _ _=>by omega)
          _ = _ := prod_range_add_one_eq_factorial _
      have c:= (single_le_sum (f:=charge) (fun _ _=>Nat.zero_le _) em).trans charges
      have eb : e+1≤2^H*3^11*(B+1).factorial := by
        rw [fac e em]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hgt e em))
          (Nat.pow_le_pow_right (by decide) c)) prodBound
      exact stop _ b t (lb.trans (Nat.mul_le_mul_left _ (by omega : e≤2^H*3^11*(B+1).factorial))) mt path

  rintro ⟨H,heights⟩ chains
  choose K stops using chains H
  refine ⟨bound K H (2*(H+1)+33),?_⟩
  intro n a S r q va ap large good ker three five eq mods dvds split rp rs r24 sq qp qf notS qd qplus qmod
  have gt : 3<q := by have := qp.two_le; omega
  have props (t) (m : t∈tree q) := down_props qp gt ((mem_tree qp gt).mp m)
  have caps (t) (m : t∈tree q) : height t≤H := heights n a S r q va ap large good ker three five eq mods dvds split rp rs r24 sq qp qf notS qd qplus qmod t ((mem_tree qp gt).mp m)
  have fac (t) (m : t∈tree q) := factor good ker (props t m).1 (props t m).2.1
    (tree_div good ker qp gt qd ((mem_tree qp gt).mp m))
  have closed (t) (m : t∈tree q) := tree_closed qp gt m
  have charges:=charge_budget good ker three qp gt qd
  have br:=branching closed (fun _ mp _ mv _ tp tv=>owner good ker qp gt qd mp mv tp tv)
  have count:=exceptions caps fac charges br
  have mq : q∈tree q := (mem_tree qp gt).mpr Relation.ReflTransGen.refl
  exact height_growth K caps (fun t mt=>⟨(props t mt).1,(props t mt).2.1⟩) closed fac charges
    (fun L b t hb mt path=>stops L n a S r q va ap large good ker three five eq mods dvds split rp rs r24 sq qp qf notS qd qplus qmod b t hb ((mem_tree qp gt).mp mt) path)
    _ q mq ((card_filter_le ..).trans count)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
