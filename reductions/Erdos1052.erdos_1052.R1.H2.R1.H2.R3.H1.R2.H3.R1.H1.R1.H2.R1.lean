import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H1_R1
import Mathlib

/-!
# Odd valuation transfers from Fermat divisors

Use the receivers congruent to two modulo three. Two receivers are linked if one odd
prime-power component supplies both to odd multiplicity. Summing the valuation identities
over the components containing the odd-multiplicity Fermat factors gives a path to a
distinguished endpoint. The bounds for the two endpoint types remain open.

This uses the unitary valuation identities of @adammcarter and the parity split of @Finnders2207 (#63680).
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H1_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- The path reaches the unique odd simple prime congruent to two modulo three, as a receiver or supplier. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let F := 2^a+1
    let P := n.primeFactors.erase 2
    let R := (n.primeFactors.filter (fun r => r%3=2)).erase 2
    let w (p r : ℕ) := (1+p^n.factorization p).factorization r
    let linked (r t : ℕ) := r∈R ∧ t∈R ∧ ∃p∈P, Odd (w p r) ∧ Odd (w p t)
    ∀ S : Finset ℕ, (∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    64≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    (∀ r∈S, 6299+2101*S.card ≤ 4*r ∧ 2100≤r) →
    a+1 = ∑ p∈P,(1+p^n.factorization p).factorization 2 →
    ∀ z∈S, z%24=17 → z^2∣F → Even (F.factorization z) →
    ∀ q∈R, q≠z → Odd (F.factorization q) → ∀ t∈R,
    Relation.ReflTransGen linked q t →
    (∃ u∈R, u∈({5,11,23,29,41,47}:Finset ℕ) ∧ n.factorization u=1 ∧ (u+1).factorization 3=1 ∧
      (∀ v∈R, Odd (n.factorization v) → v=u) ∧ (u=t ∨ Odd (w u t))) → a≤A

/-- A supplier congruent to seven modulo twelve carries odd weight at the end of the path. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let F := 2^a+1
    let P := n.primeFactors.erase 2
    let R := (n.primeFactors.filter (fun r => r%3=2)).erase 2
    let w (p r : ℕ) := (1+p^n.factorization p).factorization r
    let linked (r t : ℕ) := r∈R ∧ t∈R ∧ ∃p∈P, Odd (w p r) ∧ Odd (w p t)
    ∀ S : Finset ℕ, (∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    64≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    (∀ r∈S, 6299+2101*S.card ≤ 4*r ∧ 2100≤r) →
    a+1 = ∑ p∈P,(1+p^n.factorization p).factorization 2 →
    ∀ z∈S, z%24=17 → z^2∣F → Even (F.factorization z) →
    ∀ q∈R, q≠z → Odd (F.factorization q) → ∀ t∈R,
    Relation.ReflTransGen linked q t →
    (∃ p∈P, Odd (w p t) ∧ p%12=7 ∧ Odd (n.factorization p) ∧
      Even ((1+p^n.factorization p).factorization 2) ∧ 4∣1+p^n.factorization p ∧
      (n.factorization p=1 → 4*t∣p+1)) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H1_R1.H2 := by
  classical
  /- Two receivers are adjacent when a common odd source supplies both to odd multiplicity. -/
  let link (P R : Finset ℕ) (w : ℕ → ℕ → ℕ) (r t : ℕ) : Prop :=
    r∈R ∧ t∈R ∧ ∃ p∈P, Odd (w p r) ∧ Odd (w p t)

  have cast_two {x : ℕ} : (x : ZMod 2)=0 ↔ Even x := by
    rw [ZMod.natCast_eq_zero_iff,even_iff_two_dvd]

  have parity_cut (P R : Finset ℕ) (w : ℕ → ℕ → ℕ) (b e : ℕ → ℕ)
      (balance : ∀ r∈R, e r=b r+∑p∈P,w p r) (binary : Odd (∑r∈R,b r)) :
      ∃ q∈R, Odd (b q) ∧ ∃t∈R, Relation.ReflTransGen (link P R w) q t ∧
        (Odd (e t) ∨ ∃p∈P, Odd (w p t) ∧ Odd (∑r∈R,w p r)) := by
    classical
    let reach (t : ℕ) := ∃q∈R, Odd (b q) ∧ Relation.ReflTransGen (link P R w) q t
    let A:=R.filter reach
    have self {r : ℕ} (hr : r∈R) (odd : Odd (b r)) : r∈A :=
      mem_filter.mpr ⟨hr,r,hr,odd,Relation.ReflTransGen.refl⟩
    have sub : A⊆R := filter_subset ..
    have answer {t : ℕ} (ht : t∈A) (h : Odd (e t) ∨ ∃p∈P, Odd (w p t) ∧ Odd (∑r∈R,w p r)) :
        ∃ q∈R, Odd (b q) ∧ ∃t∈R, Relation.ReflTransGen (link P R w) q t ∧
          (Odd (e t) ∨ ∃p∈P, Odd (w p t) ∧ Odd (∑r∈R,w p r)) := by
      obtain ⟨q,mq,odd,path⟩ := (mem_filter.mp ht).2
      exact ⟨q,mq,odd,t,sub ht,path,h⟩
    by_contra no
    have zero (x : ℕ) (h : ¬ Odd x) : (x:ZMod 2)=0 :=
      cast_two.mpr ((Nat.even_or_odd x).resolve_right h)
    have beq : (∑r∈A,(b r:ZMod 2))=∑r∈R,(b r:ZMod 2) := by
      apply sum_subset sub
      intro r hr out
      exact zero _ (fun odd=>out (self hr odd))
    have er : (∑r∈A,(e r:ZMod 2))=0 := sum_eq_zero fun t ht =>
      zero _ (fun odd=>no (answer ht (Or.inl odd)))
    have row (p) (hp : p∈P) : (∑r∈A,(w p r:ZMod 2))=0 := by
      by_cases touches : ∃t∈A,Odd (w p t)
      · obtain ⟨t,ht,odd⟩:=touches
        have eq : (∑r∈A,(w p r:ZMod 2))=∑r∈R,(w p r:ZMod 2) := by
          apply sum_subset sub
          intro r hr outside
          apply zero
          intro other
          obtain ⟨q,hq,bq,path⟩:=(mem_filter.mp ht).2
          exact outside (mem_filter.mpr ⟨hr,q,hq,bq,path.tail ⟨sub ht,hr,p,hp,odd,other⟩⟩)
        rw [eq,←Nat.cast_sum]
        exact zero _ (fun o=>no (answer ht (Or.inr ⟨p,hp,odd,o⟩)))
      · exact sum_eq_zero fun r hr => zero _ (fun o=>touches ⟨r,hr,o⟩)
    have bal : (∑r∈A,(e r:ZMod 2)) = (∑r∈A,(b r:ZMod 2)) +
        ∑p∈P,∑r∈A,(w p r:ZMod 2) := by
      rw [sum_comm (s:=P) (t:=A),←sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      exact_mod_cast congrArg (fun x:ℕ=>(x:ZMod 2)) (balance r (sub hr))
    rw [er,beq,sum_eq_zero row,add_zero,←Nat.cast_sum] at bal
    exact (Nat.not_even_iff_odd.mpr binary) (cast_two.mp bal.symm)

  let receivers (n : ℕ) := ((n.primeFactors.filter (fun r=> r%3=2)).erase 2)

  have cast3 {x i : ℕ} (h : x%3=i) : (x:ZMod 3)=(i:ZMod 3) := by
    rw [←h,ZMod.natCast_mod]
  have parity_sign {n x : ℕ} (two : 2∈n.primeFactors) (pos : 0<x) (free : ¬3∣x)
      (covers : x.primeFactors⊆n.primeFactors) :
      (x:ZMod 3)=(-1:ZMod 3)^(x.factorization 2 + ∑r∈receivers n,x.factorization r) := by
    classical
    let U:=n.primeFactors.filter (fun r=>r%3=2)
    have mt : 2∈U := mem_filter.mpr ⟨two,by decide⟩
    have eqn : x=∏r∈n.primeFactors,r^x.factorization r := by
      apply (Nat.prod_primeFactors_pow_factorization pos.ne').trans
      exact prod_subset covers (fun r _ h => by
        have z : x.factorization r=0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa using h
        simp [z])
    have prod : (x:ZMod 3)=∏r∈n.primeFactors,(r:ZMod 3)^x.factorization r := by
      exact_mod_cast congrArg (fun k : ℕ=>(k:ZMod 3)) eqn
    have red : (∏r∈U,(r:ZMod 3)^x.factorization r)=∏r∈n.primeFactors,(r:ZMod 3)^x.factorization r := by
      apply prod_subset (filter_subset ..)
      intro r hr out
      by_cases d : r∣x
      · have pr:=Nat.prime_of_mem_primeFactors hr
        have nonzero : r%3≠0 := fun h => free ((Nat.dvd_of_mod_eq_zero h).trans d)
        have non2 : r%3≠2 := fun h=>out (mem_filter.mpr ⟨hr,h⟩)
        rw [cast3 (show r%3=1 by omega)];simp
      · rw [Nat.factorization_eq_zero_of_not_dvd d,pow_zero]
    have split := sum_erase_add U (fun r=>x.factorization r) mt
    have sum : x.factorization 2 + ∑r∈receivers n,x.factorization r = ∑r∈U,x.factorization r := by
      change x.factorization 2+∑r∈U.erase 2,x.factorization r=_
      omega
    rw [sum,←Finset.prod_pow_eq_pow_sum,prod,←red]
    apply prod_congr rfl
    intro r hr
    have two' := cast3 ((mem_filter.mp hr).2 : r%3=2)
    rw [show (r:ZMod 3)=-1 by simpa using two'.trans (by decide : ((2:ℕ):ZMod 3)=-1)]

  have binary_odd {n x : ℕ} (two : 2∈n.primeFactors) (res : x%3=2) (odd : Odd x)
      (covers : x.primeFactors⊆n.primeFactors) : Odd (∑r∈receivers n,x.factorization r) := by
    have fr : ¬3∣x := fun h=>by have := Nat.mod_eq_zero_of_dvd h;omega
    have sign:=parity_sign two (by omega : 0<x) fr covers
    have val : x.factorization 2=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h=>(Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr h))
    rw [val,zero_add,cast3 res] at sign
    by_contra bad
    have ev:=(Nat.even_or_odd _).resolve_right bad
    rw [ev.neg_one_pow] at sign
    exact (by decide : ((2:ℕ):ZMod 3)≠1) sign

  have even_binary_cost {n x : ℕ} (two : 2∈n.primeFactors) (res : x%3=2)
      (covers : x.primeFactors⊆n.primeFactors) (odd : Odd (∑r∈receivers n,x.factorization r)) :
      Even (x.factorization 2) := by
    have fr : ¬3∣x := fun h=>by have := Nat.mod_eq_zero_of_dvd h;omega
    have sign:=parity_sign two (by omega : 0<x) fr covers
    rw [cast3 res,pow_add,odd.neg_one_pow] at sign
    by_contra bad
    have o:=(Nat.even_or_odd _).resolve_left bad
    rw [o.neg_one_pow] at sign
    exact (by decide : ((2:ℕ):ZMod 3)≠(-1)*(-1)) sign

  let block (n p : ℕ) := 1+p^n.factorization p
  let weight (n p r : ℕ) := (block n p).factorization r
  let seed (n : ℕ) := 2^(padicValNat 2 n)+1
  let path (n q t : ℕ) := Relation.ReflTransGen
    (link (n.primeFactors.erase 2) (receivers n) (weight n)) q t

  have covers_block {n p : ℕ} (g : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
      (src : p∈n.primeFactors) : (block n p).primeFactors⊆n.primeFactors := by
    intro r hr
    by_cases h : r=2
    · simpa [h] using two
    have pr:=Nat.prime_of_mem_primeFactors hr
    have d := (Nat.dvd_of_mem_primeFactors hr).trans (dvd_prod_of_mem (block n) src)
    simp only [block] at d
    rw [prod_eq_two_mul g] at d
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp d).resolve_left
      (fun t=>h ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp t)),g.2.ne'⟩

  have seed_eq {n : ℕ} : seed n=block n 2 := by
    simp [block,seed,Nat.factorization_def n Nat.prime_two,Nat.add_comm]

  have powers_mod_three {p e : ℕ} (h : p%3=1 ∨ (p%3=2 ∧ Even e)) :
      (1+p^e)%3=2 := by
    rcases h with h | ⟨h,⟨j,hj⟩⟩
    · rw [Nat.add_mod,Nat.pow_mod,h];simp
    · rw [hj,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod (p^2),Nat.pow_mod p,h]
      norm_num

  have terminal {n p : ℕ} (g : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
      (three : n.factorization 3=1) (hm : p∈n.primeFactors.erase 2)
      (odd : Odd (∑r∈receivers n,weight n p r)) :
      (p%3=2 ∧ Odd (n.factorization p)) ∨
      (p%12=7 ∧ Odd (n.factorization p) ∧ Even ((block n p).factorization 2) ∧ 4∣block n p) := by
    obtain ⟨p2,mp⟩:=mem_erase.mp hm
    have pr:=Nat.prime_of_mem_primeFactors mp
    have op:=pr.odd_of_ne_two p2
    by_cases eq3 : p=3
    · subst p
      have z : ∀r∈receivers n,weight n 3 r=0 := by
        intro r hr
        have ne:=ne_of_mem_erase hr
        have pp:=Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase hr)).1
        have b : block n 3=4 := by simp [block,three]
        change (block n 3).factorization r=0
        rw [b]
        apply Nat.factorization_eq_zero_of_not_dvd
        intro d
        have h := (pp.dvd_mul.mp (show r∣2*2 from d)).elim id id
        exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
      rw [sum_eq_zero z] at odd
      exact (by simpa using odd : False).elim
    have p3 : p%3≠0 := fun h=>eq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)).symm
    by_cases done_ : p%3=2 ∧ Odd (n.factorization p)
    · exact Or.inl done_
    have b3 : (block n p)%3=2 := by
      apply powers_mod_three
      by_cases h : p%3=2
      · exact Or.inr ⟨h,(Nat.even_or_odd _).resolve_right (fun o=>done_ ⟨h,o⟩)⟩
      · exact Or.inl (by omega)
    have ev:=even_binary_cost two b3 (covers_block g two mp) odd
    have bp : 0<block n p := by unfold block;omega
    have de : 2∣block n p := by
      have e : Odd (p^n.factorization p) := op.pow
      exact even_iff_two_dvd.mp (by simpa [block,add_comm] using e.add_one)
    have vp:=Nat.prime_two.factorization_pos_of_dvd bp.ne' de
    have f : 4∣block n p := (Nat.prime_two.pow_dvd_iff_le_factorization bp.ne').mpr (by
      have := Nat.even_iff.mp ev;omega : 2≤(block n p).factorization 2)
    have f4:=Nat.mod_eq_zero_of_dvd f
    change (1+p^n.factorization p)%4=0 at f4
    have p4 := Nat.odd_iff.mp op
    have sq : p^2%4=1 := by
      rw [Nat.pow_mod];have h : p%4=1 ∨ p%4=3 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    have eo : Odd (n.factorization p) := by
      rcases Nat.even_or_odd (n.factorization p) with ⟨d,hd⟩ | od
      · rw [hd,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod (p^2),sq] at f4;simp at f4
      · exact od
    have not1 : p%4≠1 := by
      intro h;rw [Nat.add_mod,Nat.pow_mod, h] at f4;simp at f4
    exact Or.inr ⟨by have n2 : p%3≠2 := fun h=>done_ ⟨h,eo⟩;omega,eo,ev,f⟩

  have reachable {n : ℕ} (g : Erdos1052.IsUnitaryPerfect n) (large : 4≤padicValNat 2 n)
      (four : 4∣padicValNat 2 n) (three : n.factorization 3=1) :
      ∃q∈receivers n, Odd ((seed n).factorization q) ∧ ∃t∈receivers n,path n q t ∧
        ((Odd (n.factorization t) ∨ ∃p∈n.primeFactors.erase 2, Odd (weight n p t) ∧
          p%3=2 ∧ Odd (n.factorization p)) ∨
         ∃p∈n.primeFactors.erase 2, Odd (weight n p t) ∧ p%12=7 ∧ Odd (n.factorization p) ∧
          Even ((block n p).factorization 2) ∧ 4∣block n p) := by
    have twoD:=dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
    have two:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoD,g.2.ne'⟩
    have b3 : seed n%3=2 := by
      obtain ⟨j,hj⟩:=four
      unfold seed
      rw [hj,pow_mul,Nat.add_mod,Nat.pow_mod (2^4)]
      norm_num
    have oddseed : Odd (seed n) := by
      have e : Even ((2:ℕ)^padicValNat 2 n) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
      exact e.add_one
    have b:=binary_odd two b3 oddseed (seed_eq ▸ covers_block g two two)
    have bal (r) (hr : r∈receivers n) := LTS1052S4E.source_budget g twoD
      (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase hr)).1) (ne_of_mem_erase hr)
    obtain ⟨q,mq,bq,t,mt,trace,out⟩:=parity_cut _ _ (weight n) (seed n).factorization
      n.factorization (fun r hr=>by simpa [seed,weight,block] using bal r hr) b
    refine ⟨q,mq,bq,t,mt,trace,?_⟩
    rcases out with od | ⟨p,mp,wp,o⟩
    · exact Or.inl (Or.inl od)
    · rcases terminal g two three mp o with e | e
      · exact Or.inl (Or.inr ⟨p,mp,wp,e⟩)
      · exact Or.inr ⟨p,mp,wp,e⟩

  have exceptional {n u : ℕ} {S : Finset ℕ} (g : Erdos1052.IsUnitaryPerfect n)
      (spec : ∀r,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
      (floor : ∀r∈S,128≤r ∧ S.card+3≤r)
      (budget : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
      (large : 64≤padicValNat 2 n) (three : n.factorization 3=1)
      (mu : u∈receivers n) (odd : Odd (n.factorization u)) :
      n.factorization u=1 ∧ (u+1).factorization 3=1 ∧
        ∀v∈receivers n, Odd (n.factorization v) → v=u := by
    obtain ⟨u2,uf⟩:=mem_erase.mp mu
    obtain ⟨un,u3⟩:=mem_filter.mp uf
    have sn : ∀r∈n.primeFactors,r≠2 → r∉S → n.factorization r=1 := by
      intro r hr ne nr
      have pr:=Nat.prime_of_mem_primeFactors hr
      exact LTS1052S4E.force_simple g pr (Nat.dvd_of_mem_primeFactors hr)
        (fun sq=>nr ((spec r).mpr ⟨pr,ne,sq⟩))
    have one {r : ℕ} (rr : r∈receivers n) (o : Odd (n.factorization r)) :
        n.factorization r=1 := by
      obtain ⟨ne,rf⟩:=mem_erase.mp rr
      obtain ⟨hr,modr⟩:=mem_filter.mp rf
      apply sn r hr ne
      intro inside
      have bound:=two_adic_le_nine_of_sparse_nonsimple g
        (fun p (hp:p∈S)=>⟨((spec p).mp hp).1,floor p hp⟩) budget sn
        (fun _ _ _=>⟨r,inside,modr,o⟩)
      omega
    have twoD:=dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
    have bal:=LTS1052S4E.source_budget g twoD Nat.prime_three (by decide)
    have total : (∑p∈n.primeFactors.erase 2,weight n p 3)≤1 := by
      change (∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization 3)≤1
      omega
    have positive (r) (mem : r∈receivers n) (e : Odd (n.factorization r)) :
        0<weight n r 3 := by
      obtain ⟨_,mf⟩:=mem_erase.mp mem
      have res := (mem_filter.mp mf).2
      have pow:=one mem e
      apply Nat.prime_three.factorization_pos_of_dvd (by dsimp [block];omega)
      change 3∣1+r^n.factorization r
      rw [pow,pow_one];exact Nat.dvd_of_mod_eq_zero (by omega)
    have mu' : u∈n.primeFactors.erase 2 := mem_erase.mpr ⟨u2,un⟩
    have cut:=sum_erase_add (n.primeFactors.erase 2) (weight n · 3) mu'
    have pos:=positive u mu odd
    have val : weight n u 3=1 := by omega
    refine ⟨one mu odd,by simpa [weight,block,one mu odd,add_comm] using val,?_⟩
    intro v hv ov
    by_contra different
    obtain ⟨v2,vf⟩:=mem_erase.mp hv
    have vm : v∈(n.primeFactors.erase 2).erase u := mem_erase.mpr
      ⟨different,mem_erase.mpr ⟨v2,(mem_filter.mp vf).1⟩⟩
    have incr:=single_le_sum (f:=fun p=>weight n p 3) (fun i _=>Nat.zero_le _) vm
    have hit:=positive v hv ov
    omega

  have simple_size {n p t : ℕ} (pr : t.Prime) (t2 : t≠2) (o : Odd (weight n p t))
      (four : 4∣block n p) (one : n.factorization p=1) : 4*t∣p+1 := by
    have h : t∣block n p := Nat.dvd_of_factorization_pos (show weight n p t≠0 by
      have := Nat.odd_iff.mp o;omega)
    have co : Nat.Coprime 4 t := by
      have two := pr.coprime_iff_not_dvd.mpr (fun d=>t2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
      exact two.symm.pow_left 2
    simpa [block,one,add_comm] using co.mul_dvd_of_dvd_of_dvd four h

  /- A finite list for the exceptional endpoint, adapting the Graham path weights in #63680. -/
  have large_simple_impossible {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
      (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
      (hKK : K ≤ K' ∧
        (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
      (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
      (hm : 10 ≤ m) (p0 : ℕ) (hp0P : p0∈P) (hp059 : 59≤p0) (h3d : 3∣p0+1) : False := by
    obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
    let β (p : ℕ) : ℚ := if p=3 then (4/3)*(((p0:ℚ)+1)/((p0:ℚ)-1)) else ((p:ℚ)+1)/((p:ℚ)-1)
    have low : (59:ℚ)≤p0 := by exact_mod_cast hp059
    have d : (0:ℚ)<p0-1 := by linarith
    have frac : ((p0:ℚ)+1)/(p0-1) ≤ 30/29 := (div_le_iff₀ d).mpr (by linarith)
    have flo : (1:ℚ)≤((p0:ℚ)+1)/(p0-1) := (le_div_iff₀ d).mpr (by linarith)
    have b3 : β 3=4/3*(((p0:ℚ)+1)/(p0-1)) := by simp [β]
    have bd (p : ℕ) (ne:p≠3) : β p=((p:ℚ)+1)/((p:ℚ)-1) := if_neg ne
    have bp : β p0=((p0:ℚ)+1)/((p0:ℚ)-1) := bd _ (by omega)
    have b7 : β 7=4/3 := by rw [bd 7 (by decide)];norm_num
    have b31 : β 31=16/15 := by rw [bd 31 (by decide)];norm_num
    have b127 : β 127=64/63 := by rw [bd 127 (by decide)];norm_num
    have hB : ∀p∈P,1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
      intro p hp
      by_cases eq : p=3
      · subst p;rw [b3];norm_num;constructor <;> linarith
      · rw [bd _ eq];exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
    apply master hP hN hK hKK E hm β hB
    · intro p hp c hc hd _ hne
      by_cases eq : c=3
      · subst c
        obtain rfl : p=p0 := S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp p0 hp0P hd h3d
        rw [b3,bp];norm_num
      · exact False.elim (hne (bd _ eq))
    · rw [b3,b7,b31,b127]
      refine ⟨by linarith,by norm_num,by norm_num,by norm_num⟩
    · rw [b3,b7,b31,b127];linarith

  have exceptional_below {n : ℕ} {N : Finset ℕ}
      (h : Erdos1052.IsUnitaryPerfect n)
      (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
      (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
      (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
      (hlarge : 64 ≤ padicValNat 2 n) (four : 4∣padicValNat 2 n)
      (u : ℕ) (hu : u∈n.primeFactors.erase 2) (out : u∉N) (res : u%3=2) : u<59 := by
    by_contra! large
    have hn0 : n≠0 := h.2.ne'
    have hfac : n.factorization 2=padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
    rw [←hfac] at hlarge
    have hm : 10≤n.factorization 2 := by omega
    have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
    have E := kernel_balance h h2 hs
    have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
      fun p hp => by
        have h1 := (Finset.mem_filter.mp hp).1
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
    have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
      obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
      have hzpf := Finset.mem_of_mem_erase h1
      exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
        (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
          (Nat.dvd_of_mem_primeFactors hzpf)⟩
    have hK : ∀ c : ℕ, c.Prime →
        c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
        c ∈ N := fun c hc hd => by
      obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
      obtain ⟨hzp, hzN, _⟩ := hMmem z hz
      rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
      exact hzN
    have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
        ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
      Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
    have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
    have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
        ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
      have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
        Finset.prod_nonneg fun z hz => by
          have := hNq z hz
          exact div_nonneg (by linarith) (by linarith)
      have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
            (1 + z ^ n.factorization z) : ℕ) : ℚ) /
          ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
          ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
        push_cast
        rw [← Finset.prod_div_distrib]
        refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
          (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
            (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
              linarith))
        · positivity
        · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
          have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
          have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
            calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
              _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
          have hzpos : (0 : ℚ) < z := by linarith
          rw [div_le_iff₀ (by linarith)]
          have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
            rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
            linarith
          nlinarith
      calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
            mul_le_mul_of_nonneg_right hratio hΛ0
        _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun z hz => ?_
            have := hNq z hz
            have hzpos : (z : ℚ) ≠ 0 := by linarith
            have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
            field_simp
        _ ≤ 2101 / 2097 := hΛ
    exact large_simple_impossible hP hN hK ⟨hK1,hK2⟩ E hm u (mem_filter.mpr ⟨hu,out⟩) large
      (Nat.dvd_of_mod_eq_zero (by omega))

  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max A B,?_⟩
  intro n up _ S spec floor budget _ four pure three twoSum large lower mark
  obtain ⟨z,mz,_,_,z24,_,_,_,_,_,_,zsq,_,zeven,_⟩:=mark
  obtain ⟨q,mq,bq,t,mt,chain,last⟩:=reachable up (by omega) four three
  have ne : q≠z := fun eq=> (Nat.not_even_iff_odd.mpr bq) (eq ▸ zeven)
  have special {u : ℕ} (mu : u∈receivers n) (odd : Odd (n.factorization u))
      (h : u=t ∨ Odd (weight n u t)) : padicValNat 2 n ≤ max A B := by
    obtain ⟨one,v3,unique⟩:=exceptional up spec floor budget large three mu odd
    have um:=mem_erase.mp mu
    have uf:=mem_filter.mp um.2
    have pu:=Nat.prime_of_mem_primeFactors uf.1
    have noS : u∉S := fun mem=>by
      have lowerTwo:=(pu.pow_dvd_iff_le_factorization up.2.ne').mp ((spec u).mp mem).2.2
      omega
    have sn : ∀r∈n.primeFactors,r≠2 → r∉S → n.factorization r=1 := by
      intro r hr r2 nr
      exact LTS1052S4E.force_simple up (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
        (fun sq=>nr ((spec r).mpr ⟨Nat.prime_of_mem_primeFactors hr,r2,sq⟩))
    have bound:=exceptional_below up (fun r (hr:r∈S)=>⟨((spec r).mp hr).1,floor r hr⟩)
      budget sn large four u (mem_erase.mpr ⟨um.1,uf.1⟩) noS uf.2
    have no9 : ¬9∣u+1 := fun dv=>by
      have lo:=(Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mp (show 3^2∣u+1 from dv)
      change 2≤(u+1).factorization 3 at lo
      rw [v3] at lo
      omega
    have test : ∀v:Fin 59, (v:ℕ).Prime → (v:ℕ)≠2 → (v:ℕ)%3=2 → ¬9∣(v:ℕ)+1 →
        (v:ℕ)∈({5,11,23,29,41,47}:Finset ℕ) := by decide
    have list:=test ⟨u,bound⟩ pu um.1 uf.2 no9
    exact (first n up S spec floor budget large four pure three lower twoSum z mz z24 zsq zeven
      q mq ne bq t mt chain ⟨u,mu,list,one,v3,unique,h⟩).trans (le_max_left ..)
  rcases last with (ot|⟨p,mp,hit,p3,odd⟩) | ⟨p,mp,hit,p12,odd,even,more⟩
  · exact special mt ot (Or.inl rfl)
  · have pr : p∈receivers n := mem_erase.mpr
      ⟨ne_of_mem_erase mp,mem_filter.mpr ⟨mem_of_mem_erase mp,p3⟩⟩
    exact special pr odd (Or.inr hit)
  · have pt:=Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase mt)).1
    exact (second n up S spec floor budget large four pure three lower twoSum z mz z24 zsq zeven
      q mq ne bq t mt chain ⟨p,mp,hit,p12,odd,even,more,simple_size pt (ne_of_mem_erase mt) hit more⟩).trans (le_max_right ..)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H1_R1_H2_R1
