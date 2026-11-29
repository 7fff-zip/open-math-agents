import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import Mathlib

/-!
# Collision-free subtrees of incomparable marked edges

The fixed odd core pays for every incomparable smaller child containing a
repeated odd factor, or two branches that meet at any depth. The cost is at
most the number of prime factors of the core counted with multiplicity.
The source need not be the binary seed, since cutting the actual support
forest below the children gives an exact new product balance.

The remaining collision-free smaller-child trees either form a chain (H1)
or genuinely branch (H2). Both hypotheses follow from the original width
bound. The descending source partition follows drdedge, commit 3b18bad765.
The one-parent bound and the edge-antichain ordering are from the upstream
fork-width reduction. Prior PR 76934 selects by distance to a power of two.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R3

open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
open scoped Classical

/-- Every incomparable marked child whose full odd-prime expansion has a
repeated prime occurrence is charged to an occurrence of a prime of c. -/
theorem marked_cut_bound {c a : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (hc : Odd c) (ha : 0<a)
    (prime : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (balance : (∏ q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q)) *
      (∏ p∈S,(1+p)) = (2*(2^a*c))*(∏ p∈S,p))
    (marks : ∀ e∈A, e.1∈S ∧ e.2∈S ∧ e.2 ∣ 1+e.1)
    (anti : ∀ e∈A, ∀ f∈A, e≠f →
      ¬Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣1+x) e.2 f.1) :
    let reach := Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y ∣ x+1)
    let collision := fun p : ℕ => ∃ x u v r : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
        u*v ∣ x+1 ∧ reach u r ∧ reach v r
    (∀ e∈A, collision e.2) → A.card ≤ c.primeFactorsList.length := by
  classical
  intro _ _ bad
  have split_two_sources (P : Finset ℕ) (F G M : ℕ)
      (pr : ∀p∈P,p.Prime ∧ 2<p)
      (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
      ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
        F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
    classical
    induction P using Finset.strongInduction generalizing F G with
    | H P ih =>
      by_cases ne : P.Nonempty
      · let p := P.max' ne
        have pm : p∈P := P.max'_mem _
        have prime := (pr p pm).1
        have positive := prime.pos
        have last (q) (hq:q∈P) := P.le_max' q hq
        have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
          intro d
          have le := Nat.le_of_dvd (Nat.succ_pos q) d
          have lq := last q hq
          by_cases same : p=q
          · subst q
            have un := (Nat.dvd_add_right (dvd_refl p)).mp d
            exact prime.not_dvd_one un
          · have qp : q+1=p := by omega
            have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
            have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
            obtain ⟨_,py⟩ := po
            obtain ⟨_,qy⟩ := qo
            omega
        have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
        rw [←eq] at rhs
        have fg : p∣F ∨ p∣G := by
          rcases prime.dvd_mul.mp rhs with h|h
          · exact prime.dvd_mul.mp h
          · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
            exact (ndiv q hq d).elim
        let T := P.erase p
        have smaller : T ⊂ P := erase_ssubset pm
        have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
        rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
        rcases fg with ⟨f,hf⟩|⟨g,hg⟩
        · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
            apply Nat.eq_of_mul_eq_mul_left positive
            dsimp [T]
            rw [hf] at eq
            linear_combination eq
          obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
          have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
          have l : p∉L := fun h=>outside (mem_union_left _ h)
          have r : p∉R := fun h=>outside (mem_union_right _ h)
          refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
          · rw [insert_union,un,insert_erase pm]
          · rw [prod_insert l,prod_insert l,hf]
            linear_combination p*left
        · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
            apply Nat.eq_of_mul_eq_mul_left positive
            dsimp [T]
            rw [hg] at eq
            linear_combination eq
          obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
          have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
          have l : p∉L := fun h=>outside (mem_union_left _ h)
          have r : p∉R := fun h=>outside (mem_union_right _ h)
          refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
          · rw [union_insert,un,insert_erase pm]
          · rw [prod_insert r,prod_insert r,hg]
            linear_combination p*right
      · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
        subst P
        exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

  let shifts (S : Finset ℕ) := ∏ p ∈ S, (p+1)

  let supportProd (S : Finset ℕ) := ∏ p ∈ S, p

  let Dyadic (F c : ℕ) (S : Finset ℕ) : Prop :=
    ∃ k : ℕ, F * shifts S = (2^k*c) * supportProd S

  have split_dyadic {x y c : ℕ} {S : Finset ℕ}
      (hc : Odd c) (pr : ∀ p ∈ S, p.Prime ∧ 2 < p) (h : Dyadic (x*y) c S) :
      ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=S ∧ ∃ u v : ℕ, u*v=c ∧
        Dyadic x u L ∧ Dyadic y v R := by
    obtain ⟨k,hk⟩ := h
    obtain ⟨L,R,dis,un,U,V,eq,left,right⟩ := split_two_sources S x y (2^k*c) pr hk
    refine ⟨L,R,dis,un,ordCompl[2] U,ordCompl[2] V,?_,?_,?_⟩
    · rw [← Nat.ordCompl_mul,eq,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two]
      exact fun ht => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr ht)
    · exact ⟨U.factorization 2, by rw [show 2 ^ U.factorization 2 * ordCompl[2] U = U from
         Nat.ordProj_mul_ordCompl_eq_self U 2]; exact left⟩
    · exact ⟨V.factorization 2, by rw [show 2 ^ V.factorization 2 * ordCompl[2] V = V from
         Nat.ordProj_mul_ordCompl_eq_self V 2]; exact right⟩

  have dyadic_merge {u v i j : ℕ} {L R : Finset ℕ}
      (dis : Disjoint L R) (left : Dyadic u i L) (right : Dyadic v j R) :
      Dyadic (u*v) (i*j) (L∪R) := by
    obtain ⟨s,left⟩ := left
    obtain ⟨t,right⟩ := right
    refine ⟨s+t,?_⟩
    unfold shifts supportProd at *
    rw [Finset.prod_union dis,Finset.prod_union dis,pow_add]
    linear_combination v*(∏ p ∈ R, (p+1))*left + (2^s*i*(∏ p ∈ L,p))*right

  have length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
    simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

  have charged_factors (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p)
      {c : ℕ} {S : Finset ℕ} (hc : Odd c) (pr : ∀ p ∈ S, p.Prime ∧ 2 < p)
      (bal : Dyadic l.prod c S) :
      ∃ d f : ℕ, d*f=l.prod ∧ d.primeFactorsList.length ≤ c.primeFactorsList.length ∧
        ∃ A B : Finset ℕ, Disjoint A B ∧ A∪B=S ∧ Dyadic d c A ∧ Dyadic f 1 B := by
    classical
    induction l generalizing c S with
    | nil => exact ⟨1,1,by simp,by simp,S,∅,by simp,by simp,bal,0,by simp [shifts,supportProd]⟩
    | cons p ps ih =>
      have pp := hl p (by simp)
      have plist (q : ℕ) (hq : q ∈ ps) := hl q (by simp [hq])
      have pspos : 0 < ps.prod := List.prod_pos (fun q hq => (plist q hq).pos)
      obtain ⟨L,R,dis,un,u,v,uv,hL,hR⟩ := split_dyadic hc pr bal
      have odds := Nat.odd_mul.mp (uv ▸ hc : Odd (u*v))
      have inR {q : ℕ} (hq : q ∈ R) := pr q (un ▸ mem_union_right L hq)
      obtain ⟨d,f,df,cap,A,B,dAB,AB,hA,hB⟩ := ih plist odds.2 (fun _ => inR) hR
      have dfpos : 0 < d*f := df ▸ pspos
      have dpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at dfpos)
      have inA : A⊆R := AB ▸ subset_union_left
      have inB : B⊆R := AB ▸ subset_union_right
      have dLA := Finset.disjoint_of_subset_right inA dis
      have dLB := Finset.disjoint_of_subset_right inB dis
      by_cases one : u=1
      · subst u
        simp only [one_mul] at uv
        subst v
        refine ⟨d,p*f,by rw [List.prod_cons,←df]; ring,cap,A,L∪B,?_,?_,hA,?_⟩
        · exact Finset.disjoint_union_right.mpr ⟨dLA.symm,dAB⟩
        · rw [←un,←AB]; ac_rfl
        · simpa only [one_mul] using dyadic_merge dLB hL hB
      · have cost : 0 < u.primeFactorsList.length := by
          by_contra! no
          have hn : u.primeFactorsList=[] := List.length_eq_zero_iff.mp (by omega)
          have prod := Nat.prod_primeFactorsList odds.1.pos.ne'
          rw [hn,List.prod_nil] at prod
          exact one prod.symm
        refine ⟨p*d,f,by rw [List.prod_cons,←df]; ring,?_,L∪A,B,?_,?_,?_,hB⟩
        · rw [length_mul pp.ne_zero dpos.ne', Nat.primeFactorsList_prime pp, ←uv,
            length_mul odds.1.pos.ne' odds.2.pos.ne']
          simpa using (by omega : 1+d.primeFactorsList.length ≤ u.primeFactorsList.length+v.primeFactorsList.length)
        · exact Finset.disjoint_union_left.mpr ⟨dLB,dAB⟩
        · rw [←un,←AB]; exact Finset.union_assoc _ _ _
        · rw [←uv]; exact dyadic_merge dLA hL hA

  have keep_denominator {x c : ℕ} {S : Finset ℕ} (hx : 0 < x) (hc : Odd c)
      (pr : ∀ p ∈ S, p.Prime ∧ 2 < p) (bal : Dyadic x c S) :
      ∃ d : ℕ, d ∣ x ∧ d.primeFactorsList.length ≤ c.primeFactorsList.length ∧
        (∃ B ⊆ S, Dyadic (x/d) 1 B) ∧
        ∀ y : ℕ, d ∣ y → y ∣ x → ∃ V ⊆ S, Dyadic y c V := by
    classical
    obtain ⟨d,f,df,cap,A,B,dis,un,hA,hB⟩ := charged_factors x.primeFactorsList
      (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) hc pr
      (by simpa only [Nat.prod_primeFactorsList hx.ne'] using bal)
    rw [Nat.prod_primeFactorsList hx.ne'] at df
    have dpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at df; omega)
    refine ⟨d,⟨f,df.symm⟩,cap,?_,?_⟩
    · refine ⟨B,un ▸ subset_union_right,?_⟩
      rwa [←df,Nat.mul_div_cancel_left _ dpos]
    intro y dy yx
    obtain ⟨e,ye⟩ := dy
    obtain ⟨z,xz⟩ := yx
    have ff : f = e*z := by
      apply Nat.eq_of_mul_eq_mul_left dpos
      rw [df,xz,ye,Nat.mul_assoc]
    obtain ⟨k,hk⟩ := hB
    simp only [mul_one] at hk
    have pB (p : ℕ) (hp : p ∈ B) := pr p (un ▸ mem_union_right A hp)
    obtain ⟨U,V,_,uv,C,D,cd,hh,_⟩ := split_two_sources B e z (2^k) pB (ff ▸ hk)
    obtain ⟨k',_,eqC⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (cd ▸ dvd_mul_right C D : C ∣ 2^k)
    have us : U ⊆ B := uv ▸ subset_union_left
    have ua : Disjoint A U := Finset.disjoint_of_subset_right us dis
    refine ⟨A∪U,?_,?_⟩
    · rw [←un]
      exact Finset.union_subset_union (fun _ hx => hx) us
    · rw [ye]
      simpa only [mul_one] using dyadic_merge ua hA
        (show Dyadic e 1 U from ⟨k',by simpa only [mul_one,← eqC] using hh⟩)

  let Completed (c a : ℕ) (S : Finset ℕ) : Prop :=
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) ∧
    (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
         (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)

  have primes_gt_two {c a : ℕ} {S : Finset ℕ} (ha : 0<a) (E : Completed c a S) :
      ∀ p ∈ S, p.Prime ∧ 2<p := by
    intro p hp
    have s := E.1 p hp
    refine ⟨s.1,lt_of_le_of_ne s.1.two_le ?_⟩
    rintro rfl
    exact s.2 (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)

  have relative_dyadic {x H c : ℕ} {S : Finset ℕ} (hx : 0 < x) (hc : Odd c)
      (pr : ∀ p ∈ S, p.Prime ∧ 2 < p) (bal : Dyadic (x*H) c S) :
      ∃ d : ℕ, d ∣ x ∧ d.primeFactorsList.length ≤ (c/c.gcd H).primeFactorsList.length ∧
        (∃ B ⊆ S, Dyadic (x/d) 1 B) ∧
        ∀ y : ℕ, d ∣ y → y ∣ x → ∃ V ⊆ S, Dyadic (y*H) c V := by
    classical
    let g := c.gcd H
    let C := c/g
    let K := H/g
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hc.pos
    have gc : g*C=c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c H)
    have gh : g*K=H := Nat.mul_div_cancel' (Nat.gcd_dvd_right c H)
    have oc := (Nat.odd_mul.mp (gc ▸ hc : Odd (g*C))).2
    obtain ⟨k,hk⟩ := bal
    have smaller : Dyadic (x*K) C S := by
      refine ⟨k,Nat.eq_of_mul_eq_mul_left gp ?_⟩
      calc g*(x*K*shifts S) = (x*(g*K))*shifts S := by ring
           _ = (2^k*c)*supportProd S := by rwa [gh]
           _ = _ := by rw [←gc]; ring
    obtain ⟨L,R,dis,un,u,v,uv,left,right⟩ := split_dyadic oc pr smaller
    have odds := Nat.odd_mul.mp (uv ▸ oc : Odd (u*v))
    have pL (p : ℕ) (hp : p ∈ L) := pr p (un ▸ mem_union_left R hp)
    obtain ⟨d,dv,cap,pure,keep⟩ := keep_denominator hx odds.1 pL left
    refine ⟨d,dv,cap.trans ?_,?_,?_⟩
    · change _ ≤ C.primeFactorsList.length
      rw [←uv,length_mul odds.1.pos.ne' odds.2.pos.ne']; omega
    · obtain ⟨B,bL,hB⟩ := pure
      exact ⟨B,bL.trans (un ▸ subset_union_left),hB⟩
    intro y dy yx
    obtain ⟨U,sU,hU⟩ := keep y dy yx
    have dUR := Finset.disjoint_of_subset_left sU dis
    have sub : U∪R ⊆ S := un ▸ Finset.union_subset_union sU (fun _ hp => hp)
    obtain ⟨l,hl⟩ := dyadic_merge dUR hU right
    rw [uv] at hl
    refine ⟨U∪R,sub,l,?_⟩
    calc (y*H)*shifts (U∪R) = g*((y*K)*shifts (U∪R)) := by rw [←gh]; ring
         _ = g*((2^l*C)*supportProd (U∪R)) := congrArg (g* ·) hl
         _ = _ := by rw [←gc]; ring

  let Descends (p q : ℕ) : Prop :=
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y ∣ x+1) p q

  have force_mem {S : Finset ℕ} {x k p : ℕ} (pr : ∀ r ∈ S, r.Prime)
      (pp : p.Prime) (odd : 2<p) (bal : x*shifts S=2^k*supportProd S)
      (source : p ∣ x*shifts S) : p ∈ S := by
    rw [bal] at source
    rcases pp.dvd_mul.mp source with two | factors
    · exact False.elim (odd.ne'
        ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow two)))
    · obtain ⟨r,hr,div⟩ := (pp.prime.dvd_finsetProd_iff _).mp factors
      exact ((Nat.prime_dvd_prime_iff_eq pp (pr r hr)).mp div) ▸ hr

  have descendants_in_group {S : Finset ℕ} {F p q : ℕ}
      (pr : ∀ r ∈ S, r.Prime) (bal : Dyadic F 1 S)
      (pp : p.Prime) (odd : 2<p) (pd : p ∣ F) (path : Descends p q) : q ∈ S := by
    obtain ⟨k,hk⟩ := bal
    simp only [mul_one] at hk
    induction path with
    | refl => exact force_mem pr pp odd hk (dvd_mul_of_dvd_left pd _)
    | @tail x y _ edge ih =>
      exact force_mem pr edge.1 edge.2.1 hk
        (dvd_mul_of_dvd_right (edge.2.2.trans (Finset.dvd_prod_of_mem (fun r => r+1) ih)) _)

  let CollidingFork (p : ℕ) : Prop :=
    ∃ x u v r : ℕ, Descends p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
      u*v ∣ x+1 ∧ Descends u r ∧ Descends v r

  have pure_factor {S : Finset ℕ} {F q : ℕ}
      (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic F 1 S) (qd : q∣F) :
      ∃ B ⊆ S, Dyadic q 1 B := by
    obtain ⟨z,rfl⟩ := qd
    obtain ⟨L,R,_,un,u,v,uv,hL,_⟩ := split_dyadic (by decide : Odd (1:ℕ)) pr bal
    obtain rfl := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_right u v)
    exact ⟨L,un ▸ subset_union_left,hL⟩

  have remove_root {S : Finset ℕ} {z : ℕ}
      (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic z 1 S) (pz : z.Prime) (oz : 2<z) :
      ∃ U ⊆ S, Dyadic (z+1) 1 U := by
    obtain ⟨k,hk⟩ := bal
    simp only [mul_one] at hk
    have hz := force_mem (fun p h => (pr p h).1) pz oz hk (dvd_mul_right z (shifts S))
    refine ⟨S.erase z,erase_subset ..,k,?_⟩
    simp only [mul_one]
    unfold shifts supportProd at *
    rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hz,←Finset.mul_prod_erase S (fun p : ℕ => p) hz] at hk
    apply Nat.eq_of_mul_eq_mul_left pz.pos
    linear_combination hk

  have path_component {S : Finset ℕ} {F p x : ℕ}
      (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic F 1 S) (pd : p ∣ F)
      (pp : p.Prime) (po : 2<p) (path : Descends p x) :
      x.Prime ∧ 2<x ∧ ∃ U ⊆ S, Dyadic x 1 U := by
    induction path with
    | refl => exact ⟨pp,po,pure_factor pr bal pd⟩
    | @tail x y _ edge ih =>
      obtain ⟨xp,xo,T,tS,hT⟩ := ih
      obtain ⟨A,aT,hA⟩ := remove_root (fun t ht => pr t (tS ht)) hT xp xo
      obtain ⟨U,uA,hU⟩ := pure_factor (fun r hr => pr r (tS (aT hr))) hA edge.2.2
      exact ⟨edge.1,edge.2.1,U,uA.trans (aT.trans tS),hU⟩

  have pure_root_no_collision {S : Finset ℕ} {F p : ℕ}
      (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic F 1 S)
      (pp : p.Prime) (po : 2<p) (pd : p∣F) : ¬CollidingFork p := by
    rintro ⟨x,u,v,r,path,up,uo,vp,vo,⟨f,eq⟩,ur,vr⟩
    obtain ⟨xp,xo,T,tS,hT⟩ := path_component pr bal pd pp po path
    obtain ⟨A,aT,hA⟩ := remove_root (fun t ht => pr t (tS ht)) hT xp xo
    rw [eq,Nat.mul_assoc] at hA
    have prA (t : ℕ) (ht : t ∈ A) := pr t (tS (aT ht))
    obtain ⟨L,R,dis,un,U,V,uv,left,right⟩ := split_dyadic (by decide : Odd (1:ℕ)) prA hA
    have u1 : U=1 := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_right U V)
    have v1 : V=1 := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_left V U)
    subst U
    subst V
    have pL (p : ℕ) (hp : p∈L) := (prA p (un ▸ mem_union_left R hp)).1
    have pR (p : ℕ) (hp : p∈R) := (prA p (un ▸ mem_union_right L hp)).1
    exact Finset.disjoint_left.mp dis (descendants_in_group pL left up uo dvd_rfl ur)
      (descendants_in_group pR right vp vo (dvd_mul_right v f) vr)

  have charged_fork_roots {W A : Finset ℕ} {X H c k : ℕ} (hc : Odd c) (hx : 0<X)
      (pr : ∀ p ∈ A, p.Prime ∧ 2<p)
      (bal : (X*H)*(∏ p∈A,(p+1)) = (2^k*c)*(∏ p∈A,p))
      (w : ∀ p∈W, p.Prime ∧ 2<p ∧ p∣X ∧ CollidingFork p) :
      W.card ≤ (c/c.gcd H).primeFactorsList.length := by
    obtain ⟨d,dv,cap,⟨B,sub,hB⟩,_⟩ := relative_dyadic hx hc pr (show Dyadic (X*H) c A from ⟨k,bal⟩)
    have dp := Nat.pos_of_dvd_of_pos dv hx
    have incl : W ⊆ d.primeFactors := by
      intro p hp
      obtain ⟨pp,po,pd,bad⟩ := w p hp
      apply Nat.mem_primeFactors.mpr
      refine ⟨pp,?_,dp.ne'⟩
      rw [←Nat.mul_div_cancel' dv] at pd
      exact (pp.dvd_mul.mp pd).resolve_right (fun h => pure_root_no_collision (fun r hr => pr r (sub hr))
        hB pp po h bad)
    exact (Finset.card_le_card incl).trans ((List.toFinset_card_le d.primeFactorsList).trans cap)

  let SupportPath (S : Finset ℕ) (p q : ℕ) : Prop :=
    Relation.ReflTransGen (fun x y : ℕ => y∈S ∧ y ∣ x+1) p q

  have smaller_child {p q : ℕ} (pp : p.Prime) (po : 2<p)
      (qp : q.Prime) (qo : 2<q) (edge : q∣p+1) : q<p := by
    have bound := Nat.le_of_dvd (Nat.succ_pos p) edge
    by_contra! bad
    have e : q=p ∨ q=p+1 := by omega
    rcases e with rfl|rfl
    · exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp edge)
    · obtain ⟨i,eq1⟩ := pp.odd_of_ne_two po.ne'
      obtain ⟨j,eq2⟩ := qp.odd_of_ne_two qo.ne'
      omega

  have along_le {S : Finset ℕ} {p q : ℕ} (pr : ∀ r∈S, r.Prime ∧ 2<r)
      (mem : p∈S) (path : SupportPath S p q) : q∈S ∧ q≤p := by
    induction path with
    | refl => exact ⟨mem,le_rfl⟩
    | @tail x y _ edge ih =>
      have lt := smaller_child (pr x ih.1).1 (pr x ih.1).2 (pr y edge.1).1 (pr y edge.1).2 edge.2
      exact ⟨edge.1,lt.le.trans ih.2⟩

  have colliding_fork_antichain {c a : ℕ} {S W : Finset ℕ} (hc : Odd c) (ha : 0<a)
      (full : Completed c a S) (ws : W⊆S)
      (anti : ∀ p∈W, ∀ q∈W, SupportPath S p q → p=q)
      (collides : ∀ p∈W, CollidingFork p) : W.card ≤ c.primeFactorsList.length := by
    classical
    let A := S.filter (fun z => ∃ w∈W, SupportPath S w z)
    let U := S \ A
    have aS : A⊆S := Finset.filter_subset _ _
    have wA : W⊆A := fun _ hp => Finset.mem_filter.mpr ⟨ws hp,_,hp,.refl⟩
    have pr := primes_gt_two ha full
    have outside : ∀ q ∈ U∪W, ∀ p∈A, ¬ q∣p+1 := by
      intro q hq p hp dv
      obtain ⟨pS,w,hw,path⟩ := Finset.mem_filter.mp hp
      have qS : q∈S := (Finset.mem_union.mp hq).elim (fun h => (Finset.mem_sdiff.mp h).1) (fun h => ws h)
      have path' := path.tail (show q∈S ∧ q∣p+1 from ⟨qS,dv⟩)
      rcases Finset.mem_union.mp hq with qU|qW
      · exact (Finset.mem_sdiff.mp qU).2 (Finset.mem_filter.mpr ⟨qS,w,hw,path'⟩)
      · have same := anti w hw q qW path'
        have le := (along_le pr (ws hw) path).2
        have lt := smaller_child (pr p pS).1 (pr p pS).2 (pr q qS).1 (pr q qS).2 dv
        omega
    let F := ∏ q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q)
    have fullBal : F*shifts S = (2^(a+1)*c)*supportProd S := by
      have raw := full.2
      simpa only [F,shifts,supportProd,pow_succ,Nat.add_comm 1,Nat.mul_comm (2:ℕ) (2^a*c),
        Nat.mul_assoc,Nat.mul_comm c 2] using raw
    have dUA : Disjoint U A := Finset.sdiff_disjoint
    have uA : U∪A=S := Finset.sdiff_union_of_subset aS
    have dUW : Disjoint U W := Finset.disjoint_of_subset_right wA dUA
    have supplies (q : ℕ) (hq : q∈U∪W) : q∣F*shifts U := by
      have qs : q∈S := (Finset.mem_union.mp hq).elim (fun hh => (Finset.mem_sdiff.mp hh).1) (fun hh => ws hh)
      have divide := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) qs) (2^(a+1)*c)
      rw [←fullBal,show shifts S=shifts U*shifts A by
        unfold shifts; rw [←uA,Finset.prod_union dUA]] at divide
      rw [←Nat.mul_assoc] at divide
      exact ((pr q qs).1.dvd_mul.mp divide).resolve_right (fun d => by
        obtain ⟨p,hp,v⟩ := ((pr q qs).1.prime.dvd_finsetProd_iff _).mp d
        exact outside q hq p hp v)
    have primeUW (q : ℕ) (hq : q ∈ U∪W) := (pr q ((Finset.mem_union.mp hq).elim
      (fun hu => (Finset.mem_sdiff.mp hu).1) (fun hw => ws hw))).1
    have supply : (∏ q∈U∪W,q) ∣ F*shifts U := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq ne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primeUW p hp) (primeUW q hq)).mpr ne)
      · exact supplies
    rw [Finset.prod_union dUW] at supply
    obtain ⟨H,eq⟩ := supply
    have uPos : 0<supportProd U := Finset.prod_pos (fun r h => (pr r (Finset.mem_sdiff.mp h).1).1.pos)
    have wPos : 0<supportProd W := Finset.prod_pos (fun r h => (pr r (ws h)).1.pos)
    have cut : (supportProd W*H)*shifts A=(2^(a+1)*c)*supportProd A := by
      apply Nat.eq_of_mul_eq_mul_left uPos
      have hsum : shifts S=shifts U*shifts A := by unfold shifts; rw [←uA,Finset.prod_union dUA]
      have idsum : supportProd S=supportProd U*supportProd A := by unfold supportProd; rw [←uA,Finset.prod_union dUA]
      rw [hsum,idsum,←Nat.mul_assoc F,eq] at fullBal
      linear_combination fullBal
    have paid := charged_fork_roots (W:=W) hc wPos (fun r hr => pr r (aS hr)) cut
      (fun p hp => ⟨(pr p (ws hp)).1,(pr p (ws hp)).2,Finset.dvd_prod_of_mem (fun q : ℕ => q) hp,collides p hp⟩)
    have gpos := Nat.gcd_pos_of_pos_left H hc.pos
    have gc := Nat.mul_div_cancel' (Nat.gcd_dvd_left c H)
    have qpos : 0<c/c.gcd H := Nat.div_pos (Nat.le_of_dvd hc.pos (Nat.gcd_dvd_left c H)) gpos
    have adj := length_mul gpos.ne' qpos.ne'
    rw [gc] at adj
    omega

  let RealEdge (S : Finset ℕ) (x y : ℕ) : Prop := x∈S ∧ y∈S ∧ y ∣ 1+x

  have support_path_real {S : Finset ℕ} {p q : ℕ} (hp : p∈S) (path : SupportPath S p q) :
      q ∈ S ∧ Relation.ReflTransGen (RealEdge S) p q := by
    induction path with
    | refl => exact ⟨hp,.refl⟩
    | @tail x y _ edge ih =>
      exact ⟨edge.1,ih.2.tail ⟨ih.1,edge.1,by simpa only [Nat.add_comm 1] using edge.2⟩⟩

  have colliding_marked_edges {c a : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
      (hc : Odd c) (ha : 0<a) (full : Completed c a S)
      (marks : ∀ e∈A, e.1∈S ∧ e.2∈S ∧ e.2 ∣ 1+e.1)
      (anti : ∀ e∈A, ∀ f∈A, e≠f →
        ¬Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y ∣ 1+x) e.2 f.1)
      (bad : ∀ e∈A, CollidingFork e.2) : A.card ≤ c.primeFactorsList.length := by
    classical
    let W := A.image Prod.snd
    have lo (r : ℕ) (hr : r∈S) := (primes_gt_two ha full r hr).2
    have bn : 2^a*c≠0 := mul_ne_zero (by positivity) hc.pos.ne'
    have unique := @unique_parent (2^a*c) _ S bn lo full.1 full.2
    have inj : Set.InjOn Prod.snd (↑A : Set (ℕ×ℕ)) := by
      intro e he f hf eq
      have ep := marks e he
      have fp := marks f hf
      apply Prod.ext _ eq
      exact unique ep.2.1 ep.1 fp.1 ep.2.2 (eq ▸ fp.2.2)
    have wS : W⊆S := by
      rintro r hr
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
      exact (marks e he).2.1
    have collision (r : ℕ) (hr : r∈W) : CollidingFork r := by
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
      exact bad e he
    have antiW (p : ℕ) (hp : p∈W) (q : ℕ) (hq : q∈W) (path : SupportPath S p q) : p=q := by
      by_contra ne
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
      have em := marks e he
      have fm := marks f hf
      have path' := (support_path_real em.2.1 path).2
      rcases path'.cases_tail with rev|⟨z,head,edge⟩
      · exact ne rev.symm
      · have zp : z=f.1 := unique fm.2.1 edge.1 fm.1 edge.2.2 fm.2.2
        exact anti e he f hf (fun eq => ne (congrArg Prod.snd eq)) (zp ▸ head)
    have bound := colliding_fork_antichain hc ha full wS antiW collision
    rw [show W.card=A.card from Finset.card_image_of_injOn inj] at bound
    exact bound

  exact colliding_marked_edges hc ha ⟨prime,balance⟩ marks anti bad

/-- The entire remaining smaller-child expansion is one collision-free chain,
possibly ending immediately at a Mersenne prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      let reach := Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y ∣ x+1)
      let collision := fun p : ℕ => ∃ x u v r : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
        u*v ∣ x+1 ∧ reach u r ∧ reach v r
      let branches := fun p : ℕ => ∃ x u v : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧
        u<v ∧ u ∣ x+1 ∧ v ∣ x+1
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) →
        (∀ e∈A, ¬collision e.2 ∧ ¬branches e.2) → A.card ≤ B

/-- The remaining smaller-child expansion branches and all its branches
stay free of internal collisions. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      let reach := Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y ∣ x+1)
      let collision := fun p : ℕ => ∃ x u v r : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
        u*v ∣ x+1 ∧ reach u r ∧ reach v r
      let branches := fun p : ℕ => ∃ x u v : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧
        u<v ∧ u ∣ x+1 ∧ v ∣ x+1
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) →
        (∀ e∈A, ¬collision e.2 ∧ branches e.2) → A.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1 := by
  classical
  intro chain fork c hc powerful
  obtain ⟨L,chains⟩ := chain c hc powerful
  obtain ⟨F,forks⟩ := fork c hc powerful
  refine ⟨c.primeFactorsList.length+L+F,?_⟩
  intro a S b u children smaller marked high edge ha hs sub prime balance A aHigh anti
  let reach := Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y ∣ x+1)
  let collision := fun p : ℕ => ∃ x u v r : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
        u*v ∣ x+1 ∧ reach u r ∧ reach v r
  let branches := fun p : ℕ => ∃ x u v : ℕ, reach p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧
        u<v ∧ u ∣ x+1 ∧ v ∣ x+1
  let C := A.filter (fun e => collision e.2)
  let T := A.filter (fun e => ¬collision e.2)
  let U := T.filter (fun e => ¬branches e.2)
  let V := T.filter (fun e => branches e.2)
  have cA : C⊆A := Finset.filter_subset _ _
  have tA : T⊆A := Finset.filter_subset _ _
  have uT : U⊆T := Finset.filter_subset _ _
  have vT : V⊆T := Finset.filter_subset _ _
  have uA := uT.trans tA
  have vA := vT.trans tA
  have marks (e : ℕ×ℕ) (he : e∈C) : e.1∈S ∧ e.2∈S ∧ e.2∣1+e.1 := by
    obtain ⟨pe,ce⟩ := fibre_mem (F:=smaller) (Finset.mem_filter.mp (aHigh (cA he))).1
    have m := Finset.mem_filter.mp (Finset.mem_filter.mp ce).1
    exact ⟨pe,m.1,m.2⟩
  have cost := marked_cut_bound hc (by omega : 0<a) prime balance marks
    (fun e he f hf ne => anti e (cA he) f (cA hf) ne) (fun e he => (Finset.mem_filter.mp he).2)
  have unary := chains a S ha hs sub prime balance U (uA.trans aHigh)
    (fun e he f hf ne => anti e (uA he) f (uA hf) ne)
    (fun e he => ⟨(Finset.mem_filter.mp (uT he)).2,(Finset.mem_filter.mp he).2⟩)
  have multi := forks a S ha hs sub prime balance V (vA.trans aHigh)
    (fun e he f hf ne => anti e (vA he) f (vA hf) ne)
    (fun e he => ⟨(Finset.mem_filter.mp (vT he)).2,(Finset.mem_filter.mp he).2⟩)
  have part : C.card+T.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) (fun e => collision e.2)
  have partT : V.card+U.card=T.card := Finset.card_filter_add_card_filter_not (s:=T) (fun e => branches e.2)
  omega

theorem converse (width : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1) : H1 ∧ H2 := by
  constructor <;> intro c hc pow
  all_goals
    obtain ⟨B,ok⟩ := width c hc pow
    refine ⟨B,?_⟩
    intro a S b u children smaller marked high edge reach collision branches ha hs sub pr eq A subset anti _
    exact ok a S ha hs sub pr eq A subset anti

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R3
