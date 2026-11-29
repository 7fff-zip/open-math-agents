import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2
import Mathlib

/-!
Let a=4k+2 be the exponent of 2 and e the exponent of 19. Split the
ordinary primes into descendants of the two Aurifeuille factors of
2^a+1 and of (19^e+1)/2. Each binary component has a successor whose
shift is divisible by 19. A zero valuation on the component missing 5
would force an impossible Cunningham chain. The component containing
5 has a strict Mersenne path-product bound below its required mass.

For a prime p dividing 2k+1, choose a prime r of minimal v19(r+1)
in (4^p+1)/5. After removing 2 and all powers of 19 from r+1, its
remaining factor D satisfies 18p < 361D. Each layer p^i has a source
with 18p^i < 361D and an ordinary successor. These successors are
distinct across layers of each fixed p.
The children ask for a uniform first-layer cofactor bound and a
successor count for each fixed prime. The converse reconstructs a
unitary perfect integer from each admissible ordinary-prime balance.

M. V. Subbarao and L. J. Warren studied the unitary balance. The
parent is due to MD Boktiar Mahbub Murad. The argument uses Jiho
Lee's no-13 successor estimates and Adam Carter's path and endpoint
bounds. The modulo-11 chain obstruction also occurs in the earlier
repeated-5 work, PR 70429. The board library is distributed under
Apache License 2.0.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2_H2_R1

namespace SimpleValuations
open Finset
open scoped Classical

theorem value_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (q : ℕ) :
    (x*y).factorization q = x.factorization q+y.factorization q := by
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply]

theorem value_product (S : Finset ℕ) (hp : ∀ t∈S, t.Prime) (q : ℕ) :
    (∏t∈S,t).factorization q = if q∈S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert t S notin ih =>
    have tp := hp t (mem_insert_self _ _)
    have rest (r : ℕ) (hr : r∈S) := hp r (mem_insert_of_mem hr)
    rw [prod_insert notin,value_mul tp.pos (prod_pos (fun r hr => (rest r hr).pos)),ih rest]
    by_cases eq : t=q
    · subst q
      simp [tp.factorization_self,notin]
    · simp [tp.factorization,eq,Ne.symm eq]


theorem val_power (p k q : ℕ) (hp : p.Prime) :
    (p^k).factorization q = if p=q then k else 0 := by
  by_cases h : p=q
  · subst q; simp [hp.factorization_pow]
  · simp [hp.factorization_pow,Finsupp.single_apply,h,Ne.symm h]

theorem values {P : Finset ℕ} {X Y a e : ℕ} (xp : 0<X) (yp : 0<Y)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠19)
    (h : X*Y=2^a*19^e*(∏p∈P,p)) (q : ℕ) :
    X.factorization q+Y.factorization q =
       (if 2=q then a else 0)+(if 19=q then e else 0)+(if q∈P then 1 else 0) := by
  have z := congrArg (fun n : ℕ => n.factorization q) h
  rw [value_mul xp yp,value_mul (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<19)))
    (prod_pos (fun p hp => (pr p hp).1.pos)),value_mul (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<19)),
    val_power _ _ _ Nat.prime_two,val_power _ _ _ (by decide : Nat.Prime 19),
    value_product P (fun p hp => (pr p hp).1)] at z
  exact z

theorem reconstruct {P U : Finset ℕ} {X Y a e : ℕ} (xp : 0<X) (yp : 0<Y)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠19) (sub : U⊆P)
    (h : X*Y=2^a*19^e*(∏p∈P,p)) (which : ∀q∈P, q∣X ↔ q∈U) :
    X=2^(X.factorization 2)*19^(X.factorization 19)*(∏p∈U,p) := by
  have up : 0<∏p∈U,p := prod_pos (fun p hp => (pr p (sub hp)).1.pos)
  have two : 2∉U := fun x => (pr 2 (sub x)).2.1 rfl
  have ff : 19∉U := fun x => (pr 19 (sub x)).2.2 rfl
  apply Nat.eq_of_factorization_eq xp.ne' (Nat.mul_pos
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<19))) up).ne'
  intro q
  rw [value_mul (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<19))) up,
      value_mul (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<19)),
      val_power _ _ _ Nat.prime_two,val_power _ _ _ (by decide : Nat.Prime 19),
      value_product U (fun p hp => (pr p (sub hp)).1)]
  by_cases q2 : q=2
  · subst q; simp [two]
  by_cases q19 : q=19
  · subst q; simp [ff]
  simp only [if_neg (Ne.symm q2),if_neg (Ne.symm q19),zero_add]
  have f := values xp yp pr h q
  simp only [if_neg (Ne.symm q2),if_neg (Ne.symm q19),zero_add] at f
  by_cases qP : q∈P
  · rw [if_pos qP] at f
    by_cases qu : q∈U
    · rw [if_pos qu]
      have pos := (pr q qP).1.factorization_pos_of_dvd xp.ne' ((which q qP).mpr qu)
      omega
    · rw [if_neg qu]
      exact Nat.factorization_eq_zero_of_not_dvd (fun d => qu ((which q qP).mp d))
  · have qu : q∉U := fun h => qP (sub h)
    simp only [if_neg qP] at f
    simp only [if_neg qu]
    omega

end SimpleValuations

namespace PrimeComponents
open Finset
open scoped Classical

theorem donor_lt {r p : ℕ} (rp : r.Prime) (r2 : r≠2) (pp : p.Prime) (p2 : p≠2)
    (div : r∣p+1) : r<p := by
  have upper := Nat.le_of_dvd (Nat.succ_pos p) div
  have distinct : r≠p := by
    rintro rfl
    have one : r∣1 := (Nat.dvd_add_right (dvd_refl r)).mp div
    exact rp.not_dvd_one one
  have neq : r≠p+1 := by
    rintro rfl
    have even := even_iff_two_dvd.mp ((pp.odd_of_ne_two p2).add_one)
    exact r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp even).symm
  omega

theorem root_bound {Z a e : ℕ} {V : Finset ℕ} (zp : 0<Z)
    (pr : ∀p∈V,p.Prime ∧ p≠2 ∧ p≠19)
    (bal : Z*(∏p∈V,(p+1))=2^a*19^e*(∏p∈V,p)) :
    ∀p∈V,p≤Z := by
  intro p hp
  let r := V.max' ⟨p,hp⟩
  have hr : r∈V := max'_mem _ _
  have rr := pr r hr
  have dv : r∣Z*(∏t∈V,(t+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hr) _
  rcases rr.1.dvd_mul.mp dv with root | child
  · exact (le_max' V p hp).trans (Nat.le_of_dvd zp root)
  · obtain ⟨t,ht,edge⟩ := rr.1.prime.exists_mem_finset_dvd child
    have strict := donor_lt rr.1 rr.2.1 (pr t ht).1 (pr t ht).2.1 edge
    exact ((not_lt_of_ge (le_max' V t ht)) strict).elim

theorem partition {A B a e : ℕ} {P : Finset ℕ} (ap : 0<A) (bp : 0<B)
    (pa : ¬2∣A) (qa : ¬19∣A) (pb : ¬2∣B) (qb : ¬19∣B)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠19)
    (bal : A*B*(∏p∈P,(p+1))=2^a*19^e*(∏p∈P,p)) :
    ∃ U V : Finset ℕ, Disjoint U V ∧ U∪V=P ∧
    (∀p∈U,p≤A) ∧ (∀p∈V,p≤B) ∧
    (∀q∈P,q∣A → q∈U) ∧ (∀q∈P,q∣B → q∈V) ∧ (∀p∈P,∀q∈P,q∣p+1 → (q∈U ↔ p∈U)) ∧
    a=(∑p∈U,(p+1).factorization 2)+(∑p∈V,(p+1).factorization 2) ∧
    e=(∑p∈U,(p+1).factorization 19)+(∑p∈V,(p+1).factorization 19) ∧
    A*(∏p∈U,(p+1))=2^(∑p∈U,(p+1).factorization 2)*19^(∑p∈U,(p+1).factorization 19)*(∏p∈U,p) ∧
    B*(∏p∈V,(p+1))=2^(∑p∈V,(p+1).factorization 2)*19^(∑p∈V,(p+1).factorization 19)*(∏p∈V,p) := by
  let edge (p q : ℕ) := q∈P ∧ q∣p+1
  let U := P.filter (fun q => ∃r∈P,r∣A ∧ Relation.ReflTransGen edge r q)
  let V := P\U
  let X := A*(∏p∈U,(p+1))
  let Y := B*(∏p∈V,(p+1))
  have us : U⊆P := filter_subset _ _
  have vs : V⊆P := sdiff_subset
  have dis : Disjoint U V := disjoint_sdiff
  have join : U∪V=P := union_sdiff_of_subset us
  have xpos : 0<X := Nat.mul_pos ap (prod_pos (fun _ _ => Nat.succ_pos _))
  have ypos : 0<Y := Nat.mul_pos bp (prod_pos (fun _ _ => Nat.succ_pos _))
  have whole : X*Y=2^a*19^e*(∏p∈P,p) := by
    dsimp only [X,Y]
    rw [show (A*(∏p∈U,(p+1)))*(B*(∏p∈V,(p+1)))=(A*B)*((∏p∈U,(p+1))*(∏p∈V,(p+1))) by ring,
      ←prod_union dis,join,bal]
  have root (q : ℕ) (hp : q∈P) (dv : q∣A) : q∈U := mem_filter.mpr ⟨hp,q,hp,dv,.refl⟩
  have forward (p q : ℕ) (pu : p∈U) (qP : q∈P) (dv : q∣p+1) : q∈U := by
    obtain ⟨_,r,hr,dr,path⟩ := mem_filter.mp pu
    exact mem_filter.mpr ⟨qP,r,hr,dr,path.tail ⟨qP,dv⟩⟩
  have xu (q : ℕ) (hq : q∈P) : q∣X ↔ q∈U := by
    constructor
    · intro d
      rcases (pr q hq).1.dvd_mul.mp d with hd | hd
      · exact root q hq hd
      · obtain ⟨p,hp,dp⟩ := (pr q hq).1.prime.exists_mem_finset_dvd hd
        exact forward p q hp hq dp
    · intro u
      obtain ⟨_,r,hr,dr,reach⟩ := mem_filter.mp u
      rcases Relation.ReflTransGen.cases_tail reach with eq | ⟨p,way,h⟩
      · subst q; exact dvd_mul_of_dvd_left dr _
      · have pP : p∈P := by
          rcases Relation.ReflTransGen.cases_tail way with same | ⟨_,_,last⟩
          · exact same ▸ hr
          · exact last.1
        have pu : p∈U := mem_filter.mpr ⟨pP,r,hr,dr,way⟩
        exact dvd_mul_of_dvd_right (h.2.trans (dvd_prod_of_mem (fun p => p+1) pu)) _
  have qval (q : ℕ) (hq : q∈P) : X.factorization q+Y.factorization q=1 := by
    have v := SimpleValuations.values xpos ypos pr whole q
    simpa [(pr q hq).2.1.symm,(pr q hq).2.2.symm,hq] using v
  have yv (q : ℕ) (hq : q∈P) : q∣Y ↔ q∈V := by
    have total := qval q hq
    constructor
    · intro dy
      apply mem_sdiff.mpr
      refine ⟨hq,?_⟩
      intro u
      have x := (pr q hq).1.factorization_pos_of_dvd xpos.ne' ((xu q hq).mpr u)
      have y := (pr q hq).1.factorization_pos_of_dvd ypos.ne' dy
      omega
    · intro v
      by_contra nd
      have ny := Nat.factorization_eq_zero_of_not_dvd nd
      have nx := Nat.factorization_eq_zero_of_not_dvd (fun d => (mem_sdiff.mp v).2 ((xu q hq).mp d))
      omega
  have edgeColor (p : ℕ) (pp : p∈P) (q : ℕ) (qp : q∈P) (dv : q∣p+1) : q∈U ↔ p∈U := by
    refine ⟨?_,fun pu => forward p q pu qp dv⟩
    intro qu
    by_contra outside
    have pv : p∈V := mem_sdiff.mpr ⟨pp,outside⟩
    have d : q∣Y := dvd_mul_of_dvd_right (dv.trans (dvd_prod_of_mem (fun p=>p+1) pv)) _
    exact (mem_sdiff.mp ((yv q qp).mp d)).2 qu
  have vx := SimpleValuations.reconstruct xpos ypos pr us whole xu
  have vy := SimpleValuations.reconstruct ypos xpos pr vs ((Nat.mul_comm Y X).trans whole) yv
  have measure (C : ℕ) (S : Finset ℕ) (q : ℕ) (cp : 0<C) (nd : ¬q∣C) :
      (C*∏p∈S,(p+1)).factorization q=∑p∈S,(p+1).factorization q := by
    rw [SimpleValuations.value_mul cp (prod_pos (fun _ _ => Nat.succ_pos _)),Nat.factorization_eq_zero_of_not_dvd nd,
      zero_add,Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)]
  have x2 := measure A U 2 ap pa
  have x19 := measure A U 19 ap qa
  have y2 := measure B V 2 bp pb
  have y19 := measure B V 19 bp qb
  change X.factorization 2=_ at x2
  change X.factorization 19=_ at x19
  change Y.factorization 2=_ at y2
  change Y.factorization 19=_ at y19
  rw [x2,x19] at vx
  rw [y2,y19] at vy
  have z2 := SimpleValuations.values xpos ypos pr whole 2
  have z19 := SimpleValuations.values xpos ypos pr whole 19
  have ne2 : 2∉P := fun h => (pr 2 h).2.1 rfl
  have ne19 : 19∉P := fun h => (pr 19 h).2.2 rfl
  simp [ne2,x2,y2] at z2
  simp [ne19,x19,y19] at z19
  exact ⟨U,V,dis,join,root_bound ap (fun p hp => pr p (us hp)) vx,
    root_bound bp (fun p hp => pr p (vs hp)) vy,root,(fun q hq hd => (yv q hq).mp (dvd_mul_of_dvd_left hd _)),edgeColor,z2.symm,z19.symm,vx,vy⟩

end PrimeComponents

namespace DyadicChains
open Finset
open scoped Classical

theorem factor_in {S : Finset ℕ} {D u p : ℕ} (hp : p.Prime) (p2 : p≠2)
    (ps : ∀r∈S,r.Prime)
    (bal : D*(∏r∈S,(r+1))=2^u*(∏r∈S,r))
    (dv : p∣D*(∏r∈S,(r+1))) : p∈S := by
  rw [bal] at dv
  rcases hp.dvd_mul.mp dv with even | ordinary
  · exact (p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow even))).elim
  · obtain ⟨r,hr,td⟩ := hp.prime.exists_mem_finset_dvd ordinary
    exact ((Nat.prime_dvd_prime_iff_eq hp (ps r hr)).mp td) ▸ hr

theorem one_weight {S : Finset ℕ} {D u p : ℕ} (ps : ∀r∈S,r.Prime) (hp : p∈S)
    (bal : D*(∏r∈S,(r+1))=2^u*(∏r∈S,r)) : D*(p+1) ≤ 2^u*p := by
  have rest : (∏r∈S.erase p,r) ≤ ∏r∈S.erase p,(r+1) := prod_le_prod' (fun _ _ => by omega)
  have pos : 0 < ∏r∈S.erase p,r := prod_pos (fun r h => (ps r (mem_of_mem_erase h)).pos)
  rw [←mul_prod_erase _ (fun r=>r+1) hp, ←mul_prod_erase _ (fun r=>r) hp] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (D*(p+1))*(∏r∈S.erase p,(r+1)) := Nat.mul_le_mul_left _ rest
    _ = (2^u*p)*(∏r∈S.erase p,r) := by simpa only [Nat.mul_assoc] using bal

theorem chain {S : Finset ℕ} {k : ℕ} (hk : 1≤k)
    (ps : ∀r∈S,r.Prime ∧ r≠2)
    (bal : (2^(k+1)*(2^k-1)+1)*(∏r∈S,(r+1))=2^(2*k+1)*(∏r∈S,r)) :
    ∀i≤k, (2^(i+1)*(2^k-1)+1).Prime ∧ 2^(i+1)*(2^k-1)+1∈S := by
  let x : ℕ := 2^k
  let y : ℕ := x-1
  let D := 2^(k+1)*y+1
  have x2 : 2≤x := by exact Nat.pow_le_pow_right (by decide : 0<2) hk
  have xy : y+1=x := by dsimp [y];omega
  have dy : D=2*x*y+1 := by dsimp only [D,x];rw [pow_succ];ac_rfl
  have bin : (2:ℕ)^(2*k+1)=2*x*x := by rw [show 2*k+1=k+k+1 by omega,pow_succ,pow_add];dsimp [x];ring
  change D*(∏r∈S,(r+1))=2^(2*k+1)*(∏r∈S,r) at bal
  have ps' := fun r hr => (ps r hr).1
  have dx (p : ℕ) (hp : p∈S) : x≤p := by
    have h := one_weight ps' hp bal
    rw [dy,bin] at h
    by_contra! bad
    have py : p≤y := by omega
    have bound := Nat.mul_le_mul_left (2*x-1) py
    have sub : 2*x-1+1=2*x := by omega
    nlinarith only [h,bound,xy,sub,congrArg (fun z : ℕ => z*p) sub,congrArg (fun z : ℕ => z*y) sub,
      congrArg (fun z : ℕ => z*p*2*x) xy]
  have terminal (p : ℕ) (hp : p∈S) : 2*x≤p+1 := by
    let q := S.min' ⟨p,hp⟩
    have hq : q∈S := min'_mem _ _
    have qsmall : q≤p := min'_le _ _ hp
    have qp := ps q hq
    have divs {r : ℕ} (pr : r.Prime) (dr : r∣q+1) : r=2 := by
      by_contra noteven
      have hr := factor_in pr noteven ps' bal (dvd_mul_of_dvd_right (dr.trans (dvd_prod_of_mem (fun r=>r+1) hq)) _)
      have low : q≤r := min'_le _ _ hr
      have one : ¬r=q := by
        intro eq
        have dv : r∣r+1 := by simpa only [←eq] using dr
        exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl r)).mp dv)
      have top := Nat.le_of_dvd (Nat.succ_pos q) dr
      have eq : r=q+1 := by omega
      have dd : 2∣r := eq ▸ even_iff_two_dvd.mp ((qp.1.odd_of_ne_two qp.2).add_one)
      exact noteven ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dd).symm
    have pw := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (p:=2) (fun {r} pr dr => divs pr dr)
    have lt : 2^k<2^(q+1).primeFactorsList.length := by rw [←pw];exact Nat.lt_succ_of_le (dx q hq)
    have kk : k+1≤(q+1).primeFactorsList.length := by
      by_contra! small
      exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) (by omega))
    have xx := Nat.pow_le_pow_right (by decide : 0<2) kk
    rw [←pw,pow_succ] at xx
    change 2*x≤p+1
    change x*2≤q+1 at xx
    omega
  let c (i : ℕ) := 2^(i+1)*y+1
  have bound (i : ℕ) (hi : i≤k) : c i≤D := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) (by omega))) 1
  have wide : D<(2*x-1)^2 := by
    have one : 2*x-1+1=2*x := by omega
    rw [dy];nlinarith only [one,xy, sq_nonneg (x-1 : ℤ), Nat.mul_self_le_mul_self x2]
  have proveprime (i : ℕ) (hi : i≤k) (inprod : c i∣D*(∏r∈S,(r+1))) : (c i).Prime ∧ c i∈S := by
    have yp : 0<y := by omega
    have cp : 1<c i := by dsimp [c];have := Nat.mul_pos (Nat.two_pow_pos (i+1)) yp;omega
    have odd : ¬2∣c i := by
      dsimp [c];rw [pow_succ,show 2^i*2*y=2*(2^i*y) by ring];omega
    have each (r : ℕ) (hr : r.Prime) (div : r∣c i) : r∈S :=
      factor_in hr (fun h => odd (h ▸ div)) ps' bal (div.trans inprod)
    have prime : (c i).Prime := by
      by_contra np
      have minp := Nat.minFac_prime (show c i≠1 by omega)
      have m := terminal _ (each _ minp (Nat.minFac_dvd _))
      have hh : 2*x-1≤(c i).minFac := by omega
      have bnd := Nat.pow_le_pow_left hh 2
      have z := Nat.minFac_sq_le_self (by omega : 0<c i) np
      exact (not_lt_of_ge (bnd.trans (z.trans (bound i hi)))) wide
    exact ⟨prime,each _ prime (dvd_refl _)⟩
  have seed : (c k).Prime ∧ c k∈S :=
    proveprime k le_rfl (dvd_mul_right D _)
  have descend (j : ℕ) (hj : j<k) (p : c (j+1)∈S) : (c j).Prime ∧ c j∈S := by
    have link : c (j+1)+1=2*c j := by dsimp [c];rw [pow_succ (2:ℕ) (j+1)];ring
    have dv : c j ∣ c (j+1)+1 := by rw [link];exact dvd_mul_left _ _
    exact proveprime j hj.le (dvd_mul_of_dvd_right (dv.trans (dvd_prod_of_mem (fun r=>r+1) p)) _)
  intro i hi
  have all (d : ℕ) (hd : d≤k) : (c (k-d)).Prime ∧ c (k-d)∈S := by
    induction d with
    | zero => simpa using seed
    | succ d ih =>
      have prev := ih (by omega)
      apply descend (k-(d+1)) (by omega)
      rw [show k-(d+1)+1=k-d by omega]
      exact prev.2
  simpa only [show k-(k-i)=i by omega] using all (k-i) (by omega)

end DyadicChains

namespace BinaryFactors
open Finset
open scoped Classical

theorem product_halves (k : ℕ) :
    (2^(k+1)*(2^k-1)+1)*(2^(k+1)*(2^k+1)+1)=2^(4*k+2)+1 := by
  have h : 2^k-1+1=2^k := by have := Nat.two_pow_pos k;omega
  rw [show 4*k+2=(k+k+1)+(k+k+1) by omega,pow_add]
  simp only [pow_succ,pow_add]
  nlinarith only [h,congrArg (fun z : ℕ => z*(2^k)*(2^k)*(2^k+1)) h,
    congrArg (fun z : ℕ => z*(2^k)) h]

theorem core_band {P U V : Finset ℕ} {a e D z : ℕ} (ps : ∀r∈P,r.Prime)
    (dis : Disjoint U V) (un : U∪V=P) (v3 : 3∈V) (v5 : 5∈V)
    (E : (2^a+1)*(1+19^e)*(∏r∈P,(r+1))=2^(a+1)*19^e*(∏r∈P,r))
    (dp : 0<D) (cell : D*(∏r∈U,(r+1))=z*(∏r∈U,r)) : D≤z ∧ 4*z<5*D := by
  have subs : ({3,5} : Finset ℕ)⊆V := insert_subset v3 (singleton_subset_iff.mpr v5)
  have pos : 0<∏r∈P,(r+1) := prod_pos (fun r _ => Nat.succ_pos r)
  have strict : ∏r∈P,(r+1) < 2*(∏r∈P,r) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a*19^e)
    calc
      _ < (2^a+1)*(1+19^e)*(∏r∈P,(r+1)) := by
        apply Nat.mul_lt_mul_of_pos_right _ pos
        nlinarith [Nat.two_pow_pos a,Nat.pow_pos (by decide : 0<(19:ℕ)) (n:=e)]
      _ = _ := by rw [E,pow_succ];ring
  have lt := strict
  rw [←un,prod_union dis,prod_union dis] at lt
  rw [←prod_sdiff (f:=fun p:ℕ=>p+1) subs,←prod_sdiff (f:=fun p:ℕ=>p) subs] at lt
  norm_num at lt
  have lower : (∏r∈V\{3,5},r)≤∏r∈V\{3,5},(r+1) := prod_le_prod' (fun r _ => by omega)
  have slim : 4*(∏r∈U,(r+1)) < 5*(∏r∈U,r) := by
    by_contra! large
    have mixed := Nat.mul_le_mul lower large
    nlinarith only [lt,mixed]
  have positive : 0 < ∏r∈U,r := prod_pos (fun r hr => (ps r (un ▸ mem_union_left V hr)).pos)
  have up : (∏r∈U,r) ≤ ∏r∈U,(r+1) := prod_le_prod' (fun _ _ => by omega)
  constructor
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left D up).trans cell.le) positive
  · apply Nat.lt_of_mul_lt_mul_right (a:=∏r∈U,r)
    have sl := Nat.mul_lt_mul_of_pos_left slim dp
    nlinarith only [sl,cell]

theorem split {k e : ℕ} {P : Finset ℕ} (hk : 1≤k) (ep : 0<e) (even : 2∣e)
    (ps : ∀r∈P,r.Prime ∧ r≠2 ∧ r≠19) (p3 : 3∈P) (p5 : 5∈P)
    (no19 : ¬19∣2^(4*k+2)+1)
    (E : (2^(4*k+2)+1)*(1+19^e)*(∏r∈P,(r+1))=2^(4*k+2+1)*19^e*(∏r∈P,r)) :
    let L := 2^(k+1)*(2^k-1)+1
    let H := 2^(k+1)*(2^k+1)+1
    ∃ (upper : Bool) (U V : Finset ℕ),
    let D := if upper then H else L
    let u := ∑r∈U,(r+1).factorization 2
    let t := ∑r∈U,(r+1).factorization 19
    Disjoint U V ∧ U∪V=P ∧ 3∈V ∧ 5∈V ∧
    D*(∏r∈U,(r+1))=2^u*19^t*(∏r∈U,r) ∧ D≤2^u*19^t ∧ 4*(2^u*19^t)<5*D ∧
    ∃ X Y : Finset ℕ, Disjoint X Y ∧ X∪Y=V ∧ 3∈X ∧ 5∈X ∧
      (∀r∈P,r∣(1+19^e)/2 → r∈Y) ∧
      (if upper then L else H)*(∏r∈X,(r+1))=2^(∑r∈X,(r+1).factorization 2)*
        19^(∑r∈X,(r+1).factorization 19)*(∏r∈X,r) := by
  intro L H
  have product : L*H=2^(4*k+2)+1 := product_halves k
  have five : 5∣L*H := by
    rw [product,show 4*k+2=4*k+2 by rfl,pow_add,pow_mul]
    exact Nat.modEq_zero_iff_dvd.mp (show (2^4)^k*2^2+1 ≡ 0 [MOD 5] by
      have q := (show 2^4 ≡ 1 [MOD 5] by decide).pow k
      simpa using ((q.mul_right (2^2)).add_right 1).trans (by simp only [one_pow,one_mul];decide : (1^k*2^2+1) ≡ 0 [MOD 5]))
  let B := (1+19^e)/2
  have half : 2*B=1+19^e := Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (show Odd (19^e : ℕ) from (by decide : Odd 19).pow).one_add)
  have bp : 0<B := by have := Nat.pow_pos (by decide : 0<(19:ℕ)) (n:=e);omega
  have b2 : ¬2∣B := by
    obtain ⟨v,h⟩ := even
    have rem : 19^e ≡ 1 [MOD 4] := by rw [h,pow_mul];simpa using (show 19^2 ≡ 1 [MOD 4] by decide).pow v
    change 19^e%4=1%4 at rem
    omega
  have b19 : ¬19∣B := fun h => (by decide : ¬19∣1)
    ((Nat.dvd_add_left (dvd_pow_self 19 ep.ne')).mp (half ▸ dvd_mul_of_dvd_right h 2))
  have go (s : Bool) (D G : ℕ) (dp : 0<D) (gp : 0<G) (pair : D*G=L*H) (g5 : 5∣G)
      (ed : D=if s then H else L) (eg : G=if s then L else H) : ∃ (upper : Bool) (U V : Finset ℕ),
    let D := if upper then H else L
    let u := ∑r∈U,(r+1).factorization 2
    let t := ∑r∈U,(r+1).factorization 19
    Disjoint U V ∧ U∪V=P ∧ 3∈V ∧ 5∈V ∧
    D*(∏r∈U,(r+1))=2^u*19^t*(∏r∈U,r) ∧ D≤2^u*19^t ∧ 4*(2^u*19^t)<5*D ∧
    ∃ X Y : Finset ℕ, Disjoint X Y ∧ X∪Y=V ∧ 3∈X ∧ 5∈X ∧
      (∀r∈P,r∣(1+19^e)/2 → r∈Y) ∧
      (if upper then L else H)*(∏r∈X,(r+1))=2^(∑r∈X,(r+1).factorization 2)*
        19^(∑r∈X,(r+1).factorization 19)*(∏r∈X,r) := by
    have ao : ¬2∣D*G := by
      rw [pair,product];have h : 2∣2^(4*k+2) := dvd_pow_self _ (by omega);omega
    have na : ¬19∣D*G := by rwa [pair,product]
    have normalized : D*(G*B)*(∏r∈P,(r+1))=2^(4*k+2)*19^e*(∏r∈P,r) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        _ = ((D*G)*(2*B))*(∏r∈P,(r+1)) := by ring
        _ = _ := by rw [pair,product,half,E,pow_succ];ring
    obtain ⟨U,V,dis,join,_,_,_,groot,edge,_,_,cell,vcell⟩ :=
      PrimeComponents.partition dp (Nat.mul_pos gp bp)
        (fun h => ao (dvd_mul_of_dvd_left h _)) (fun h => na (dvd_mul_of_dvd_left h _))
        (fun h => (Nat.prime_two.dvd_mul.mp h).elim (fun v => ao (dvd_mul_of_dvd_right v _)) b2)
        (fun h => ((by decide : Nat.Prime 19).dvd_mul.mp h).elim (fun v => na (dvd_mul_of_dvd_right v _)) b19)
        ps normalized
    have v5 := groot 5 p5 (dvd_mul_of_dvd_left g5 B)
    have v3 : 3∈V := by
      have m : 3∈U∪V := join ▸ p3
      rcases mem_union.mp m with h | h
      · exact (disjoint_left.mp dis ((edge 5 p5 3 p3 (by decide)).mp h) v5).elim
      · exact h
    have band := core_band (fun r h => (ps r h).1) dis join v3 v5 E dp cell
    have vsub : V⊆P := fun p h => join ▸ mem_union_right U h
    obtain ⟨X,Y,xy,xunion,_,_,xroot,yroot,xedge,_,_,xcell,_⟩ :=
      PrimeComponents.partition gp bp (fun h => ao (dvd_mul_of_dvd_right h _))
        (fun h => na (dvd_mul_of_dvd_right h _)) b2 b19 (fun p h => ps p (vsub h)) vcell
    have x5 := xroot 5 v5 g5
    have x3 := (xedge 5 v5 3 v3 (by decide)).mpr x5
    have byroot (r : ℕ) (hr : r∈P) (rd : r∣B) :=
      yroot r (groot r hr (dvd_mul_of_dvd_right rd G)) rd
    refine ⟨s,U,V,?_⟩
    dsimp only
    rw [←ed,←eg]
    exact ⟨dis,join,v3,v5,cell,band.1,band.2,X,Y,xy,xunion,x3,x5,byroot,xcell⟩
  rcases (by decide : Nat.Prime 5).dvd_mul.mp five with h | h
  · exact go true H L (Nat.succ_pos _) (Nat.succ_pos _) (Nat.mul_comm ..) h rfl rfl
  · exact go false L H (Nat.succ_pos _) (Nat.succ_pos _) rfl h rfl rfl

theorem pure_position {k u : ℕ} (hk : 2≤k) (upper : Bool)
    (low : (if upper then 2^(k+1)*(2^k+1)+1 else 2^(k+1)*(2^k-1)+1) ≤ 2^u)
    (high : 4*2^u < 5*(if upper then 2^(k+1)*(2^k+1)+1 else 2^(k+1)*(2^k-1)+1)) :
    upper=false ∧ u=2*k+1 := by
  let x : ℕ := 2^k
  have x4 : 4≤x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have sub : x-1+1=x := by omega
  have mid : 2^(2*k)=x*x := by rw [show 2*k=k+k by omega,pow_add]
  have next := pow_succ (2:ℕ) (2*k)
  have last := pow_succ (2:ℕ) (2*k+1)
  have a := pow_succ (2:ℕ) k
  change 2^(k+1)=x*2 at a
  cases upper <;> simp only [Bool.false_eq_true,↓reduceIte,ite_true] at *
  · refine ⟨trivial,?_⟩
    by_contra! diff
    rcases lt_or_gt_of_ne diff with below | above
    · have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show u≤2*k by omega)
      change (_*(x-1)+1:ℕ)≤_ at low
      nlinarith only [b,low,mid,a,sub,congrArg (fun t:ℕ => x*t) sub,Nat.mul_self_le_mul_self x4]
    · have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2*k+1+1≤u by omega)
      change 4*2^u<5*(_*(x-1)+1) at high
      nlinarith only [b,high,mid,next,last,a,sub,congrArg (fun t:ℕ => x*t) sub,Nat.mul_self_le_mul_self x4]
  · have above : 2*k+1<u := by
      by_contra! b
      have upperbound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) b
      change (_*(x+1)+1:ℕ)≤_ at low
      nlinarith only [low,upperbound,mid,next,a]
    have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2*k+1+1≤u by omega)
    change 4*2^u<5*(_*(x+1)+1) at high
    nlinarith only [b,high,mid,next,last,a,x4,Nat.mul_self_le_mul_self x4,
      Nat.mul_le_mul_left x x4]

end BinaryFactors

namespace UnchargedLower
open Finset
open scoped Classical

theorem all_chain_impossible {k : ℕ} (hk : 10≤k)
    (chain : ∀i≤k,(2^(i+1)*(2^k-1)+1).Prime) : False := by
  let x : ℕ := 2^k
  let y : ℕ := x-1
  have xp : 1024≤x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have xy : y+1=x := by dsimp [y];omega
  have cycle : ∀r:Fin 11,r.val≠0 → ∃i:Fin 10, 11∣2^(i.val+1)*r.val+1 := by decide
  have divides : 11∣y := by
    by_contra no
    obtain ⟨i,hi⟩ := cycle ⟨y%11,Nat.mod_lt _ (by decide)⟩ (fun h => no (Nat.dvd_of_mod_eq_zero h))
    have mod1 := ((Nat.mod_modEq y 11).mul_left (2^(i.val+1))).add_right 1
    have dv : 11∣2^(i.val+1)*y+1 := (mod1.dvd_iff (dvd_refl 11)).mp hi
    have pr := chain i.val (by have := i.isLt;omega)
    change (2^(i.val+1)*y+1).Prime at pr
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp dv
    have grow := Nat.le_mul_of_pos_left y (Nat.two_pow_pos (i.val+1))
    omega
  have fold : 2^k ≡ 2^(k%10) [MOD 11] := by
    calc
      2^k = 2^(k%10)*(2^10)^(k/10) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(k%10)*1^(k/10) [MOD 11] := ((show 2^10 ≡ 1 [MOD 11] by decide).pow _).mul_left _
      _ = _ := by simp
  have congr : 2^k ≡ 1 [MOD 11] := by
    change x%11=1%11
    rw [←xy,Nat.add_mod,Nat.mod_eq_zero_of_dvd divides]
  have test : ∀r:Fin 10,2^r.val ≡ 1 [MOD 11] → r.val=0 := by decide
  have z := test ⟨k%10,Nat.mod_lt _ (by decide)⟩ (fold.symm.trans congr)
  have byfive : 5∣k := (by decide : 5∣10).trans (Nat.dvd_of_mod_eq_zero z)
  obtain ⟨h,kh⟩ := byfive
  let t : ℕ := 2^h
  have hp : 1≤h := by omega
  have tp : 2≤t := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hp
  have xt : x=t^5 := by change 2^k=(2^h)^5;rw [←pow_mul];congr 1;omega
  let d := t*(t-1)+1
  let c := x*(x-1)+1
  have dt : t-1+1=t := by omega
  have gt : 1<d := by dsimp only [d];have := Nat.mul_pos (by omega : 0<t) (by omega : 0<t-1);omega
  have below : d<c := by
    have tlt : t<x := by rw [xt];exact (by simpa using (Nat.pow_lt_pow_right (by omega : 1<t) (by decide : 1<5)))
    have diff : t-1<x-1 := by omega
    dsimp [c,d]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right tlt (by omega : 0<t-1) |>.trans_le
      (Nat.mul_le_mul_left x diff.le)) _
  have div : d∣c := by
    apply (Int.natCast_dvd_natCast.mp ?_)
    refine ⟨(t:ℤ)^8+(t:ℤ)^7-(t:ℤ)^5-(t:ℤ)^4-(t:ℤ)^3+(t:ℤ)+1,?_⟩
    dsimp only [c,d]
    push_cast [Nat.cast_sub (by omega : 1≤x),Nat.cast_sub (by omega : 1≤t)]
    rw [xt]
    push_cast
    ring
  have index : k-1+1=k := by omega
  have pc := chain (k-1) (by omega)
  rw [index] at pc
  change c.Prime at pc
  rcases (Nat.dvd_prime pc).mp div with one | equal <;> omega

theorem positive_transfer {k : ℕ} {U : Finset ℕ} (hk : 10≤k) (upper : Bool)
    (ps : ∀r∈U,r.Prime ∧ r≠2)
    (cell : (if upper then 2^(k+1)*(2^k+1)+1 else 2^(k+1)*(2^k-1)+1)*(∏r∈U,(r+1))=
       2^(∑r∈U,(r+1).factorization 2)*19^(∑r∈U,(r+1).factorization 19)*(∏r∈U,r))
    (low : (if upper then 2^(k+1)*(2^k+1)+1 else 2^(k+1)*(2^k-1)+1) ≤
       2^(∑r∈U,(r+1).factorization 2)*19^(∑r∈U,(r+1).factorization 19))
    (high : 4*(2^(∑r∈U,(r+1).factorization 2)*19^(∑r∈U,(r+1).factorization 19)) <
       5*(if upper then 2^(k+1)*(2^k+1)+1 else 2^(k+1)*(2^k-1)+1)) :
    0<∑r∈U,(r+1).factorization 19 := by
  by_contra! fail
  have zero : (∑r∈U,(r+1).factorization 19)=0 := by omega
  simp only [zero,pow_zero,mul_one] at cell low high
  obtain ⟨sign,u⟩ := BinaryFactors.pure_position (by omega : 2≤k) upper low high
  subst upper
  rw [u] at cell
  exact all_chain_impossible hk (fun i hi => (DyadicChains.chain (by omega : 1≤k) ps cell i hi).1)

end UnchargedLower

namespace Reconstruction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_sum_proper_add sum_udiv_eq_prod)

theorem restore {a e : ℕ} {P : Finset ℕ} (ha : 0<a) (he : 2≤e)
    (ordinary : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠19)
    (bal : (2^a+1)*(1+19^e)*(∏p∈P,(p+1)) = 2^(a+1)*19^e*(∏p∈P,p)) :
    let n := 2^a*19^e*(∏p∈P,p)
    Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) ∧
    n.factorization 19=e ∧ padicValNat 2 n=a ∧
    (∀p : ℕ,p.Prime → p≠2 → p≠19 → (p∣n ↔ p∈P)) := by
  classical
  dsimp only
  let n := 2^a*19^e*(∏p∈P,p)
  have p19 : Nat.Prime 19 := by decide
  have po : 0<∏p∈P,p := prod_pos (fun p h => (ordinary p h).1.pos)
  have nn : n≠0 := by dsimp [n]; positivity
  have r2 : 2∉P := fun h => (ordinary 2 h).2.1 rfl
  have r19 : 19∉P := fun h => (ordinary 19 h).2.2 rfl
  have factors : n.primeFactors=insert 2 (insert 19 P) := by
    dsimp only [n]
    rw [Nat.primeFactors_mul (by positivity) po.ne',Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,Nat.primeFactors_prime_pow (by omega : e≠0) p19,
      Nat.primeFactors_prod (fun p h => (ordinary p h).1)]
    simp
  have value (p:ℕ) : n.factorization p =
      (if p=2 then a else 0)+(if p=19 then e else 0)+(if p∈P then 1 else 0) := by
    dsimp only [n]
    rw [Nat.factorization_mul (by positivity) po.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q h => (ordinary q h).1.ne_zero)]
    have rest : (∑q∈P,q.factorization p)=if p∈P then (1:ℕ) else 0 := by
      calc
        _ = ∑q∈P,if p=q then (1:ℕ) else 0 := sum_congr rfl (fun q h => by
          simp [(ordinary q h).1.factorization,Finsupp.single_apply,eq_comm])
        _ = _ := by simp
    rw [rest]
    simp [Nat.factorization_pow,Nat.prime_two.factorization,p19.factorization,Finsupp.single_apply,eq_comm]
  have v2 : n.factorization 2=a := by simp [value,r2]
  have v19 : n.factorization 19=e := by simp [value,r19]
  have vo (p:ℕ) (hp:p∈P) : n.factorization p=1 := by
    simp [value,hp,(ordinary p hp).2.1,(ordinary p hp).2.2]
  have product : (∏ q∈n.primeFactors, (1+q^n.factorization q))=2*n := by
    rw [factors,prod_insert (by simp [r2] : 2∉insert 19 P),prod_insert r19,v2,v19]
    rw [show (∏q∈P,(1+q^n.factorization q))=∏q∈P,(q+1) by
      exact prod_congr rfl (fun q h => by simp [vo q h,add_comm])]
    dsimp only [n]
    rw [(by omega : 1+2^a=2^a+1)]
    rw [←mul_assoc,bal,pow_succ]
    ring
  have up : Erdos1052.IsUnitaryPerfect n := by
    have total := sum_udiv_eq_sum_proper_add nn
    rw [sum_udiv_eq_prod nn,product] at total
    exact ⟨by omega,Nat.pos_of_ne_zero nn⟩
  have repeated (p:ℕ) : p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19 := by
    constructor
    · rintro ⟨pr,ne,dv⟩
      by_contra n19
      have h := (pr.pow_dvd_iff_le_factorization nn).mp dv
      rw [value,if_neg ne,if_neg n19] at h
      split_ifs at h <;> omega
    · rintro rfl
      exact ⟨p19,by decide,(p19.pow_dvd_iff_le_factorization nn).mpr (v19.ge.trans' he)⟩
  refine ⟨up,repeated,v19,(Nat.factorization_def n Nat.prime_two).symm.trans v2,?_⟩
  intro p pr p2 p19'
  have h : p∈n.primeFactors ↔ p∣n := by simp [Nat.mem_primeFactors,pr,nn]
  simpa [factors,p2,p19'] using h.symm

end Reconstruction

namespace OriginalBalance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem from_n {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (only : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (three : 3∣n) (five : 5∣n) (seven : 7∣n) (thirteen : ¬13∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 19
    ∃ P : Finset ℕ, (∀p∈P,p.Prime ∧ p≠2 ∧ p≠19) ∧ 3∈P ∧ 5∈P ∧ 7∈P ∧ 13∉P ∧ 2≤e ∧
      (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p) := by
  classical
  dsimp only
  have nz := unitary.2.ne'
  obtain ⟨d19,simple⟩ := simple_of_unique_repeated nz only
  have h19 : 19∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d19,nz⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one unitary h19 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at eq
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({19}:Finset ℕ))
  have member (p : ℕ) : p∈P ↔ p.Prime ∧ p≠2 ∧ p≠19 ∧ p∣n := by
    simp only [P,mem_filter,mem_erase,mem_singleton,Nat.mem_primeFactors]
    tauto
  refine ⟨P,fun p hp => ⟨(member p |>.mp hp).1,(member p|>.mp hp).2.1,(member p|>.mp hp).2.2.1⟩,
    (member _).mpr ⟨by decide,by decide,by decide,three⟩,
    (member _).mpr ⟨by decide,by decide,by decide,five⟩,
    (member _).mpr ⟨by decide,by decide,by decide,seven⟩,
    fun h => thirteen ((member 13).mp h).2.2.2,?_,eq⟩
  exact ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization nz).mp ((only 19).mpr rfl).2.2

theorem no_repeated_binary {a : ℕ} (phase : a%4=2) : ¬ 19∣2^a+1 := by
  let k := a/2
  have split : a=k+k := by dsimp [k]; omega
  let x := 2^k
  have congr : x*x+1 ≡ (x%19)*(x%19)+1 [MOD 19] :=
    ((Nat.mod_modEq x 19).symm.mul (Nat.mod_modEq x 19).symm).add_right 1
  have tab : ∀r:Fin 19, ¬19∣r.val*r.val+1 := by decide
  intro hit
  apply tab ⟨x%19,Nat.mod_lt _ (by decide)⟩
  apply (congr.dvd_iff (dvd_refl 19)).mp
  simpa only [split,pow_add] using hit

theorem index_size {a : ℕ} (phase : a%4=2)
    (index : ∀r:ℕ,r.Prime → Odd r → r∣a → 131≤r) : a=2 ∨ 262≤a := by
  by_cases small : a=2
  · exact Or.inl small
  right
  let m := a/2
  have hm : 0 < m := by dsimp [m]; omega
  have m1 : m≠1 := by dsimp [m]; omega
  have oddM : ¬2∣m := by dsimp [m]; omega
  have twice : a=m*2 := by dsimp [m]; omega
  obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd m1
  have r2 : r≠2 := fun eq => oddM (eq ▸ dv)
  have ra : r∣a := twice ▸ (dv.mul_right 2)
  have lo := index r pr (pr.odd_of_ne_two r2) ra
  have hi := Nat.le_of_dvd hm dv
  omega

theorem equivalence : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2.H2 ↔
    ∃ A : ℕ, ∀ a e : ℕ, ∀ P : Finset ℕ, 262≤a → a%4=2 →
      (∀ r : ℕ, r.Prime → Odd r → r∣a → 131≤r) →
      256≤e → 256∣e → e%2048≠1024 → e%4096≠2048 → e%32768≠16384 →
      (∀p∈P,p.Prime ∧ p≠2 ∧ p≠19) → 3∈P → 5∈P → 7∈P → 13∉P →
      ¬19∣2^a+1 →
      (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p) → a≤A := by
  constructor
  · rintro ⟨A,limit⟩
    refine ⟨A,fun a e P al phase idx el div x10 x11 x14 ordinary c3 c5 c7 x13 _ bal => ?_⟩
    let n := 2^a*19^e*(∏p∈P,p)
    obtain ⟨perfect,only,ve,va,mem⟩ := Reconstruction.restore (by omega : 0<a) (by omega : 2≤e) ordinary bal
    change n.factorization 19=e at ve
    change padicValNat 2 n=a at va
    have d5 : ¬5∣a := fun h => by have := idx 5 (by decide) (by decide) h; omega
    have d7 : ¬7∣a := fun h => by have := idx 7 (by decide) (by decide) h; omega
    specialize limit n perfect only
    rw [ve,va] at limit
    exact limit ((by decide : 32∣256).trans div) (by omega) (by omega) (by omega) x10 x11 x14
      phase (by omega) (by omega)
      ((mem 3 (by decide) (by decide) (by decide)).mpr c3)
      ((mem 5 (by decide) (by decide) (by decide)).mpr c5)
      ((mem 7 (by decide) (by decide) (by decide)).mpr c7)
      (fun h => x13 ((mem 13 (by decide) (by decide) (by decide)).mp h)) idx
  · rintro ⟨A,limit⟩
    refine ⟨max A 2,fun n perfect only d32 x5 x6 x7 x10 x11 x14 phase _ _ c3 c5 c7 x13 idx => ?_⟩
    rcases index_size phase idx with two | large
    · exact two.le.trans (le_max_right A 2)
    obtain ⟨P,pr,h3,h5,h7,h13,el,bal⟩ := from_n perfect only c3 c5 c7 x13
    have d256 : 256∣n.factorization 19 := by omega
    have lo := Nat.le_of_dvd (by omega : 0<n.factorization 19) d256
    exact (limit _ _ P large phase idx lo d256 x10 x11 x14 pr h3 h5 h7 h13
      (no_repeated_binary phase) bal).trans (le_max_left A 2)

end OriginalBalance

namespace DivisorData
open Finset
open scoped Classical

theorem normalize {a e : ℕ} {P : Finset ℕ} (lo : 262≤a) (phase : a%4=2)
    (index : ∀r:ℕ,r.Prime → Odd r → r∣a → 131≤r) (ep : 0<e) (even : 2∣e)
    (ps : ∀r∈P,r.Prime ∧ r≠2 ∧ r≠19) (p3 : 3∈P) (p5 : 5∈P) (no19 : ¬19∣2^a+1)
    (E : (2^a+1)*(1+19^e)*(∏r∈P,(r+1))=2^(a+1)*19^e*(∏r∈P,r)) :
    ∃ (k : ℕ) (U X Y : Finset ℕ) (upper : Bool), a=2*(2*k+1) ∧ 65≤k ∧
    (∀r∈(2*k+1).primeFactors,131≤r) ∧ U⊆P ∧ 3∉U ∧ 5∉U ∧
    let D := if upper then 2^(k+1)*(2^k+1)+1 else 2^(k+1)*(2^k-1)+1
    let u := ∑r∈U,(r+1).factorization 2
    let t := ∑r∈U,(r+1).factorization 19
    0<t ∧ D*(∏r∈U,(r+1))=2^u*19^t*(∏r∈U,r) ∧ D≤2^u*19^t ∧ 4*(2^u*19^t)<5*D ∧
    X⊆P ∧ Disjoint U X ∧ 3∈X ∧ 5∈X ∧ Disjoint X Y ∧ Y⊆P ∧ (∀r∈P,r∣(1+19^e)/2 → r∈Y) ∧
    (if upper then 2^(k+1)*(2^k-1)+1 else 2^(k+1)*(2^k+1)+1)*(∏r∈X,(r+1))=
      2^(∑r∈X,(r+1).factorization 2)*19^(∑r∈X,(r+1).factorization 19)*(∏r∈X,r) := by
  let k := a/4
  have eq : a=4*k+2 := by dsimp [k];omega
  have large : 65≤k := by omega
  have ak : a=2*(2*k+1) := by omega
  have primes (r : ℕ) (hr : r∈(2*k+1).primeFactors) : 131≤r := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := fun h => by subst r;omega
    exact index r pr (pr.odd_of_ne_two r2) (ak ▸ dvd_mul_of_dvd_right div 2)
  rw [eq] at E no19
  obtain ⟨s,U,V,dis,join,v3,v5,cell,low,high,X,Y,xy,xunion,x3,x5,rts,xcell⟩ :=
    BinaryFactors.split (by omega : 1≤k) ep even ps p3 p5 no19 E
  have sub : U⊆P := fun p hp => join ▸ mem_union_left V hp
  have positive := UnchargedLower.positive_transfer (by omega : 10≤k) s
    (fun p hp => ⟨(ps p (sub hp)).1,(ps p (sub hp)).2.1⟩) cell low high
  have xs : X⊆V := fun p h => xunion ▸ mem_union_left Y h
  have ys : Y⊆V := fun p h => xunion ▸ mem_union_right X h
  have vs : V⊆P := fun p h => join ▸ mem_union_right U h
  exact ⟨k,U,X,Y,s,ak,large,primes,sub,
    fun h=>disjoint_left.mp dis h v3,fun h=>disjoint_left.mp dis h v5,positive,cell,low,high,
    xs.trans vs,dis.mono_right xs,x3,x5,xy,ys.trans vs,rts,xcell⟩

theorem prime_index {k : ℕ} (base : ∀r∈(2*k+1).primeFactors,131≤r) :
    ∀r:ℕ,r.Prime → Odd r → r∣2*(2*k+1) → 131≤r := by
  intro r hr odd div
  rcases hr.dvd_mul.mp div with two | m
  · have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp two
    subst r
    exact False.elim ((by decide : ¬Odd 2) odd)
  · exact base r (Nat.mem_primeFactors.mpr ⟨hr,m,by omega⟩)

end DivisorData

namespace IndexBounds
open Finset

theorem index_bound {m M : ℕ} (L : ℕ→ℕ) (hm : 0 < m)
    (support : ∀p∈m.primeFactors,p≤M) (height : ∀p∈m.primeFactors,m.factorization p≤L p) :
    m≤∏p∈range (M+1),(max 2 p)^(L p) := by
  calc
    m = ∏p∈m.primeFactors,p^m.factorization p := Nat.prod_primeFactors_pow_factorization hm.ne'
    _ ≤ ∏p∈m.primeFactors,(max 2 p)^(L p) := by
      apply prod_le_prod'
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      rw [max_eq_right pr.two_le]
      exact Nat.pow_le_pow_right pr.pos (height p hp)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (fun p h => mem_range.mpr (by linarith [support p h]))
        (fun _ _ => Nat.zero_le _) (fun p _ _ => Nat.one_le_pow _ _ (by omega : 0 < max 2 p))

theorem successor_cap {m K s r : ℕ} (mK : m≤K)
    (src : r∣2^(2*m)+1) (edge : s∣r+1) : s≤2^(2*K)+2 := by
  have root := Nat.le_of_dvd (by positivity : 0<2^(2*m)+1) src
  have target := Nat.le_of_dvd (Nat.succ_pos r) edge
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.mul_le_mul_left 2 mK)
  omega

theorem successor_card {m K : ℕ} (S : Finset ℕ) (mK : m≤K)
    (source : ∀s∈S,∃r:ℕ,r∣2^(2*m)+1 ∧ s∣r+1) : S.card≤2^(2*K)+3 := by
  have sub : S⊆range (2^(2*K)+3) := by
    intro s hs
    obtain ⟨r,src,edge⟩ := source s hs
    exact mem_range.mpr (by have := successor_cap mK src edge; omega)
  simpa only [card_range] using card_le_card sub

end IndexBounds

namespace CyclotomicLayers
open Finset
open scoped Classical

private theorem period (u : ℕ) : 4^u ≡ 4^(u%9) [MOD 19] := by
  calc
    4^u = 4^(u%9)*(4^9)^(u/9) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 4^(u%9)*1^(u/9) [MOD 19] := ((show 4^9 ≡ 1 [MOD 19] by decide).pow _).mul_left _
    _ = _ := by simp

private theorem negative_sign {x y : ℕ} (hx : ¬3∣x) (hy : ¬3∣y) : ¬19∣(4^x+1)+(4^y+1) := by
  intro bad
  have a := (period x).add_right 1
  have b := (period y).add_right 1
  have bz := Nat.modEq_zero_iff_dvd.mp ((a.add b).symm.trans bad.modEq_zero_nat)
  have ht : ∀i:Fin 9, ∀j:Fin 9, ¬3∣i.val → ¬3∣j.val → ¬19∣(4^i.val+1)+(4^j.val+1) := by decide
  exact ht ⟨x%9,Nat.mod_lt _ (by decide)⟩ ⟨y%9,Nat.mod_lt _ (by decide)⟩ (by change ¬3∣x%9;omega) (by change ¬3∣y%9;omega) bz

private theorem lift_nineteen {v j : ℕ} (vp : 0<v) (d : 19^j ∣ 4^v-1) :
    j ≤ 1+padicValNat 19 v := by
  haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
  have pw : 1≤(4:ℕ)^v := Nat.one_le_pow _ _ (by decide)
  have eq := (Nat.modEq_iff_dvd' pw).mpr d
  have mul := eq.pow 9
  rw [one_pow,←pow_mul,mul_comm v 9,pow_mul] at mul
  have vb : 1 < (4^9:ℕ)^v := one_lt_pow₀ (by decide) vp.ne'
  have val := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt vb)).mp ((Nat.modEq_iff_dvd' vb.le).mp mul)
  have lte := padicValNat.pow_sub_pow (p:=19) (x:=4^9) (y:=1) (by decide) (by decide) (by decide) (by decide) vp.ne'
  have sn : 4^9-1≠0 := by decide
  have e1 : 1≤padicValNat 19 (4^9-1) := (padicValNat_dvd_iff_le sn).mp (by decide)
  have e2 : ¬2≤padicValNat 19 (4^9-1) := fun h => (by decide : ¬19^2∣4^9-1) ((padicValNat_dvd_iff_le sn).mpr h)
  rw [one_pow,show padicValNat 19 (4^9-1)=1 by omega] at lte
  omega

theorem from_sign {p h W j : ℕ} (p2 : 1<p) (hp : 0<h) (c3 : ¬3∣h*p) (h3 : ¬3∣h)
    (h19 : ¬19∣h) (balance : (4^h+1)*W=4^(h*p)+1)
    (sq : W^2≡1 [MOD 19^j]) : 19^(j-1)∣p-1 := by
  haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
  let X:=4^(h*p)+1
  let Y:=4^h+1
  have hp2 : h≤h*p := Nat.le_mul_of_pos_right _ (by omega)
  have xy : Y≤X := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<4) hp2) 1
  have eq : Y^2*W^2=X^2 := by dsimp [X,Y]; rw [←mul_pow,balance]
  have ht := sq.mul_left (Y^2)
  rw [mul_one,eq] at ht
  have dsq := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left xy 2)).mp ht.symm
  rw [Nat.sq_sub_sq] at dsq
  have cop : (19^j).Coprime (X+Y) := ((show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr (negative_sign c3 h3)).pow_left j
  have den : 19^j∣X-Y := cop.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using dsq)
  have index : h*p=h+h*(p-1) := by simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z => h*z) (show p=1+(p-1) by omega)
  have offset : X-Y=4^h*(4^(h*(p-1))-1) := by
    change (4^(h*p)+1)-(4^h+1)=4^h*(4^(h*(p-1))-1)
    calc
      _ = 4^h*4^(h*(p-1))-4^h := by rw [Nat.add_sub_add_right,index,pow_add]
      _ = _ := by simpa only [Nat.mul_one] using (Nat.mul_sub (4^h) (4^(h*(p-1))) 1).symm
  rw [offset] at den
  have c4 : (19^j).Coprime (4^h) := ((by decide : Nat.Coprime 19 4).pow_left j).pow_right h
  have val := lift_nineteen (Nat.mul_pos hp (by omega : 0<p-1)) (c4.dvd_of_dvd_mul_left den)
  rw [padicValNat.mul hp.ne' (by omega),padicValNat.eq_zero_of_not_dvd h19,zero_add] at val
  exact (padicValNat_dvd_iff_le (by omega : p-1≠0)).mpr (by omega)

open Finset
open scoped Classical

private theorem unramified {p k : ℕ} (pp : p.Prime) (big : 5<p) : ¬p∣4^(p^k)+1 := by
  haveI : Fact p.Prime := ⟨pp⟩
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at eq
  rw [ZMod.pow_card_pow] at eq
  have five := (ZMod.natCast_eq_zero_iff 5 p).mp (by norm_num at eq ⊢;exact eq)
  exact (not_le_of_gt big) (Nat.le_of_dvd (by decide : 0<5) five)

private theorem layer_fresh {p r k Q : ℕ} (pp : p.Prime) (big : 5<p) (rp : r.Prime)
    (hit : r∣Q) (eq : (4^(p^k)+1)*Q=4^(p^(k+1))+1) : ¬r∣4^(p^k)+1 := by
  intro old
  have r2 : r≠2 := by
    rintro rfl
    have even : 2∣(4:ℕ)^(p^k) := (by decide : 2∣4).trans (dvd_pow_self 4 (pow_ne_zero _ pp.ne_zero))
    omega
  have r4 : ¬r∣4^(p^k) := fun hd => by
    exact rp.not_dvd_one ((Nat.dvd_add_right hd).mp old)
  have notp : ¬r∣p := by
    intro d
    have er := (Nat.prime_dvd_prime_iff_eq rp pp).mp d
    exact unramified pp big (er ▸ old)
  haveI : Fact r.Prime := ⟨rp⟩
  have odd := pp.odd_of_ne_two (by omega)
  have lte := padicValNat.pow_add_pow (p:=r) (x:=4^(p^k)) (y:=1) (rp.odd_of_ne_two r2) old r4 odd
  rw [one_pow,padicValNat.eq_zero_of_not_dvd notp,add_zero,←pow_mul,←pow_succ] at lte
  have Qpos : 0<Q := by
    by_contra! not
    have ez : Q=0 := Nat.eq_zero_of_le_zero not
    apply Nat.succ_ne_zero (4^(p^(k+1)))
    simpa only [ez,mul_zero] using eq.symm
  rw [←eq,padicValNat.mul (Nat.succ_ne_zero _) Qpos.ne'] at lte
  have one : 1≤padicValNat r Q := (padicValNat_dvd_iff_le Qpos.ne').mp (by simpa using hit)
  change padicValNat r (4^(p^k)+1)+padicValNat r Q=padicValNat r (4^(p^k)+1) at lte
  omega

theorem layer_order {p r k Q : ℕ} (pp : p.Prime) (big : 5<p) (rp : r.Prime)
    (hit : r∣Q) (eq : (4^(p^k)+1)*Q=4^(p^(k+1))+1) :
    orderOf (2:ZMod r)=4*p^(k+1) ∧ 4*p^(k+1)∣r-1 := by
  haveI : Fact r.Prime := ⟨rp⟩
  have hnew := layer_fresh pp big rp hit eq
  have rd : r∣4^(p^(k+1))+1 := eq ▸ dvd_mul_of_dvd_right hit _
  have r2 : r≠2 := by
    rintro rfl
    have even : 2∣(4:ℕ)^(p^(k+1)) := (by decide : 2∣4).trans (dvd_pow_self 4 (pow_ne_zero _ pp.ne_zero))
    omega
  haveI : Fact (2<r) := ⟨lt_of_le_of_ne rp.two_le (Ne.symm r2)⟩
  have two : (2:ZMod r)≠0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using z)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  let d:=orderOf (2:ZMod r)
  have pownew : (2:ZMod r)^(2*p^(k+1))= -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr rd
    push_cast at hz
    rw [pow_mul]
    norm_num at hz ⊢
    linear_combination hz
  have dBig : d∣4*p^(k+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*p^(k+1)=2*p^(k+1)*2 by ring,pow_mul,pownew,neg_one_sq]
  have dShort : ¬d∣2*p^(k+1) := by
    intro h
    have hh := orderOf_dvd_iff_pow_eq_one.mp h
    exact (ZMod.neg_one_ne_one (n:=r)) (pownew.symm.trans hh)
  obtain ⟨u,v,ud,vd,de⟩ := exists_dvd_and_dvd_of_dvd_mul dBig
  obtain ⟨j,jle,vj⟩ := (Nat.dvd_prime_pow pp).mp vd
  have u4 : u=4 := by
    by_contra n4
    have ut : u∈(4:ℕ).divisors := Nat.mem_divisors.mpr ⟨ud,by decide⟩
    rw [show (4:ℕ).divisors={1,2,4} by decide] at ut
    have u2 : u∣2 := by
      simp only [mem_insert,mem_singleton] at ut
      rcases ut with rfl | rfl | eq <;> simp_all
    exact dShort (de ▸ Nat.mul_dvd_mul u2 vd)
  have order : d=4*p^j := by rw [de,u4,vj]
  have jj : j=k+1 := by
    by_contra ne
    have small : j≤k := by omega
    have z : (2:ZMod r)^(4*p^k)=1 := orderOf_dvd_iff_pow_eq_one.mp (show d∣4*p^k from by rw [order];exact Nat.mul_dvd_mul_left 4 (pow_dvd_pow _ small))
    have no : (2:ZMod r)^(2*p^k)≠1 := by
      intro h
      have odd := pp.odd_of_ne_two (by omega)
      have hh := congrArg (fun z:ZMod r => z^p) h
      change ((2:ZMod r)^(2*p^k))^p=1^p at hh
      rw [←pow_mul, Nat.mul_assoc,←pow_succ,pownew,one_pow] at hh
      exact (ZMod.neg_one_ne_one (n:=r)) hh
    have sq : ((2:ZMod r)^(2*p^k))^2=1 := by
      rw [←pow_mul,show 2*p^k*2=4*p^k by ring,z]
    have minus := (sq_eq_one_iff.mp sq).resolve_left no
    apply hnew
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    rw [pow_mul] at minus
    norm_num at minus ⊢
    linear_combination minus
  rw [jj] at order
  exact ⟨order,order ▸ ZMod.orderOf_dvd_card_sub_one two⟩

open Finset
open scoped Classical

private theorem first_data {p : ℕ} (pp : p.Prime) (big : 130 < p) :
    5*((4^p+1)/5)=4^p+1 ∧ 1 < (4^p+1)/5 := by
  have od:=pp.odd_of_ne_two (by omega)
  have d : 5∣4^p+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 4 1
  have eq:=Nat.mul_div_cancel' d
  refine ⟨eq,?_⟩
  have pw : 4^1 < 4^p := Nat.pow_lt_pow_right (by decide : 1<4) pp.one_lt
  norm_num only [pow_one] at pw
  omega

theorem first_min {p : ℕ} (pp : p.Prime) (big : 130 < p) :
    ∃r∈((4^p+1)/5).primeFactors, ∀u∈((4^p+1)/5).primeFactors,
      (r+1).factorization 19 ≤ (u+1).factorization 19 := by
  let Q:=(4^p+1)/5
  have qpos : 1<Q := (first_data pp big).2
  have rm : Q.minFac∈Q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime qpos.ne',Nat.minFac_dvd Q,(lt_trans (by decide : 0<1) qpos).ne'⟩
  exact Q.primeFactors.exists_min_image (fun r => (r+1).factorization 19) ⟨Q.minFac,rm⟩

theorem square_one {Q j : ℕ} (Qpos : 0<Q)
    (div : ∀u∈Q.primeFactors, 19^j∣u+1) : Q^2≡1 [MOD 19^j] := by
  have fr (u : ℕ) (um : u∈Q.primeFactors) : u^2≡1 [MOD 19^j] := by
    have u1 := (Nat.prime_of_mem_primeFactors um).one_lt
    apply ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0<u))).mpr ?_).symm
    rw [show u^2-1=(u-1)*(u+1) by simpa only [one_pow,Nat.mul_comm (u+1)] using Nat.sq_sub_sq u 1]
    exact dvd_mul_of_dvd_right (div u um) _
  have P := Nat.prod_primeFactors_pow_factorization Qpos.ne'
  rw [show Q^2=(∏u∈Q.primeFactors,u^Q.factorization u)^2 from congrArg (fun x:ℕ => x^2) P,←Finset.prod_pow]
  apply Nat.ModEq.prod_one
  intro u um
  simpa only [←pow_mul,mul_comm (Q.factorization u) 2,one_pow] using (fr u um).pow (Q.factorization u)

theorem linear_from_pair {j p D : ℕ} (hp : 1<p) (hD : 0<D)
    (positive : 1 < 19^j*D) (jm : 19^(j-1)∣p-1) (pd : p∣19^j*D-1) :
    18*p < 361*D := by
  have pl := Nat.le_of_dvd (Nat.sub_pos_of_lt positive) pd
  by_cases small : j≤1
  · have pw := Nat.pow_le_pow_right (by decide : 0<19) small
    rw [pow_one] at pw
    have le := Nat.mul_le_mul_right D pw
    omega
  let A:=19^(j-1)
  have powid : 19^j=A*19 := by dsimp [A];rw [←pow_succ];congr 1;omega
  have A19 : 19≤A := by
    have b := Nat.pow_le_pow_right (by decide : 0<19) (by omega : 1 ≤ j-1)
    simpa only [A,pow_one] using b
  obtain ⟨k,hk⟩:=pd
  rw [powid] at hk
  have pc : 1≡p [MOD A] := (Nat.modEq_iff_dvd' hp.le).mpr jm
  have ck := pc.mul_right k
  rw [one_mul,←hk] at ck
  have ck' := ck.add_right 1
  have tn : 0<A*19*D := Nat.mul_pos (Nat.mul_pos (by omega : 0<A) (by decide)) hD
  rw [Nat.sub_add_cancel tn] at ck'
  have az : A∣A*19*D := (dvd_mul_right A 19).trans (dvd_mul_right (A*19) D)
  have kdiv := Nat.modEq_zero_iff_dvd.mp (ck'.trans az.modEq_zero_nat)
  have kmin := Nat.le_of_dvd (Nat.succ_pos _) kdiv
  have Ak : A-1≤k := by omega
  have right := Nat.mul_le_mul_left p Ak
  have lt : p*(A-1) < A*19*D := calc
    _ ≤ p*k := right
    _ = A*19*D-1 := hk.symm
    _ < A*19*D := Nat.sub_lt tn (by decide)
  have lt18 := Nat.mul_lt_mul_of_pos_left lt (by decide : 0<18)
  have rel : 342*A≤361*(A-1) := by omega
  have mult := Nat.mul_le_mul_right D rel
  by_contra! bad
  have back := Nat.mul_le_mul_right (A-1) bad
  apply Nat.lt_irrefl (18*(p*(A-1)))
  calc
    18*(p*(A-1)) < 18*(A*19*D) := lt18
    _ = 342*A*D := by ring
    _ ≤ 361*(A-1)*D := mult
    _ = 361*D*(A-1) := by ring
    _ ≤ 18*p*(A-1) := back
    _ = 18*(p*(A-1)) := by ring

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem layer_linear {p k Q r : ℕ} (pp : p.Prime) (big : 130 < p)
    (eq : (4^(p^k)+1)*Q=4^(p^(k+1))+1) (rm : r∈Q.primeFactors)
    (minimal : ∀u∈Q.primeFactors, (r+1).factorization 19 ≤ (u+1).factorization 19) :
    let j:=(r+1).factorization 19
    let D:=(r+1)/(2*19^j)
    r+1=2*19^j*D ∧ 0<D ∧ D≤r+1 ∧ 18*p^(k+1)<361*D := by
  let j:=(r+1).factorization 19
  let D:=(r+1)/(2*19^j)
  have rp:=Nat.prime_of_mem_primeFactors rm
  have old:=layer_order pp (by omega : 5<p) rp (Nat.dvd_of_mem_primeFactors rm) eq
  have r4 : 4∣r-1 := (dvd_mul_right 4 (p^(k+1))).trans old.2
  have rp2:=rp.two_le
  have tw : 2∣r+1 := by omega
  have powd : 19^j∣r+1 := (by decide : Nat.Prime 19).pow_dvd_iff_le_factorization (Nat.succ_ne_zero r) |>.mpr (le_refl _)
  have div := ((by decide : Nat.Coprime 2 19).pow_right j).mul_dvd_of_dvd_of_dvd tw powd
  have de : r+1=2*19^j*D := (Nat.mul_div_cancel' div).symm
  have Dval : 0<D := by
    by_contra! nn
    rw [Nat.eq_zero_of_le_zero nn,mul_zero] at de
    omega
  have qp : 0<Q := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp rm).2.2
  have sq := square_one qp (j:=j) (fun u um =>
    ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mpr (minimal u um))
  have g3 : ¬3∣p := fun d => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d)
  have g19 : ¬19∣p := fun d => (by omega : 19≠p) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d)
  have h3 : ¬3∣p^k := fun h => g3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  have lift := from_sign (p:=p) (h:=p^k) pp.one_lt (pow_pos pp.pos k)
    (fun h => ((by decide : Nat.Prime 3).dvd_mul.mp h).elim h3 g3) h3
    (fun h => g19 ((by decide : Nat.Prime 19).dvd_of_dvd_pow h))
    (by simpa only [pow_succ p k] using eq) sq
  have c1 := (Nat.modEq_iff_dvd' pp.one_lt.le).mpr lift
  have up : 1 < p^(k+1) := one_lt_pow₀ pp.one_lt (Nat.succ_ne_zero k)
  have lift' : 19^(j-1)∣p^(k+1)-1 :=
    (Nat.modEq_iff_dvd' up.le).mp (by simpa only [one_pow] using c1.pow (k+1))
  have pq : p^(k+1)∣r-1 := (dvd_mul_left (p^(k+1)) 4).trans old.2
  have d2 : r-1=2*(19^j*D-1) := by rw [Nat.mul_assoc] at de;omega
  have pos : 1 < 19^j*D := by rw [Nat.mul_assoc] at de;omega
  have cut : ¬p∣2 := fun d => (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) d)
  have cop := (pp.coprime_iff_not_dvd.mpr cut).pow_left (k+1)
  rw [d2] at pq
  exact ⟨de,Dval,Nat.div_le_self _ _,linear_from_pair up Dval pos lift' (cop.dvd_of_dvd_mul_left pq)⟩

private theorem selected_linear {m e p : ℕ} {P : Finset ℕ}
    (po : Odd m) (pp : p.Prime) (big : 130 < p)
    (pr : ∀r∈P,r.Prime ∧ r≠2)
    (bal : (2^(2*m)+1)*(1+19^e)*(∏ r∈P, (r+1))=2^(2*m+1)*19^e*(∏ r∈P, r))
    (k : ℕ) (hk : k < m.factorization p) :
    ∃s∈P, s≠19 ∧ ∃r∈P, orderOf (2:ZMod r)=4*p^(k+1) ∧ r∣2^(2*m)+1 ∧ s∣r+1 ∧
       18*p^(k+1)<361*((r+1)/(2*19^((r+1).factorization 19))) := by
  let old:=4^(p^k)+1
  let new:=4^(p^(k+1))+1
  let Q:=new/old
  have odd:=pp.odd_of_ne_two (by omega)
  have divide : old∣new := by
    simpa only [old,new,pow_succ p k,pow_mul,one_pow] using odd.nat_add_dvd_pow_add_pow (4^(p^k)) 1
  have eq : old*Q=new := Nat.mul_div_cancel' divide
  have grow : old<new := Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1<4) (Nat.pow_lt_pow_right pp.one_lt (Nat.lt_succ_self k))) 1
  have QB : 1<Q := by
    by_contra! small
    have le := Nat.mul_le_mul_left old small
    rw [eq,mul_one] at le
    omega
  have pd : p^(k+1)∣m := (pp.pow_dvd_iff_le_factorization po.pos.ne').mpr hk
  obtain ⟨d,md⟩:=pd
  have od : Odd d := (Nat.odd_mul.mp (md ▸ po)).2
  have into : new∣2^(2*m)+1 := by
    have hit := od.nat_add_dvd_pow_add_pow (4^(p^(k+1))) 1
    simpa only [new,md,pow_mul,one_pow,show (2:ℕ)^2=4 by decide] using hit
  have qf : Q.minFac∈Q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime QB.ne',Nat.minFac_dvd Q,(lt_trans (by decide : 0<1) QB).ne'⟩
  obtain ⟨r,rm,small⟩ := Q.primeFactors.exists_min_image (fun r=> (r+1).factorization 19) ⟨_,qf⟩
  let j:=(r+1).factorization 19
  let D:=(r+1)/(2*19^j)
  obtain ⟨de,pos,_,linear⟩:=layer_linear pp big eq rm small
  change r+1=2*19^j*D at de
  change 18*p^(k+1)<361*D at linear
  have ppw : p≤p^(k+1) := Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self p (Nat.succ_ne_zero k))
  have DB : 1<D := by omega
  obtain ⟨s,sp,sd⟩:=Nat.exists_prime_and_dvd DB.ne'
  have rp:=Nat.prime_of_mem_primeFactors rm
  have rord:=layer_order pp (by omega : 5<p) rp (Nat.dvd_of_mem_primeFactors rm) eq
  have r4 : 4∣r-1 := (dvd_mul_right 4 (p^(k+1))).trans rord.2
  have psmall : p≤r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt rp.one_lt)
    (((dvd_pow_self p (Nat.succ_ne_zero k)).trans (dvd_mul_left _ 4)).trans rord.2)
  have ds : s∣r+1 := de ▸ dvd_mul_of_dvd_right sd _
  have s2 : s≠2 := by
    rintro rfl
    obtain ⟨v,dv⟩:=sd
    have bad : 4∣r+1 := ⟨19^j*v,by rw [de,dv];ring⟩
    omega
  have s19 : s≠19 := by
    rintro rfl
    obtain ⟨v,dv⟩:=sd
    have bad : 19^(j+1)∣r+1 := ⟨2*v,by rw [de,dv,pow_succ];ring⟩
    have imp := ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp bad
    exact Nat.not_succ_le_self j imp
  have ledger:=facts (m:=2*m) (K:=19^e) (K':=1+19^e) pr (prime_dvd_prime_pow (by decide : Nat.Prime 19)) bal
  have rb : r∣2^(2*m)+1 := (Nat.dvd_of_mem_primeFactors rm).trans ((eq ▸ dvd_mul_left Q old).trans into)
  have rP := ledger.2.1 r rp (by omega) (by simp only [mem_singleton];omega) rb
  exact ⟨s,ledger.1 s sp s2 (by simpa only [mem_singleton] using s19) r rP ds,s19,r,rP,rord.1,rb,ds,linear⟩

theorem count_linear {m e p : ℕ} {P : Finset ℕ}
    (po : Odd m) (pp : p.Prime) (big : 130 < p)
    (pr : ∀r∈P,r.Prime ∧ r≠2)
    (bal : (2^(2*m)+1)*(1+19^e)*(∏ r∈P, (r+1))=2^(2*m+1)*19^e*(∏ r∈P, r)) :
    m.factorization p ≤
      (P.filter (fun s => ∃i:ℕ, 1 ≤ i ∧ i ≤ m.factorization p ∧ ∃r∈P,
        orderOf (2:ZMod r)=4*p^i ∧ r∣2^(2*m)+1 ∧ s∣r+1 ∧
        18*p^i<361*((r+1)/(2*19^((r+1).factorization 19))))).card := by
  classical
  have select (i : Fin (m.factorization p)) := selected_linear po pp big pr bal i.val i.isLt
  choose s sm sn r rm ro rb ds weight using select
  let T:=P.filter (fun s => ∃i:ℕ, 1 ≤ i ∧ i ≤ m.factorization p ∧ ∃r∈P,
        orderOf (2:ZMod r)=4*p^i ∧ r∣2^(2*m)+1 ∧ s∣r+1 ∧
        18*p^i<361*((r+1)/(2*19^((r+1).factorization 19))))
  have ent (i : Fin (m.factorization p)) : s i∈T :=
    mem_filter.mpr ⟨sm i,i.val+1,Nat.succ_le_succ (Nat.zero_le _),i.isLt,r i,rm i,ro i,rb i,ds i,weight i⟩
  have ledger:=facts (m:=2*m) (K:=19^e) (K':=1+19^e) pr (prime_dvd_prime_pow (by decide : Nat.Prime 19)) bal
  have inj : Function.Injective s := by
    intro i j same
    have sr := pr (s i) (sm i)
    have rr := ledger.2.2.1 (s i) sr.1 sr.2 (by simpa only [mem_singleton] using sn i)
      (r i) (rm i) (r j) (rm j) (ds i) (same ▸ ds j)
    have eo : 4*p^(i.val+1)=4*p^(j.val+1) := by rw [←ro i,←ro j,rr]
    have ep := Nat.eq_of_mul_eq_mul_left (by decide : 0<4) eo
    apply Fin.ext
    exact Nat.succ.inj ((Nat.pow_right_inj pp.one_lt).mp ep)
  have card := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=T) s (fun i _=>ent i) (fun _ _ _ _ eq => inj eq)
  simpa only [Finset.card_univ,Fintype.card_fin,T] using card

theorem first_linear {p r : ℕ} (pp : p.Prime) (big : 130 < p)
    (rm : r∈((4^p+1)/5).primeFactors)
    (minimal : ∀u∈((4^p+1)/5).primeFactors, (r+1).factorization 19 ≤ (u+1).factorization 19) :
    let j:=(r+1).factorization 19
    let D:=(r+1)/(2*19^j)
    r+1=2*19^j*D ∧ 0<D ∧ D≤r+1 ∧ 18*p<361*D := by
  have eq:=(first_data pp big).1
  have h:=layer_linear (k:=0) pp big (Q:=(4^p+1)/5) (by simpa only [Nat.zero_add,pow_zero,pow_one,one_mul] using eq) rm minimal
  simpa only [Nat.zero_add,pow_one] using h

theorem first_cap {p r : ℕ} (pp : p.Prime) (big : 130 < p)
    (rm : r∈((4^p+1)/5).primeFactors)
    (minimal : ∀u∈((4^p+1)/5).primeFactors, (r+1).factorization 19 ≤ (u+1).factorization 19) :
    p ≤ 21*((r+1)/(2*19^((r+1).factorization 19))) := by
  have cap := (first_linear pp big rm minimal).2.2.2
  omega

end CyclotomicLayers

namespace BranchWeights
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one
  path_bound exists_child two_mul_le B_step one_add_le_B two_pow_of_no_odd_prime mersenne_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2 (nx7_no13_cl nx127_no35 far_step)

theorem pure_five_gain {a e w D : ℕ} {P X : Finset ℕ} (ha : a%4=2)
    (ps : ∀p∈P,p.Prime ∧ p≠2) (sub : X⊆P) (x5 : 5∈X) (n13 : 13∉P)
    (bal : (2^a+1)*(1+19^e)*(∏r∈P,(r+1))=2^(a+1)*19^e*(∏r∈P,r))
    (cell : D*(∏r∈X,(r+1))=2^w*(∏r∈X,r)) :
    (∏r∈X,(1+1/(r:ℚ))) ≤ 1993/1000 := by
  classical
  obtain ⟨child,_,unique,once,_,square,_,_⟩ := facts ps (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 19)) bal
  have sole3 (p : ℕ) (hp : p∈X) (hit : 3∣p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by decide) p (sub hp) 5 (sub x5) hit (by decide)
  have no5 (p : ℕ) (hp : p∈X) : ¬5∣p+1 := once 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha) p (sub hp)
  have no13 (p : ℕ) (hp : p∈X) : ¬13∣p+1 := fun h=>n13 (child 13 (by decide) (by decide) (by decide) p (sub hp) h)
  let B (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  let β (p : ℕ) : ℚ := if p=3 then 8/5 else if p=5 then 6/5 else if p=7 then (8/7)*(224/222)
    else if p=127 then (128/127)*(508/506) else B p
  have band (p : ℕ) (hp : p∈X) : 1+1/(p:ℚ)≤β p ∧ β p≤B p := by
    by_cases e3 : p=3
    · subst p; norm_num [β,B]
    by_cases e5 : p=5
    · subst p; norm_num [β,B]
    by_cases e7 : p=7
    · subst p; norm_num [β,B]
    by_cases e127 : p=127
    · subst p; norm_num [β,B]
    simp only [β,if_neg e3,if_neg e5,if_neg e7,if_neg e127]
    exact ⟨one_add_le_B (ps p (sub hp)).1.two_le,le_rfl⟩
  have edge (p : ℕ) (hp : p∈X) (c : ℕ) (hc : c∈X) (hd : c∣p+1) :
      (1+1/(c:ℚ))*β p ≤ β c := by
    have upper := (band p hp).2
    have pp := (ps p (sub hp)).1
    by_cases eq : c=3
    · subst c; have same := sole3 p hp hd; subst p; norm_num [β]
    by_cases f5 : c=5
    · exact False.elim (no5 p hp (f5 ▸ hd))
    by_cases f7 : c=7
    · subst c
      have np5 : p≠5 := fun z=>(by decide : ¬7∣5+1) (z ▸ hd)
      have cut := nx7_no13_cl pp (fun z=>n13 (z ▸ sub hp)) hd (fun h=>np5 (sole3 p hp h))
        (no5 p hp) (no13 p hp) (square 7 (by decide) (by decide) (by decide) p (sub hp))
      exact far_step (c:=7) (N:=223) (by decide) cut upper (by norm_num [β])
    by_cases f127 : c=127
    · subst c
      have np5 : p≠5 := fun z=>(by decide : ¬127∣5+1) (z ▸ hd)
      have cut := nx127_no35 pp hd (fun h=>np5 (sole3 p hp h)) (no5 p hp)
      exact far_step (c:=127) (N:=507) (by decide) (by omega) upper (by norm_num [β])
    have min := two_mul_le (ps c (sub hc)).1 (ps c (sub hc)).2 pp (ps p (sub hp)).2 hd
    rw [show β c=B c by simp [β,eq,f5,f7,f127]]
    exact (mul_le_mul_of_nonneg_left upper (by positivity : 0≤1+1/(c:ℚ))).trans (B_step (ps c (sub hc)).1.two_le min)
  obtain ⟨g,gp⟩ := exists_child (∅ : Finset ℕ)
  have pure : (2^0+1)*D*(∏r∈X,(r+1))=2^(0+1)*2^w*(∏r∈X,r) := by
    change 2*D*(∏r∈X,(r+1))=2*2^w*(∏r∈X,r)
    linear_combination 2*cell
  obtain ⟨nextX,_,uniqueX,_,_,_,_,_⟩ := facts (fun p hp=>ps p (sub hp))
    (prime_dvd_prime_pow (e:=w) Nat.prime_two) pure
  have closed (p : ℕ) (hp : p∈X) (h : g p≠1) : g p∈X := by
    have good := (gp p).2.2.1 h
    exact nextX (g p) good.1 good.2.1 (by simpa using good.2.1) p hp (gp p).1
  have path := path_bound g β X.card X rfl (fun p hp=>(ps p (sub hp)).1.pos)
    (fun p hp hg=>by
      have pp := ps p (sub hp)
      have cp := ps (g p) (sub hg)
      have lo := two_mul_le cp.1 cp.2 pp.1 pp.2 (gp p).1
      have := cp.1.two_le; omega)
    (fun p hp r hr hg eq=>uniqueX (g p) (ps _ (sub hg)).1 (ps _ (sub hg)).2
      (by simpa using (ps _ (sub hg)).2) p hp r hr (gp p).1 (eq ▸ (gp r).1))
    (fun p hp=>(band p hp).1) (fun p hp hg=>edge p hp (g p) hg (gp p).1)
  let L := X.filter (fun q=>g q∉X)
  have lX : L⊆X := filter_subset _ _
  have bound := mersenne_bound β L (fun r hr=>(ps r (sub (lX hr))).1)
    (fun r hr=>by
      have gone := (mem_filter.mp hr).2
      have term : g r=1 := by by_contra no; exact gone (closed r (lX hr) no)
      exact two_pow_of_no_odd_prime (fun c cp c2 dv=>notMem_empty c ((gp r).2.1 term c cp c2 dv)))
    (fun r hr=>⟨lt_of_lt_of_le (by positivity : 0<1+1/(r:ℚ)) (band r (lX hr)).1,(band r (lX hr)).2⟩)
    (by norm_num [β,B])
  exact path.trans (bound.trans (by norm_num [β,B]))

private theorem half_gap {D k w : ℕ} (hk : 10≤k)
    (sides : D=2^(k+1)*(2^k-1)+1 ∨ D=2^(k+1)*(2^k+1)+1)
    (floor : 8*D≤5*2^w) (ceil : 1000*2^w≤1993*D) : False := by
  let x := 2^k
  have big : 1024≤x := Nat.pow_le_pow_right (by decide : 0<2) hk
  have sq : 1024*x≤x*x := Nat.mul_le_mul_right x big
  have hbase : 2^(2*k+1)=2*x*x := by dsimp only [x]; rw [pow_succ,show 2*k=k+k by omega,pow_add]; ring
  have sides' : D=2*x*(x-1)+1 ∨ D=2*x*(x+1)+1 := by simpa only [x,pow_succ,Nat.mul_comm (2^k) 2] using sides
  have close : 2*x*x≤D+2*x ∧ D≤2*x*x+2*x+1 := by
    have sub : x-1+1=x := by omega
    rcases sides' with eq|eq <;> constructor <;> nlinarith only [eq,congrArg (fun z=>2*x*z) sub,x.zero_le]
  have index : 2*k+2≤w := by
    by_contra! lt
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show w≤2*k+1 by omega)
    rw [hbase] at p
    nlinarith only [p,floor,close.1,sq,big]
  have p := Nat.pow_le_pow_right (by decide : 0<2) index
  rw [show 2*k+2=2*k+1+1 by omega,pow_succ,hbase] at p
  nlinarith only [p,ceil,close.2,sq,big]

theorem no_pure_five {a k e w D : ℕ} {P X : Finset ℕ} (hk : 10≤k) (ha : a%4=2)
    (sides : D=2^(k+1)*(2^k-1)+1 ∨ D=2^(k+1)*(2^k+1)+1)
    (ps : ∀p∈P,p.Prime ∧ p≠2) (sub : X⊆P) (x3 : 3∈X) (x5 : 5∈X) (n13 : 13∉P)
    (bal : (2^a+1)*(1+19^e)*(∏r∈P,(r+1))=2^(a+1)*19^e*(∏r∈P,r))
    (cell : D*(∏r∈X,(r+1))=2^w*(∏r∈X,r)) : False := by
  let T : Finset ℕ := {3,5}
  have inc : T⊆X := insert_subset x3 (singleton_subset_iff.mpr x5)
  have rest : (∏r∈X\T,r)≤ ∏r∈X\T,(r+1) := Finset.prod_le_prod' (fun r _=>by omega)
  have basic : 8*(∏r∈X,r)≤5*(∏r∈X,(r+1)) := by
    rw [←prod_sdiff (f:=fun r:ℕ=>r) inc,←prod_sdiff (f:=fun r:ℕ=>r+1) inc]
    rw [show (∏r∈T,r)=15 by decide,show (∏r∈T,(r+1))=24 by decide]
    omega
  have pos : 0<∏r∈X,r := Finset.prod_pos (fun r hr=>(ps r (sub hr)).1.pos)
  have low : 8*D≤5*2^w := by
    apply Nat.le_of_mul_le_mul_right _ pos
    nlinarith only [Nat.mul_le_mul_left D basic,cell]
  have cap := pure_five_gain ha ps sub x5 n13 bal cell
  have frac : (∏r∈X,(1+1/(r:ℚ)))=(∏r∈X,((r:ℚ)+1))/(∏r∈X,(r:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply prod_congr rfl
    intro r hr
    have nn : (r:ℚ)≠0 := by exact_mod_cast (ps r (sub hr)).1.ne_zero
    field_simp
  rw [frac] at cap
  have ppos : 0<∏r∈X,(r:ℚ) := Finset.prod_pos (fun r hr=>by exact_mod_cast (ps r (sub hr)).1.pos)
  have cross := (div_le_div_iff₀ ppos (by norm_num : (0:ℚ)<1000)).mp cap
  have num : (1000:ℚ)*(∏r∈X,((r:ℚ)+1))≤1993*(∏r∈X,(r:ℚ)) := by linarith only [cross]
  have ncap : 1000*(∏r∈X,(r+1))≤1993*(∏r∈X,r) := by
    apply (Nat.cast_le (α:=ℚ)).mp
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_prod] using num
  apply half_gap hk sides low
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [Nat.mul_le_mul_left D ncap,cell]

end BranchWeights

open Finset
open scoped Classical

/-- Bound the ordinary cofactor of one least-valuation prime in every first layer. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ k e : ℕ, ∀ P U X : Finset ℕ, ∀ upper : Bool,
    let m := 2*k+1
    let L := 2^(k+1)*(2^k-1)+1
    let H := 2^(k+1)*(2^k+1)+1
    let u := ∑r∈U,(r+1).factorization 2
    let t := ∑r∈U,(r+1).factorization 19
    let j := ∑r∈X,(r+1).factorization 19
    65≤k → (∀p∈m.primeFactors,131≤p) →
    256≤e → 256∣e → e%2048≠1024 → e%4096≠2048 → e%32768≠16384 →
    (∀r∈P,r.Prime ∧ r≠2 ∧ r≠19) → U⊆P → X⊆P → Disjoint U X →
    3∈X → 5∈X → 7∈P → 13∉P →
    (2^(2*m)+1)*(1+19^e)*(∏r∈P,(r+1))=2^(2*m+1)*19^e*(∏r∈P,r) →
    0<t → 0<j →
    (if upper then H else L)*(∏r∈U,(r+1))=2^u*19^t*(∏r∈U,r) →
    (if upper then H else L)≤2^u*19^t → 4*(2^u*19^t)<5*(if upper then H else L) →
    (if upper then L else H)*(∏r∈X,(r+1))=2^(∑r∈X,(r+1).factorization 2)*19^j*(∏r∈X,r) →
    ∀p∈m.primeFactors, let Q := ((4^p+1)/5).primeFactors
    ∃r∈Q,(∀q∈Q,(r+1).factorization 19≤(q+1).factorization 19) ∧
      (r+1)/(2*19^((r+1).factorization 19))≤B

/-- For a fixed prime base, bound the ordinary successors of its distinct order layers. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ C : ℕ, ∀ k e : ℕ, ∀ P U X : Finset ℕ, ∀ upper : Bool,
    let m := 2*k+1
    let L := 2^(k+1)*(2^k-1)+1
    let H := 2^(k+1)*(2^k+1)+1
    let u := ∑r∈U,(r+1).factorization 2
    let t := ∑r∈U,(r+1).factorization 19
    let j := ∑r∈X,(r+1).factorization 19
    65≤k → (∀p∈m.primeFactors,131≤p) →
    256≤e → 256∣e → e%2048≠1024 → e%4096≠2048 → e%32768≠16384 →
    (∀r∈P,r.Prime ∧ r≠2 ∧ r≠19) → U⊆P → X⊆P → Disjoint U X →
    3∈X → 5∈X → 7∈P → 13∉P →
    (2^(2*m)+1)*(1+19^e)*(∏r∈P,(r+1))=2^(2*m+1)*19^e*(∏r∈P,r) →
    0<t → 0<j →
    (if upper then H else L)*(∏r∈U,(r+1))=2^u*19^t*(∏r∈U,r) →
    (if upper then H else L)≤2^u*19^t → 4*(2^u*19^t)<5*(if upper then H else L) →
    (if upper then L else H)*(∏r∈X,(r+1))=2^(∑r∈X,(r+1).factorization 2)*19^j*(∏r∈X,r) →
    p∈m.primeFactors → (P.filter (fun s => ∃ i : ℕ, 1 ≤ i ∧ i ≤ m.factorization p ∧
      ∃r∈P,orderOf (2:ZMod r)=4*p^i ∧ r∣2^(2*m)+1 ∧ s∣r+1 ∧
        18*p^i < 361*((r+1)/(2*19^((r+1).factorization 19))))).card≤C

open Finset
open scoped Classical

theorem assemble
    (cofactor : ∀p r:ℕ,p.Prime → 130<p → r∈((4^p+1)/5).primeFactors →
      (∀q∈((4^p+1)/5).primeFactors,(r+1).factorization 19≤(q+1).factorization 19) →
      p ≤ 21*((r+1)/(2*19^((r+1).factorization 19))))
    (zeroImpossible : ∀ {k a e w D : ℕ} {P X : Finset ℕ}, 10 ≤ k → a%4=2 →
      (D=2^(k+1)*(2^k-1)+1 ∨ D=2^(k+1)*(2^k+1)+1) →
      (∀p∈P,p.Prime ∧ p≠2) → X⊆P → 3∈X → 5∈X → 13∉P →
      (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p) →
      D*(∏p∈X,(p+1))=2^w*(∏p∈X,p) → False)
    (h1 : H1) (h2 : H2) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2.H2 := by
  classical
  obtain ⟨B,hB⟩ := h1
  choose F hF using h2
  let M := 21*B
  let N := ∏p∈range (M+1),(max 2 p)^(F p)
  apply OriginalBalance.equivalence.mpr
  refine ⟨2*N,?_⟩
  intro a e P large phase initial el ed e10 e11 e14 pr p3 p5 p7 x13 no19 bal
  have even : 2∣e := (by decide : 2∣256).trans ed
  obtain ⟨k,U,X,Y,s,ak,kk,idx,us,_,_,pos,uc,low,high,xs,ux,x3,x5,xy,_,byroot,xc⟩ :=
    DivisorData.normalize large phase initial (by omega : 0<e) even pr p3 p5 no19 bal
  let m := 2*k+1
  let G := if s then 2^(k+1)*(2^k-1)+1 else 2^(k+1)*(2^k+1)+1
  let w := ∑r∈X,(r+1).factorization 2
  let j := ∑r∈X,(r+1).factorization 19
  change G*(∏r∈X,(r+1))=2^w*19^j*(∏r∈X,r) at xc
  rw [ak] at bal ⊢
  by_cases pure : j=0
  · have pcell : G*(∏r∈X,(r+1))=2^w*(∏r∈X,r) := by simpa only [pure,pow_zero,mul_one] using xc
    have side : G=2^(k+1)*(2^k-1)+1 ∨ G=2^(k+1)*(2^k+1)+1 := by cases s <;> simp [G]
    exact (zeroImpossible (by omega : 10≤k) (by omega : 2*(2*k+1)%4=2) side
      (fun r (h:r∈P) => ⟨(pr r h).1,(pr r h).2.1⟩) xs x3 x5 x13 bal pcell).elim
  · have charge : 0<j := Nat.pos_of_ne_zero pure
    have source := hB k e P U X s kk idx el ed e10 e11 e14 pr us xs ux x3 x5 p7 x13
      bal pos charge uc low high xc
    have support (p : ℕ) (pm : p∈m.primeFactors) : p≤M := by
      obtain ⟨r,hr,least,small⟩ := source p pm
      have ch := cofactor p r (Nat.prime_of_mem_primeFactors pm) (idx p pm) hr least
      exact ch.trans (Nat.mul_le_mul_left 21 small)
    have height (p : ℕ) (pm : p∈m.primeFactors) : m.factorization p≤F p := by
      have ct := CyclotomicLayers.count_linear (m:=m) (show Odd m from ⟨k,rfl⟩) (Nat.prime_of_mem_primeFactors pm)
        (idx p pm) (fun r h=>⟨(pr r h).1,(pr r h).2.1⟩) bal
      exact ct.trans (hF p k e P U X s kk idx el ed e10 e11 e14 pr us xs ux x3 x5 p7 x13
        bal pos charge uc low high xc pm)
    have mn := IndexBounds.index_bound F (by dsimp [m];omega : 0 < m) support height
    exact Nat.mul_le_mul_left 2 mn

open Finset
open scoped Classical

theorem necessary (sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2.H2) : H1 ∧ H2 := by
  classical
  obtain ⟨A,hA⟩ := OriginalBalance.equivalence.mp sol
  have cap (k e : ℕ) (P : Finset ℕ) (kk : 65≤k)
      (index : ∀p∈(2*k+1).primeFactors,131≤p)
      (large : 256≤e) (d : 256∣e) (e10 : e%2048≠1024) (e11 : e%4096≠2048) (e14 : e%32768≠16384)
      (pr : ∀r∈P,r.Prime ∧ r≠2 ∧ r≠19) (c3 : 3∈P) (c5 : 5∈P) (c7 : 7∈P) (x13 : 13∉P)
      (eq : (2^(2*(2*k+1))+1)*(1+19^e)*(∏r∈P,(r+1))=2^(2*(2*k+1)+1)*19^e*(∏r∈P,r)) :
      2*(2*k+1)≤A := by
    exact hA _ _ P (by omega) (by omega) (DivisorData.prime_index index)
      large d e10 e11 e14 pr c3 c5 c7 x13 (OriginalBalance.no_repeated_binary (by omega)) eq
  refine ⟨⟨2^A+2,?_⟩,fun p => ⟨2^(2*A)+3,?_⟩⟩
  · intro k e P U X upper m L H u t j kk idx el ed e10 e11 e14 pr _ xs _ x3 x5 p7 x13 bal _ _ _ _ _ _ p pm
    have ak := cap k e P kk idx el ed e10 e11 e14 pr (xs x3) (xs x5) p7 x13 bal
    have pp := Nat.prime_of_mem_primeFactors pm
    obtain ⟨r,hr,least⟩ := CyclotomicLayers.first_min pp (show 130<p by have := idx p pm;omega)
    refine ⟨r,hr,least,?_⟩
    have pm' := Nat.le_of_dvd (by dsimp only [m];omega : 0 < m) (Nat.dvd_of_mem_primeFactors pm)
    have qpos : 0<(4^p+1)/5 := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2
    have rQ := Nat.le_of_dvd qpos (Nat.dvd_of_mem_primeFactors hr)
    have pow : 4^p≤2^A := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by dsimp only [m] at pm';omega)
    have div := Nat.div_le_self (4^p+1) 5
    exact (Nat.div_le_self (r+1) _).trans (by omega)
  · intro k e P U X upper m L H u t j kk idx el ed e10 e11 e14 pr _ xs _ x3 x5 p7 x13 bal _ _ _ _ _ _ _
    have ak := cap k e P kk idx el ed e10 e11 e14 pr (xs x3) (xs x5) p7 x13 bal
    apply IndexBounds.successor_card _ (show m≤A by dsimp only [m];omega)
    intro s hs
    obtain ⟨_,_,_,_,r,_,_,src,edge,_⟩ := mem_filter.mp hs
    exact ⟨r,src,edge⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2.H2 := by
  apply assemble
  · exact fun _ _ pp big rm least => CyclotomicLayers.first_cap pp big rm least
  · exact fun hk ha sides ps sub x3 x5 n13 bal cell => BranchWeights.no_pure_five hk ha sides ps sub x3 x5 n13 bal cell

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2_H2_R1
