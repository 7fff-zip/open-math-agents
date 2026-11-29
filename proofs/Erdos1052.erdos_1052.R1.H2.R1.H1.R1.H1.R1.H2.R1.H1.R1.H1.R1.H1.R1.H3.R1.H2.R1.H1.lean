import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.

/-!
For the registered odd exponent-eleven branch with a divisor in {3,5,7,11,13},
the binary valuation is at most10000. Partitioning the binary seed separates
the remaining eight ternary charges; exact finite component exclusions close
all possible allocations.

Credits: @adammcarter for the parent and merged source/path/tail framework;
@drdedge #47497 for source partition and normalization, copied here in full
and adapted to charge eight; @gregplumbly #41247 and @aroth01 for the exact
finite forest checker and chunk boundaries; @ryansolves #43638 for checked
divisor-hint acceleration. New arithmetic certificates were independently
audited. No local Lean download was used; the project checker is decisive.
-/



/- BEGIN ElevenComponentsNormalizationUnchecked.lean -/
/-! Component partition and normalization for the residual sole-3^11 balance.
Adapted from @drdedge, PR47497; eight-charge normalization and exceptional
charge-three/five cases are new. This file contains no finite certificates.
-/

namespace ElevenComponentTail
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

end ElevenComponentTail

namespace ElevenComponentTail
open Finset

set_option maxHeartbeats 1200000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end ElevenComponentTail

/-! Partition the prime successors according to two factors of the external source. -/
namespace ElevenComponents
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem partition_source (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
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

end ElevenComponents

/-! Identify the dyadic normalization of both source components. -/
namespace ElevenComponents
open Finset


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem levels {h : ℕ} (hh:h≤8) :
    2^(((3^h:ℕ).log2))≤3^h ∧ 3^h<2^(((3^h:ℕ).log2)+1) := by
  interval_cases h <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem dyadic_split {C D a : ℕ} (eq : C*D=2^(a-12)*3^8) :
    ∃ u h : ℕ,u≤a-12 ∧ h≤8 ∧ C=2^u*3^h ∧ D=2^(a-12-u)*3^(8-h) := by
  have cd : C∣2^(a-12)*3^8 := eq ▸ dvd_mul_right C D
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-12)=2^u*2^(a-12-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^8=3^h*3^(8-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem normalized {T a G u h : ℕ} (hh:h≤8) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-12)*3^8) : u+((3^h:ℕ).log2)=T := by
  obtain ⟨low,high⟩:=levels hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (4096:ℕ)*2^(a-12)=2^a := by
    calc 4096*2^(a-12) = 2^(12+(a-12)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 4096*(2^u*3^h)<6561*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 4096 hi
    calc 4096*(2^u*3^h)*G ≤ 2^a*6561 := by
           calc _ = 4096*((2^u*3^h)*G) := by ring
                _ ≤ 4096*(2^(a-12)*3^8) := high'
                _ = 2^a*6561 := by rw [←pa]; ring
         _ < 6561*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+((3^h:ℕ).log2)) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (((3^h:ℕ).log2))] at lead
    have zz : 32≤(2:ℕ)^T := (by decide : 32≤2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(((3^h:ℕ).log2)+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high (by positivity : 0<2^u)
    rw [pow_add] at lead
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem source_errors {T a G : ℕ} (big:100≤T) (le:T≤a)
    (factor : (2^T+1)*G=2^a+1) :
    0<G ∧ (2:ℚ)^T ≤ (1+1/(2:ℚ)^100)*((2:ℚ)^T+1) ∧
    (2:ℚ)^T+1 ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T) ≤ (1+1/(2:ℚ)^100)*G ∧
    (G:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^(a-T) := by
  let Z : ℕ := 2^T
  let Y : ℕ := 2^(a-T)
  have za : Z*Y=2^a := by dsimp [Y,Z]; rw [←pow_add]; congr 1; omega
  rw [←za] at factor
  change (Z+1)*G=Z*Y+1 at factor
  have g : 0<G := by
    by_contra! bad
    have hg:G=0 := by omega
    simp [hg] at factor
  have yy : 0<Y := by dsimp [Y]; positivity
  have bound : (2:ℕ)^100≤Z := Nat.pow_le_pow_right (by decide) big
  have eq : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have bnd : (2:ℚ)^100≤Z := by exact_mod_cast bound
  have zy : (0:ℚ)<Z := by dsimp [Z]; positivity
  have gy : G≤Y := by nlinarith only [factor,yy]
  have gyQ : (G:ℚ)≤Y := by exact_mod_cast gy
  have diff : 0≤(Y:ℚ)-G := sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg (sub_nonneg.mpr bnd) diff
  change 0<G ∧ (2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq : (Z:ℚ)=(2:ℚ)^T := by dsimp [Z]; push_cast; rfl
  have yq : (Y:ℚ)=(2:ℚ)^(a-T) := by dsimp [Y]; push_cast; rfl
  rw [←zq,←yq]
  refine ⟨g,?_,?_,?_,?_⟩
  · nlinarith only [zy]
  · linarith only [bnd]
  · nlinarith only [eq,diffZ]
  · linarith only [gyQ,show (0:ℚ)≤Y by positivity]

end ElevenComponents

/-! A complementary component with zero ternary charge. -/
namespace ElevenComponents
open Finset ElevenComponentTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end ElevenComponents

namespace ElevenComponents
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem complementary_levels {h : ℕ} (hh : h ≤ 8) (h3 : h ≠ 3) (h5 : h ≠ 5) :
    (3 ^ h : ℕ).log2 + (3 ^ (8 - h) : ℕ).log2 = 12 := by
  interval_cases h <;> norm_num at * <;> decide +kernel

/- The two exceptional logarithm carries force the complementary source
strictly below its elementary lower bound. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem exclude_log_carry {a T G D u h : ℕ}
    (large : 100 ≤ T) (long : 3 * T ≤ a) (hu : u ≤ a - 12)
    (norm : u + (3 ^ h : ℕ).log2 = T)
    (form : D = 2 ^ (a - 12 - u) * 3 ^ (8 - h))
    (factor : (2 ^ T + 1) * G = 2 ^ a + 1) (gd : G ≤ D)
    (charge : h = 3 ∨ h = 5) : False := by
  have scaled : 256 * D ≤ 243 * 2 ^ (a - T) := by
    rcases charge with rfl | rfl
    · rw [show (3 ^ 3 : ℕ).log2 = 4 by decide] at norm
      have pw : (2 : ℕ) ^ (a - T) = 256 * 2 ^ (a - 12 - u) := by
        rw [show a - T = 8 + (a - 12 - u) by omega, pow_add]
        norm_num
      rw [form, pw]
      norm_num <;> omega
    · rw [show (3 ^ 5 : ℕ).log2 = 7 by decide] at norm
      have pw : (2 : ℕ) ^ (a - T) = 32 * 2 ^ (a - 12 - u) := by
        rw [show a - T = 5 + (a - 12 - u) by omega, pow_add]
        norm_num
      rw [form, pw]
      norm_num <;> omega
  have gsmall := (Nat.mul_le_mul_left 256 gd).trans scaled
  have ff : (2 ^ T + 1) * G = 2 ^ T * 2 ^ (a - T) + 1 := by
    rw [← pow_add, show T + (a - T) = a by omega]
    exact factor
  have z32 : 32 ≤ (2 : ℕ) ^ T :=
    (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have yp : 0 < (2 : ℕ) ^ (a - T) := by positivity
  have upper := Nat.mul_le_mul_left (2 ^ T + 1) gsmall
  have lower := Nat.mul_le_mul_right (2 ^ (a - T)) z32
  nlinarith only [ff, upper, lower, yp]

/- An odd source factor at least 2^100+1 contradicts the normalized
eight-charge balance, conditional on the three finite component exclusions. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem source_split_excluded
    (small : ∀ (h m F : ℕ) (P : Finset ℕ), h = 1 ∨ h = 2 → 0 < F →
      (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F →
      (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      F * 2 ^ (3 ^ h).log2 * (∏ p ∈ P, (p + 1)) =
        2 ^ m * 3 ^ h * (∏ p ∈ P, p) → False)
    (four : ∀ (T : ℕ) (P : Finset ℕ), Odd T → 100 ≤ T →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      (2 ^ T + 1) * 64 * (∏ p ∈ P, (p + 1)) =
        2 ^ T * 81 * (∏ p ∈ P, p) → False)
    {a T G : ℕ} {P : Finset ℕ} (large : 100 ≤ T) (long : 3 * T ≤ a)
    (odd : Odd T)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (factor : (2 ^ T + 1) * G = 2 ^ a + 1)
    (raw : (2 ^ a + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p)) : False := by
  classical
  have eqFG : (2 ^ T + 1) * G * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p) := by rw [factor]; exact raw
  obtain ⟨L, R, _, un, C, D, cd, left, right⟩ :=
    partition_source P (2 ^ T + 1) G _ (fun p hp => ⟨(pr p hp).1, (pr p hp).2.1⟩) eqFG
  obtain ⟨u, h, hu, hh, cform, dform⟩ := dyadic_split cd
  have lp : L ⊆ P := un ▸ subset_union_left
  have rp : R ⊆ P := un ▸ subset_union_right
  have fl := source_le (fun p hp => (pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp => (pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2 ^ u * 3 ^ h) * G ≤ 2 ^ (a - 12) * 3 ^ 8 :=
    (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh large (by omega) factor fl upper
  have h3 : h ≠ 3 := fun he =>
    exclude_log_carry large long hu norm dform factor gr (Or.inl he)
  have h5 : h ≠ 5 := fun he =>
    exclude_log_carry large long hu norm dform factor gr (Or.inr he)
  have compnorm : a - 12 - u + (3 ^ (8 - h) : ℕ).log2 = a - T := by
    have := complementary_levels hh h3 h5
    omega
  obtain ⟨gp, fl, fu, gl, gu⟩ := source_errors large (by omega) factor
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h = 1 ∨ h = 2)
      (norm : u + (3 ^ h : ℕ).log2 = t) (pos : 0 < F)
      (lo : (2 : ℚ) ^ t ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
      (hi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ t)
      (sp : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
      (e : F * (∏ q ∈ S, (q + 1)) = 2 ^ u * 3 ^ h * (∏ q ∈ S, q)) : False := by
    apply small h t F S choice pos lo hi sp
    rw [← norm, pow_add]
    change F * 2 ^ (3 ^ h : ℕ).log2 * (∏ q ∈ S, (q + 1)) =
      2 ^ u * 2 ^ (3 ^ h : ℕ).log2 * 3 ^ h * (∏ q ∈ S, q)
    linear_combination 2 ^ (3 ^ h : ℕ).log2 * e
  have lf := fun ch => ex h u T (2 ^ T + 1) L ch norm (by positivity)
    (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp => pr p (lp hp)) left
  have rf := fun ch => ex (8 - h) (a - 12 - u) (a - T) G R ch compnorm gp gl gu
    (fun p hp => pr p (rp hp)) right
  have hzero (hz : h = 0) : False := by
    subst h
    have ll : (3 ^ 0 : ℕ).log2 = 0 := by decide
    rw [ll, Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp => (pr p (lp hp)).1.pos) left
    omega
  have height (hz : h = 8) : False := by
    subst h
    have l0 : (3 ^ (8 - 8) : ℕ).log2 = 0 := by decide
    rw [l0, Nat.add_zero] at compnorm
    simp only [Nat.sub_self, pow_zero, mul_one, compnorm] at right
    have ff : (2 ^ T + 1) * G = 2 ^ T * 2 ^ (a - T) + 1 := by
      rw [← pow_add, show T + (a - T) = a by omega]
      exact factor
    have composite : ¬ (T + 1).Prime := by
      intro hp
      have hm := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
      obtain ⟨k, hk⟩ := odd
      omega
    exact no_zero_complement (by omega) composite
      (Nat.pow_le_pow_right (by decide) (show T ≤ a - T by omega)) ff
      (fun p hp => ⟨(pr p (rp hp)).1, (pr p (rp hp)).2.1⟩) ⟨_, rfl⟩ right
  have hfour (hz : h = 4) : False := by
    subst h
    apply four T L odd large (fun p hp => pr p (lp hp))
    have ln : (3 ^ 4 : ℕ).log2 = 6 := by decide
    rw [ln] at norm
    have pw : (2 : ℕ) ^ T = 64 * 2 ^ u := by rw [← norm, pow_add]; norm_num; ring
    rw [pw] at left ⊢
    norm_num only [show (3 : ℕ) ^ 4 = 81 by decide] at left
    linear_combination 64 * left
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact h3 rfl
  · exact hfour rfl
  · exact h5 rfl
  · exact rf (by decide)
  · exact rf (by decide)
  · exact height rfl

end ElevenComponents

namespace ElevenComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) :
    let a := padicValNat 2 n
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
      (2 ^ a + 1) * 4096 * (∏ p ∈ P, (p + 1)) =
        2 ^ a * 6561 * (∏ p ∈ P, p) := by
  classical
  dsimp only
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬ 2 ≤ n.factorization r := fun g =>
      r3 ((kernel r).mp ⟨p, r2, (p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p := 3) (n := n) (by omega), nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hp, E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [eleven] at E
  change (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ Q, (p + 1)) =
    2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ Q, p at E
  obtain ⟨S1, _, _, _, _, _, S7, _⟩ := facts hp (prime_dvd_three_pow (e := 11)) E
  have p67 : 67 ∈ Q := S7 67 (by norm_num) (by decide) (by decide) (by norm_num)
  have p661 : 661 ∈ Q := S7 661 (by norm_num) (by decide) (by decide) (by norm_num)
  have p17 : 17 ∈ Q := S1 17 (by norm_num) (by decide) (by decide) 67 p67 (by norm_num)
  have p331 : 331 ∈ Q := S1 331 (by norm_num) (by decide) (by decide) 661 p661 (by norm_num)
  have p83 : 83 ∈ Q := S1 83 (by norm_num) (by decide) (by decide) 331 p331 (by norm_num)
  have p7 : 7 ∈ Q := S1 7 (by norm_num) (by decide) (by decide) 83 p83 (by norm_num)
  let I : Finset ℕ := {7, 17, 67, 83, 331, 661}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I, insert_subset_iff, p7, p17, p67, p83, p331, p661]
  have balance : (2 ^ a + 1) * 4096 * (∏ q ∈ P, (q + 1)) =
      2 ^ a * 6561 * ∏ q ∈ P, q := by
    rw [← prod_sdiff (f := fun p : ℕ => p + 1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at E
    change (2 ^ a + 1) * (1 + 3 ^ 11) *
      ((∏ q ∈ P, (q + 1)) * (∏ q ∈ I, (q + 1))) =
      2 ^ (a + 1) * 3 ^ 11 * ((∏ q ∈ P, q) * (∏ q ∈ I, q)) at E
    have va : (∏ q ∈ I, (q + 1)) = 180778493952 := by decide +kernel
    have vb : (∏ q ∈ I, q) = 144786913369 := by decide +kernel
    rw [va, vb, pow_succ (2 : ℕ) a] at E
    norm_num at E
    nlinarith only [E]
  refine ⟨P, ?_, balance⟩
  intro p h
  obtain ⟨hQ, hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p ≠ 3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1, by omega, hI⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem small_divisor_bound
    (small : ∀ (h m F : ℕ) (P : Finset ℕ), h = 1 ∨ h = 2 → 0 < F →
      (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F →
      (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      F * 2 ^ (3 ^ h).log2 * (∏ p ∈ P, (p + 1)) =
        2 ^ m * 3 ^ h * (∏ p ∈ P, p) → False)
    (four : ∀ (T : ℕ) (P : Finset ℕ), Odd T → 100 ≤ T →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      (2 ^ T + 1) * 64 * (∏ p ∈ P, (p + 1)) =
        2 ^ T * 81 * (∏ p ∈ P, p) → False)
    {n d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) (odd : padicValNat 2 n % 2 = 1)
    (dlo : 3 ≤ d) (dhi : d ≤ 13) (div : d ∣ padicValNat 2 n) :
    padicValNat 2 n ≤ 10000 := by
  let a := padicValNat 2 n
  change a ≤ 10000
  by_contra! big
  change a % 2 = 1 at odd
  change d ∣ a at div
  obtain ⟨T, fact⟩ := div
  have tod : Odd T := (Nat.odd_iff.mpr odd).of_dvd_nat (by
    rw [fact]
    exact dvd_mul_left T d)
  have dod : Odd d := (Nat.odd_iff.mpr odd).of_dvd_nat (by
    rw [fact]
    exact dvd_mul_right d T)
  have large : 100 ≤ T := by
    by_contra! bad
    have bound := Nat.mul_le_mul dhi (show T ≤ 99 by omega)
    omega
  have long : 3 * T ≤ a := by rw [fact]; exact Nat.mul_le_mul_right T dlo
  obtain ⟨P, pr, balance⟩ := stripped perfect kernel eleven
  change (2 ^ a + 1) * 4096 * (∏ p ∈ P, (p + 1)) =
    2 ^ a * 6561 * (∏ p ∈ P, p) at balance
  have raw : (2 ^ a + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p) := by
    have pw : (2 : ℕ) ^ a = 4096 * 2 ^ (a - 12) := by
      calc 2 ^ a = 2 ^ (12 + (a - 12)) := by congr 1; omega
           _ = 4096 * 2 ^ (a - 12) := by rw [pow_add]; norm_num
    rw [pw] at balance ⊢
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4096)
    linear_combination balance
  have fdiv : 2 ^ T + 1 ∣ 2 ^ a + 1 := by
    have hh := dod.nat_add_dvd_pow_add_pow (2 ^ T) 1
    simpa only [one_pow, ← pow_mul, mul_comm T d, ← fact] using hh
  obtain ⟨G, gf⟩ := fdiv
  exact source_split_excluded small four large long tod pr gf.symm raw

end ElevenComponents
/- END ElevenComponentsNormalizationUnchecked.lean -/

/- BEGIN ElevenSmallComponentsCombinedUnchecked.lean -/
/-! Tiny interval forest cores. Adapted from the accepted @adammcarter forest
bounds and @aroth01/@gregplumbly finite ledger checker. Every lower/upper
interval inequality is an explicit hypothesis. No local Lean compilation. -/
namespace Erdos1052ElevenSmallComponents.One

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 2).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 2 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide ((2 ^ 100 + 1) * 3 * X.prod < 2 ^ 100 * 2 * succProd X)

/- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 2 == 0 then 0 else 1

/- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 2) * 2 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 ^ 100 * 3 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hi : 2 ^ 100 * 2 * ∏ p ∈ P, (p + 1) ≤ (2 ^ 100 + 1) * 3 * ∏ p ∈ P, p
  lo : (2 : ℚ) ^ 100 * 3 ≤ ((2 : ℚ) ^ 100 + 2) * 2 * ∏ p ∈ P, (1 + 1 / (p : ℚ))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 2 ∣ ∏ p ∈ P, (p + 1)

/- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 2 ∣ 3 ^ a * s) : 3 ^ 2 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 2 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 2 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 2 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 3. The two contradictions.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_pos fun p _ => Nat.succ_pos p
  have hupper := C.hi
  rw [← h1, ← h2] at hupper
  have hstrict := Nat.mul_lt_mul_of_pos_left hchk hpos
  have hle := Nat.mul_le_mul_left ((2 ^ 100 + 1) * 3 * X.prod) hQ
  nlinarith only [hupper, hstrict, hle]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 100 + 2) * 2 * S * (N + 1) ^ (E + 1) <
      2 ^ 100 * 3 * Pi * (N - 1) ^ E * (N - 3)) :
    ((2 : ℚ) ^ 100 + 2) * 2 * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < (2 : ℚ) ^ 100 * 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : ((2 : ℚ) ^ 100 + 2) * 2 * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 100 + 2) * 2 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp [hk.ne', hPiq.ne', hk2.ne'] <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith only [hq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 2 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lo
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hchain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hQle hSq)
    (show (0 : ℚ) ≤ ((2 : ℚ) ^ 100 + 2) * 2 by positivity)
  nlinarith only [hbal, hchain, hfin]

end Erdos1052ElevenSmallComponents.One


namespace Erdos1052ElevenSmallComponents.One

inductive Cert where
  | u
  | l
  | w : ℕ → Cert → Cert
  | b : Cert → Cert → Cert
open Cert
def check (F : List ℕ) : Cert → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w NN child, X, Y, N => winOk X Y F N NN && check F child X Y NN
  | b left right, X, Y, N => decide (N ∉ X) &&
      check F left (N :: X) Y N && check F right X (N :: Y) N
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ) :
    ∀ (cert : Cert) (X Y : List ℕ) (N : ℕ), check F cert X Y N = true → St P X Y N → False
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w NN child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F child X Y NN h.2 (extend C hs h.1)
  | b left right, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F left (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F right X (N :: Y) N h.2 (excl hs hy)

def factors : List ℕ := [3,11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def certificate : Cert := (w 5 (b (w 9 (w 17 (w 19 (b (w 31 (b (w 37 (b (w 61 (b (w 73 (b (w 127 l) (w 127 l))) (w 73 l))) (w 61 l))) (w 37 l))) (w 31 l))))) (w 9 (w 11 (b (w 21 l) (w 21 l))))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem certificate_checked : check factors certificate [] [3,7,17,67,83,331,661] 3 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excluded {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hY : ∀ y ∈ ([3,7,17,67,83,331,661] : List ℕ), y ∉ P) : False := by
  apply sound C factors certificate [] [3,7,17,67,83,331,661] 3 certificate_checked
  refine ⟨by simp, by simp, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052ElevenSmallComponents.One

/-! Tiny interval forest cores. Adapted from the accepted @adammcarter forest
bounds and @aroth01/@gregplumbly finite ledger checker. Every lower/upper
interval inequality is an explicit hypothesis. No local Lean compilation. -/
namespace Erdos1052ElevenSmallComponents.Two

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 3).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 3 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide ((2 ^ 100 + 1) * 9 * X.prod < 2 ^ 100 * 8 * succProd X)

/- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 3 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 3 == 0 then 1 else 2

/- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 2) * 8 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 ^ 100 * 9 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hi : 2 ^ 100 * 8 * ∏ p ∈ P, (p + 1) ≤ (2 ^ 100 + 1) * 9 * ∏ p ∈ P, p
  lo : (2 : ℚ) ^ 100 * 9 ≤ ((2 : ℚ) ^ 100 + 2) * 8 * ∏ p ∈ P, (1 + 1 / (p : ℚ))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 3 ∣ ∏ p ∈ P, (p + 1)

/- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 3 ∣ 3 ^ a * s) : 3 ^ 3 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 3 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 3. The two contradictions.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_pos fun p _ => Nat.succ_pos p
  have hupper := C.hi
  rw [← h1, ← h2] at hupper
  have hstrict := Nat.mul_lt_mul_of_pos_left hchk hpos
  have hle := Nat.mul_le_mul_left ((2 ^ 100 + 1) * 9 * X.prod) hQ
  nlinarith only [hupper, hstrict, hle]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 100 + 2) * 8 * S * (N + 1) ^ (E + 1) <
      2 ^ 100 * 9 * Pi * (N - 1) ^ E * (N - 3)) :
    ((2 : ℚ) ^ 100 + 2) * 8 * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < (2 : ℚ) ^ 100 * 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : ((2 : ℚ) ^ 100 + 2) * 8 * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 100 + 2) * 8 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp [hk.ne', hPiq.ne', hk2.ne'] <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith only [hq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 3 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lo
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hchain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hQle hSq)
    (show (0 : ℚ) ≤ ((2 : ℚ) ^ 100 + 2) * 8 by positivity)
  nlinarith only [hbal, hchain, hfin]

end Erdos1052ElevenSmallComponents.Two


namespace Erdos1052ElevenSmallComponents.Two

inductive Cert where
  | u
  | l
  | w : ℕ → Cert → Cert
  | b : Cert → Cert → Cert
open Cert
def check (F : List ℕ) : Cert → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w NN child, X, Y, N => winOk X Y F N NN && check F child X Y NN
  | b left right, X, Y, N => decide (N ∉ X) &&
      check F left (N :: X) Y N && check F right X (N :: Y) N
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ) :
    ∀ (cert : Cert) (X Y : List ℕ) (N : ℕ), check F cert X Y N = true → St P X Y N → False
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w NN child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F child X Y NN h.2 (extend C hs h.1)
  | b left right, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F left (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F right X (N :: Y) N h.2 (excl hs hy)

def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,47,53,83,97,107,167,173,181,419,1361]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def certificate : Cert := (w 5 (b u (w 9 (w 11 (b (w 21 (w 23 (b u (w 31 (b u (w 43 (b (w 47 (b u (w 93 (w 127 (b u (w 191 (b (w 381 (w 761 (w 1521 (w 3041 (w 5503 l))))) (w 257 (b (w 513 (w 1025 (w 2049 l))) (w 383 (b (w 765 (w 1529 (w 1531 (b (w 3061 l) (w 3061 l))))) (w 765 (w 1031 l))))))))))))) (w 47 (b (w 93 (w 127 (b (w 253 (w 505 (w 751 (b (w 1501 (w 3001 (w 6001 (w 6007 (b (w 8191 (b (w 16381 (b (w 32761 (w 65521 l)) (w 32761 (w 65521 l)))) (w 16381 (w 32761 l)))) (w 8191 (b (w 16381 (b (w 32761 (w 65521 l)) (w 32761 l))) (w 16381 (w 32761 l))))))))) (w 1033 (b (w 2065 (w 4129 (w 8191 (b (w 8263 (b (w 16381 l) (w 16381 l))) (w 8263 (b (w 16525 l) (w 16525 l))))))) (w 2065 (w 4129 (w 8191 l))))))))) (w 253 (w 505 (w 751 (b (w 1501 l) (w 1033 l)))))))) (w 93 (w 127 (b (w 131 (b (w 261 (w 521 (w 523 l))) (w 191 (b (w 381 (w 761 l)) (w 263 (b (w 525 l) (w 383 (b (w 765 l) (w 761 l))))))))) (w 131 (b (w 261 l) (w 191 (b (w 381 l) (w 263 l))))))))))))))))) (w 21 (w 23 (b (w 31 (b (w 47 (b (w 61 (b (w 121 (w 127 (b u (w 253 (w 367 (b (w 487 (b (w 733 (b (w 751 (b u (w 1501 (w 3001 (w 6001 (w 8191 (b u (w 15583 (b u (w 31165 (w 62329 (w 124657 (w 131071 (b (w 137803 (b (w 275605 (w 524287 (b (w 1048573 (b (w 2097145 l) (w 2097145 l))) (w 1048573 l)))) (w 275605 (w 524287 (b (w 713941 (b (w 770047 (b (w 1048573 l) (w 1048573 l))) (w 770047 (b (w 1048573 l) (w 1048573 l))))) (w 713941 l)))))) (w 137803 (b (w 275605 (w 524287 l)) (w 275605 (w 524287 l)))))))))))))))))) (w 751 (b (w 1501 (w 3001 (w 6001 (w 6007 (b u (w 8191 (b u (w 11743 (b u (w 15583 (b u (w 31165 (w 62329 (w 124657 (w 131071 (b (w 262141 l) (w 262141 l))))))))))))))))) (w 1501 (w 3001 (w 6001 (w 8191 l)))))))) (w 733 (b (w 751 (b (w 1501 (w 1951 (b (w 3901 (w 6007 (b (w 8191 (b u (w 15607 (b (w 31213 (w 62425 (w 124849 (w 131071 (b u (w 262141 (w 499423 (b (w 524287 (b u (w 1048573 (w 2097145 (w 4194289 (w 8388577 (w 8806261 (b (w 17612521 l) (w 17612521 l))))))))) (w 524287 (b (w 1048573 (b u (w 2097145 (w 4194289 (w 8388577 (w 8806261 (b (w 16777183 l) (w 16777183 l)))))))) (w 1048573 (w 2097145 (w 4194289 l))))))))))))) (w 31213 (w 62425 (w 124849 (w 131071 (b (w 249727 l) (w 249727 l)))))))))) (w 8191 (b (w 15607 (b (w 16381 (b u (w 32761 (w 65521 (w 131041 (w 131071 (b (w 262111 (b (w 499423 l) (w 499423 l))) (w 262111 l)))))))) (w 16381 (b (w 32761 (w 65521 (w 131041 (w 131071 (b (w 249727 (b (w 499453 l) (w 499453 l))) (w 249727 l)))))) (w 32761 (w 65521 (w 131041 l))))))) (w 15607 (b (w 31213 (w 62425 l)) (w 31213 (w 62425 l))))))))) (w 3901 (w 6007 (b (w 8191 (b (w 16381 (b (w 31231 l) (w 31231 l))) (w 16381 (w 31231 l)))) (w 8191 (b (w 16381 (b (w 31231 l) (w 31231 l))) (w 16381 l))))))))) (w 1501 (w 1951 (b (w 3901 (w 7801 l)) (w 3901 (w 7801 l))))))) (w 751 (b (w 1501 (w 1951 (b (w 3901 (w 6007 (b (w 8191 l) (w 8191 l)))) (w 3901 (w 6007 l))))) (w 1501 (w 1951 (b (w 3901 l) (w 3901 l)))))))))) (w 487 (b (w 751 (b (w 1471 (b (w 2941 (w 5881 l)) (w 2941 (w 5881 l)))) (w 1471 (b (w 2941 l) (w 2161 (b (w 4321 l) (w 4321 l))))))) (w 751 (b (w 1471 (b (w 1951 (b (w 3901 l) (w 3901 l))) (w 1951 (b (w 3901 l) (w 3901 l))))) (w 1471 (b (w 1951 l) (w 1951 l))))))))))))) (w 121 (w 127 (b (w 253 (w 367 (b (w 733 (b (w 751 (b (w 991 (b (w 1981 l) (w 1981 l))) (w 991 (b (w 1981 l) (w 1981 l))))) (w 751 (b (w 991 (b (w 1981 l) (w 1981 l))) (w 991 (b (w 1981 l) (w 1981 l))))))) (w 733 (w 751 (b (w 991 l) (w 991 l))))))) (w 253 (w 367 (b (w 733 l) (w 733 l))))))))) (w 61 (b (w 121 (w 127 (b (w 137 (b (w 273 (w 487 (b (w 547 (b (w 1093 (b (w 2185 l) (w 2185 l))) (w 1093 l))) (w 547 (b (w 1093 l) (w 1093 l)))))) (w 191 (b (w 367 (b (w 487 (b (w 733 (b (w 1465 (w 2929 l)) (w 1465 l))) (w 733 (b (w 1465 l) (w 1465 l))))) (w 487 (b (w 973 (w 1471 l)) (w 973 l))))) (w 367 (b (w 383 (b (w 487 (b (w 733 (b (w 1465 l) (w 1465 l))) (w 733 (b (w 1465 l) (w 1465 l))))) (w 487 (b (w 733 (b (w 761 (b (w 1521 l) (w 1521 l))) (w 761 (b l (w 1521 l))))) (w 733 l))))) (w 383 (b (w 487 (b (w 973 l) (w 973 l))) (w 487 (b (w 761 l) (w 761 l))))))))))) (w 137 (b (w 273 (w 487 l)) (w 191 (b (w 367 (b (w 487 (b (w 733 l) (w 733 l))) (w 487 l))) (w 367 (b (w 383 (b (w 487 l) (w 487 l))) (w 383 l)))))))))) (w 121 (w 127 (b (w 137 (b (w 273 (w 545 l)) (w 191 (b (w 367 (b (w 733 l) (w 733 l))) (w 367 l))))) (w 137 (b (w 273 l) (w 191 (b (w 367 l) (w 367 l)))))))))))) (w 47 (b (w 93 (w 127 (b (w 253 l) (w 253 l)))) (w 93 (w 127 l)))))) (w 31 (b (w 47 (b (w 61 (b (w 121 (w 127 (b (w 191 (b (w 381 l) (w 281 (b l (w 383 l))))) (w 191 (b (w 381 l) (w 281 l)))))) (w 121 (w 127 (b (w 191 (b (w 381 l) (w 281 l))) (w 191 l)))))) (w 61 (b (w 71 (b (w 127 (b (w 253 l) (w 253 l))) (w 127 (b (w 191 (b (w 381 l) (w 381 l))) (w 191 l))))) (w 71 (b (w 127 l) (w 127 l))))))) (w 47 (b (w 93 l) (w 71 l)))))))))))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem certificate_checked : check factors certificate [] [3,7,17,67,83,331,661] 3 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excluded {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hY : ∀ y ∈ ([3,7,17,67,83,331,661] : List ℕ), y ∉ P) : False := by
  apply sound C factors certificate [] [3,7,17,67,83,331,661] 3 certificate_checked
  refine ⟨by simp, by simp, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052ElevenSmallComponents.Two

namespace Erdos1052ElevenSmallComponents
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem component_facts {m F D b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : F * D * ∏ p ∈ P, (p + 1) = 2 ^ m * 3 ^ b * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P,
      c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ (b + 1) ∣ ∏ p ∈ P, (p + 1)) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ m * 3 ^ b → c ∈ ({2,3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have he : c = 2 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h2)
      simp [he]
    · have he : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h3)
      simp [he]
  have E0 : (2 ^ 0 + 1) * (F * D) * ∏ p ∈ P, (p + 1) =
      2 ^ (0 + 1) * (2 ^ m * 3 ^ b) * ∏ p ∈ P, p := by
    norm_num
    nlinarith only [E]
  obtain ⟨s1, -, s3, -, -, s6, -, -⟩ := facts hP hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact s1 c hc hc2 (by simp [hc2,hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact s3 c hc hc2 (by simp [hc2,hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact s6 c hc hc2 (by simp [hc2,hc3]) p hp
  · intro hd
    have hh : 3 ^ (b + 1) ∣ F * D * ∏ p ∈ P, (p + 1) := hd.mul_left (F * D)
    rw [E, pow_succ] at hh
    have h3rhs : 3 ∣ 2 ^ m * ∏ p ∈ P, p := by
      have hh' : 3 ^ b * 3 ∣ 3 ^ b * (2 ^ m * ∏ p ∈ P, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3 : ℕ) ^ b)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h2 | hprod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
      omega
    · obtain ⟨p,hp,h3p⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp hprod
      have he : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp h3p
      subst p
      exact h3 hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem interval_bounds {m F num den : ℕ} {P : Finset ℕ}
    (hF : 0 < F) (hP : ∀ p ∈ P, 0 < p)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (E : F * den * ∏ p ∈ P, (p + 1) = 2 ^ m * num * ∏ p ∈ P, p) :
    (2 ^ 100 * den * ∏ p ∈ P, (p + 1) ≤ (2 ^ 100 + 1) * num * ∏ p ∈ P, p) ∧
    ((2 : ℚ) ^ 100 * num ≤ ((2 : ℚ) ^ 100 + 2) * den *
      ∏ p ∈ P, (1 + 1 / (p : ℚ))) := by
  have hloN : 2 ^ 100 * 2 ^ m ≤ (2 ^ 100 + 1) * F := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    nlinarith only [hlo]
  have hhiN : 2 ^ 100 * F ≤ (2 ^ 100 + 2) * 2 ^ m := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    nlinarith only [hhi]
  have hu : 2 ^ 100 * den * ∏ p ∈ P, (p + 1) ≤
      (2 ^ 100 + 1) * num * ∏ p ∈ P, p := by
    have hh := Nat.mul_le_mul_right (num * ∏ p ∈ P, p) hloN
    have hmul : F * (2 ^ 100 * den * ∏ p ∈ P, (p + 1)) ≤
        F * ((2 ^ 100 + 1) * num * ∏ p ∈ P, p) := by
      nlinarith only [hh,E]
    exact Nat.le_of_mul_le_mul_left hmul hF
  have hl : 2 ^ 100 * num * ∏ p ∈ P, p ≤
      (2 ^ 100 + 2) * den * ∏ p ∈ P, (p + 1) := by
    have hh := Nat.mul_le_mul_right (den * ∏ p ∈ P, (p + 1)) hhiN
    have hmul : 2 ^ m * (2 ^ 100 * num * ∏ p ∈ P, p) ≤
        2 ^ m * ((2 ^ 100 + 2) * den * ∏ p ∈ P, (p + 1)) := by
      nlinarith only [hh,E]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  refine ⟨hu, ?_⟩
  have hPi : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  have hratio : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : (0 : ℚ) < p := by exact_mod_cast hP p hp
    field_simp [hpos.ne']
  have hc : (2 : ℚ) ^ 100 * num * (∏ p ∈ P, (p : ℚ)) ≤
      ((2 : ℚ) ^ 100 + 2) * den * ∏ p ∈ P, ((p : ℚ) + 1) := by
    have hc := (Nat.cast_le (α := ℚ)).mpr hl
    push_cast at hc
    norm_num at hc ⊢
    exact hc
  rw [hratio, ← mul_div_assoc, le_div_iff₀ hPi]
  exact hc

end Erdos1052ElevenSmallComponents


namespace Erdos1052ElevenSmallComponents
open scoped BigOperators


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_excluded {m F : ℕ} {P : Finset ℕ}
    (hF : 0 < F)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hY : ∀ y ∈ ([7,17,67,83,331,661] : List ℕ), y ∉ P)
    (E : F * 2 * ∏ p ∈ P, (p + 1) = 2 ^ m * 3 * ∏ p ∈ P, p) : False := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by intro hp; have := (hP 3 hp).2; omega
  obtain ⟨s1,s3,s6,led⟩ := component_facts (b := 1) hP' h3
    (by simpa only [show (3 : ℕ) ^ 1 = 3 by norm_num] using E)
  obtain ⟨hi,lo⟩ := interval_bounds hF (fun p hp => (hP p hp).1.pos) hlo hhi E
  apply One.excluded (m := m) ⟨hP',hi,lo,s1,s3,s6,led⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h3
  · exact hY y hy


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem two_excluded {m F : ℕ} {P : Finset ℕ}
    (hF : 0 < F)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hY : ∀ y ∈ ([7,17,67,83,331,661] : List ℕ), y ∉ P)
    (E : F * 8 * ∏ p ∈ P, (p + 1) = 2 ^ m * 9 * ∏ p ∈ P, p) : False := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by intro hp; have := (hP 3 hp).2; omega
  obtain ⟨s1,s3,s6,led⟩ := component_facts (b := 2) hP' h3
    (by simpa only [show (3 : ℕ) ^ 2 = 9 by norm_num] using E)
  obtain ⟨hi,lo⟩ := interval_bounds hF (fun p hp => (hP p hp).1.pos) hlo hhi E
  apply Two.excluded (m := m) ⟨hP',hi,lo,s1,s3,s6,led⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h3
  · exact hY y hy

end Erdos1052ElevenSmallComponents
/- END ElevenSmallComponentsCombinedUnchecked.lean -/

/- BEGIN ElevenSmallCasesAdapterUnchecked.leanpart -/
namespace Erdos1052ElevenSmallComponents
open scoped BigOperators

/- The exact small-component interface used by the source partition argument. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem small_excluded (h m F : ℕ) (P : Finset ℕ) (hh : h = 1 ∨ h = 2)
    (hF : 0 < F)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧
      p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : F * 2 ^ (3 ^ h).log2 * (∏ p ∈ P, (p + 1)) =
      2 ^ m * 3 ^ h * (∏ p ∈ P, p)) : False := by
  have hP : ∀ p ∈ P, p.Prime ∧ 3 < p := fun p hp =>
    ⟨(pr p hp).1, (pr p hp).2.1⟩
  have hY : ∀ y ∈ ([7,17,67,83,331,661] : List ℕ), y ∉ P := by
    intro y hy hp
    apply (pr y hp).2.2
    simpa only [List.mem_cons, List.mem_nil_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton] using hy
  rcases hh with rfl | rfl
  · have hc : 2 ^ (3 ^ 1).log2 = (2 : ℕ) := by decide +kernel
    rw [hc] at E
    simp only [pow_one] at E
    exact one_excluded hF hlo hhi hP hY E
  · have hc : 2 ^ (3 ^ 2).log2 = (8 : ℕ) := by decide +kernel
    rw [hc, show (3 : ℕ) ^ 2 = 9 by norm_num] at E
    exact two_excluded hF hlo hhi hP hY E

end Erdos1052ElevenSmallComponents
/- END ElevenSmallCasesAdapterUnchecked.leanpart -/

/- BEGIN ElevenFourComponentCachedMicroUnchecked.lean -/
/-!
Exact odd binary-source component with total 3-charge four. Its mandatory seed
factor 3 leaves successor ledger three. The source exponent is at least 100.
The checker and soundness adapt @gregplumbly #41247, @aroth01 and
@adammcarter's merged path/tail bounds; the component strategy follows
@drdedge #47497. All numerical acceptance requires an exact proper divisor
or rational inequality; GitHub Lean checking remains required.
-/

namespace Erdos1052ElevenFourComponentCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/- Untrusted numerical hints; every accepted hint is checked as a proper divisor.
Bucket acceleration follows @ryansolves #43638. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factorHint (k : ℕ) : ℕ :=
  (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 273769818025806777389 else 113989413897348089) else (if k < 3 then 221776666182983762962079683 else 2311267902471410597)) else (if k < 6 then (if k < 5 then 48492431711867 else 3523782936383) else (if k < 7 then 2143621527782869224548532778638565081 else 567537293586985579))) else (if k < 12 then (if k < 10 then (if k < 9 then 4353575317631969 else 460524779156299) else (if k < 11 then 10732274267 else 19858639823737)) else (if k < 14 then (if k < 13 then 213084443 else 60644450773065260495251) else (if k < 15 then 12213243139 else 5078702690227309)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 375159221723 else 723949466353616156797) else (if k < 19 then 4576784241606470774023 else 1619359239634200572651)) else (if k < 22 then (if k < 21 then 46183560777499153491144137229544147672639181 else 715279792909661837) else (if k < 23 then 324620021642476929311899021 else 14038773426448441816717))) else (if k < 28 then (if k < 26 then (if k < 25 then 13494366361008793 else 26912710591) else (if k < 27 then 20047550237 else 3549772781680301)) else (if k < 30 then (if k < 29 then 114703253255858264569 else 7136206634139869) else (if k < 31 then 158118326301991 else 1380181944615617))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 267862325194327127407 else 97021160410760271257) else (if k < 35 then 26516572511 else 187643052562969)) else (if k < 38 then (if k < 37 then 32378601144096380311697 else 2300484826394398423) else (if k < 39 then 187737095117 else 33504495054950669))) else (if k < 44 then (if k < 42 then (if k < 41 then 300733946227 else 286924648341326281) else (if k < 43 then 794909770191999627793799149 else 870102290114629)) else (if k < 46 then (if k < 45 then 1172425859 else 7122303852916989659) else (if k < 47 then 750168256287361493756674279 else 52831970741)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 2239159373857513003 else 218310665172705106469611) else (if k < 51 then 7073443 else 164846605523576224261)) else (if k < 54 then (if k < 53 then 60931 else 4853205071) else (if k < 55 then 143887085605241 else 44786992428687424487))) else (if k < 60 then (if k < 58 then (if k < 57 then 457909622963247169 else 3265874042232659) else (if k < 59 then 289946003948887 else 4993670081007339482293)) else (if k < 62 then (if k < 61 then 7775382347425147599001 else 379208535204402552207561835261) else (if k < 63 then 2078638133 else 17757999292319)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 218693047957736697389 else 52233933441357867166153043) else (if k < 67 then 53042776127 else 1767781261185258871081)) else (if k < 70 then (if k < 69 then 1919165228803537 else 293436394210201099) else (if k < 71 then 326765179566098905026837928673 else 16185649909))) else (if k < 76 then (if k < 74 then (if k < 73 then 1157909818429963 else 1855893096024239423281) else (if k < 75 then 103868074323233 else 8018127451441362893)) else (if k < 78 then (if k < 77 then 3473058241 else 26606695159) else (if k < 79 then 103863864193508633383 else 965819723)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 150361656240653 else 587344405459191646981) else (if k < 83 then 271014014610200741 else 4635054715901635360111770084323088245716015039)) else (if k < 86 then (if k < 85 then 285894266187448206869834931021988547917 else 82272599585891) else (if k < 87 then 3008224883947353593 else 369283169097493332058131498523))) else (if k < 92 then (if k < 90 then (if k < 89 then 5524671825082511311067 else 4983175224281082293167444339) else (if k < 91 then 1615380420738865321619 else 1098456930864071207)) else (if k < 94 then (if k < 93 then 1439850761 else 401424039206539063) else (if k < 95 then 1249273388824273537180039121060237 else 44060154916022166643183759))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 28532913366217 else 13387070508617) else (if k < 99 then 13026485779757243181125803887161197 else 231299981225097499)) else (if k < 102 then (if k < 101 then 6757954783537867427437439 else 198714371713) else (if k < 103 then 4032272976017 else 7893610816717113499))) else (if k < 108 then (if k < 106 then (if k < 105 then 4776274843969324027517967067 else 1153357664490889) else (if k < 107 then 7047576610229563847958233 else 3964811754615628631)) else (if k < 110 then (if k < 109 then 236347350174894673 else 603353318857354021712331753853) else (if k < 111 then 188609574913573 else 4764902098849288721)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 4667450359 else 2556172637323891157) else (if k < 115 then 32173046737 else 1892742203)) else (if k < 118 then (if k < 117 then 886167701931941 else 1779430595602107877) else (if k < 119 then 1026578769025540133 else 135397352384437))) else (if k < 124 then (if k < 122 then (if k < 121 then 2262584460037839486263 else 293211371377124609123) else (if k < 123 then 14356568820940922237609233 else 79394921296496663)) else (if k < 126 then (if k < 125 then 84644491842229603141 else 46276604240469516518073382507) else (if k < 127 then 2791855635815865405687888365233999 else 12341573796339783281))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 154334217479 else 7663286694947656142378822263440352803727) else (if k < 131 then 822859803623 else 3737974437125484080560607)) else (if k < 134 then (if k < 133 then 64685082114174609559043 else 90300533332589462171278921) else (if k < 135 then 13440970541141 else 39635639688636688227570611))) else (if k < 140 then (if k < 138 then (if k < 137 then 617299434037163773776328373019991 else 202465191782952241) else (if k < 139 then 235463080283886099359 else 112956455047189)) else (if k < 142 then (if k < 141 then 184407612526196261026299117409 else 1639704403204109) else (if k < 143 then 950641994819 else 10798865668981)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 868620206622599529153180767395039 else 1011179354779) else (if k < 147 then 10706864899482982948014869 else 572925068960189)) else (if k < 150 then (if k < 149 then 1300218129590141419894093 else 5181912174967) else (if k < 151 then 604747399901064871 else 273640673821337537))) else (if k < 156 then (if k < 154 then (if k < 153 then 965718541 else 5543911536890467203558833837) else (if k < 155 then 2840438369797929675759413 else 1435600035352849607698338935911)) else (if k < 158 then (if k < 157 then 9508931260372254921463328867 else 303822398832502926563) else (if k < 159 then 478207974671070677891 else 112411714754067968818510789))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 403474323446922818233 else 1024085616796957) else (if k < 163 then 2014930297523 else 4176678077)) else (if k < 166 then (if k < 165 then 109445430767027641 else 58226578847987) else (if k < 167 then 2897084470689363079411 else 1465552231))) else (if k < 172 then (if k < 170 then (if k < 169 then 247446025139863 else 18799841688342182897) else (if k < 171 then 4163691964519569383 else 482321082344952104744740627)) else (if k < 174 then (if k < 173 then 7615260059962812023 else 632424458868965983) else (if k < 175 then 26210237244763 else 6337489049128949323183)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 1885559940636229 else 1420938147623479233369930023) else (if k < 179 then 10227851127084767 else 61578160932431)) else (if k < 182 then (if k < 181 then 44527210899467584300918760423899 else 16861557930645192405345991) else (if k < 183 then 3601050109137615629 else 5287435471797543924495779))) else (if k < 188 then (if k < 186 then (if k < 185 then 568394864925220277098306321 else 78360965622982788463044305954833) else (if k < 187 then 5455676521712649633727469 else 5618859891554497807140711647)) else (if k < 190 then (if k < 189 then 12558563 else 23248546181098612723828028050563057853) else (if k < 191 then 228211402861 else 15541966034023)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 88484428483538976307656393587026453 else 864231547157) else (if k < 195 then 408202327 else 6981001570631)) else (if k < 198 then (if k < 197 then 2234949821507693719 else 553684303325902951350623573995919) else (if k < 199 then 3805311497273 else 15260334215647068037633))) else (if k < 204 then (if k < 202 then (if k < 201 then 15837580023150103091995693 else 46913426848587069787) else (if k < 203 then 3041074103805051498041 else 8869933787)) else (if k < 206 then (if k < 205 then 19600601060500131699313 else 137883697526399) else (if k < 207 then 3184952350859782046673233 else 92328430488581169314861)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 159698492756423 else 18124383310063324151) else (if k < 211 then 363010232284271 else 889831223379527)) else (if k < 214 then (if k < 213 then 9786377577783169 else 8905156260909325663197875209) else (if k < 215 then 41577449848561 else 676453220483454089))) else (if k < 220 then (if k < 218 then (if k < 217 then 7090618661950109 else 743029441727478888012090687847864633179619) else (if k < 219 then 365072804653063793 else 15580302252557835991)) else (if k < 222 then (if k < 221 then 424660410692895773 else 20913095172263175345383909561) else (if k < 223 then 60774423853 else 27405772793201))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 421911457 else 20367207710093377848434291) else (if k < 227 then 229369375146970244141 else 23656992533842987)) else (if k < 230 then (if k < 229 then 24068652751 else 557904848062029671328311965626133) else (if k < 231 then 82383550514002701985879 else 2750807115032233813369))) else (if k < 236 then (if k < 234 then (if k < 233 then 597333378207328326421 else 1084751) else (if k < 235 then 14799913418695810807753 else 26139358109604750440085227)) else (if k < 238 then (if k < 237 then 8726266290643478023245227 else 34114832201281873327) else (if k < 239 then 125082704500073519668923251690321 else 119985726443)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 34725947442914849 else 14981) else (if k < 243 then 5788438513 else 16878404193987548231875921)) else (if k < 246 then (if k < 245 then 38687305943 else 1684349381) else (if k < 247 then 9493423317257 else 825735362904023))) else (if k < 252 then (if k < 250 then (if k < 249 then 71769132585293 else 636167206302032819788121) else (if k < 251 then 8668908173672478661639307 else 80923014164202353)) else (if k < 254 then (if k < 253 then 177330290738361872969 else 866224123380671) else (if k < 255 then 684827 else (if k < 256 then 1007350487 else 1)))))))))

def retryHint (v : ℕ) : ℕ :=
  (if v < 2231 then (if v < 319 then (if v < 187 then (if v == 143 then 13 else 1) else (if v < 253 then (if v == 187 then 11 else 1) else (if v == 253 then 11 else 1))) else (if v < 1219 then (if v < 703 then (if v == 319 then 11 else 1) else (if v == 703 then 19 else 1)) else (if v < 1261 then (if v == 1219 then 23 else 1) else (if v == 1261 then 13 else 1)))) else (if v < 5681 then (if v < 2431 then (if v == 2231 then 23 else 1) else (if v < 2941 then (if v == 2431 then 13 else 1) else (if v == 2941 then 17 else 1))) else (if v < 15067 then (if v < 12191 then (if v == 5681 then 13 else 1) else (if v == 12191 then 167 else 1)) else (if v < 727283 then (if v == 15067 then 13 else 1) else (if v == 727283 then 23 else 1)))))

def hintedDivisor (v : ℕ) : ℕ :=
  let g := Nat.gcd v (factorHint ((v / 2) % 257))
  if g == v then retryHint v else g

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 3).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let d := hintedDivisor v
     decide (1 < d) && decide (d < v) && v % d == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsmall
    obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := hsmall
    exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlarge
    exact ⟨hintedDivisor v, hlarge.1.1, hlarge.1.2, Nat.dvd_of_mod_eq_zero hlarge.2⟩

/- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 81 * X.prod ≤ 128 * succProd X)

/- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 4 == 0 then 2
  else 3

/- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 1) * 128 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 100 * 81 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 128 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 81 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 100 ≤ m

/- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 4 ∣ 3 ^ a * s) : 3 ^ 4 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 4 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 3. The two contradictions.

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 81 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 81 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 81 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 128 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 81 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 100 + 1) * 128 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 100 * 81 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 100 + 1) * 128 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 100 * 81 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 4 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) ≤ (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3, 5, 7]

/- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Cached state variant. The equality lemmas keep the established arithmetic soundness proof unchanged. Unchecked locally. -/

def cachedLedger (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * S) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * S) % 3 ^ 4 == 0 then 2 else 3

def cachedUpOk (S Pi : ℕ) : Bool :=
  decide (2 * 81 * Pi ≤ 128 * S)

def cachedLowOk (O : List ℕ) (S Pi N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 1) * 128 * S * (N + 1) ^ (O.length + cachedLedger S + 1) <
      2 * 2 ^ 100 * 81 * Pi * (N - 1) ^ (O.length + cachedLedger S) * (N - 3))

def cachedAdvance (O : List ℕ) (S : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ :=
  (subProdsLe N O).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

def cachedWinOk (O : List ℕ) (S : ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cachedUpOk_eq (X : List ℕ) : cachedUpOk (succProd X) X.prod = upOk X := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cachedLowOk_eq (X : List ℕ) (N : ℕ) :
    cachedLowOk (opens X) (succProd X) X.prod N = lowOk X N := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cachedAdvance_eq (X Y : List ℕ) (N : ℕ) :
    cachedAdvance (opens X) (succProd X) X Y N = advance X Y N := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cachedWinOk_eq (X Y F : List ℕ) (N N' : ℕ) :
    cachedWinOk (opens X) (succProd X) X Y F N N' = winOk X Y F N N' := rfl

def cachedChunkSearch (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, X, Y, N, O, S, Pi =>
      if (X, Y, N) ∈ holes then true
      else if cachedUpOk S Pi = true then true
      else if cachedLowOk O S Pi N = true then true
      else
        let N' := cachedAdvance O S X Y N
        if N < N' then cachedWinOk O S X Y factors N N' && cachedChunkSearch holes fuel X Y N' O S Pi
        else decide (N ∉ X) &&
          cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X)) ((N + 1) * S) (N * Pi) &&
          cachedChunkSearch holes fuel X (N :: Y) N O S Pi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cached_chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ),
      O = opens X → S = succProd X → Pi = X.prod →
      cachedChunkSearch holes fuel X Y N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by simp [cachedChunkSearch] at h
  | fuel + 1, X, Y, N, O, S, Pi, hO, hS, hPi, h, hs => by
      subst O
      subst S
      subst Pi
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      change (if (X, Y, N) ∈ holes then true
        else if upOk X = true then true
        else if lowOk X N = true then true
        else if N < advance X Y N then
          winOk X Y factors N (advance X Y N) &&
            cachedChunkSearch holes fuel X Y (advance X Y N) (opens X) (succProd X) X.prod
        else decide (N ∉ X) &&
          cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X))
            ((N + 1) * succProd X) (N * X.prod) &&
          cachedChunkSearch holes fuel X (N :: Y) N (opens X) (succProd X) X.prod) = true at h
      rw [if_neg hhole, if_neg hu, if_neg hl] at h
      by_cases hw : N < advance X Y N
      · rw [if_pos hw] at h
        simp only [Bool.and_eq_true] at h
        exact cached_chunk_sound C holes hh fuel X Y (advance X Y N) _ _ _ rfl rfl rfl
          h.2 (extend C hs h.1)
      · rw [if_neg hw] at h
        have hstep : (N ∉ X ∧
            cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X))
              ((N + 1) * succProd X) (N * X.prod) = true) ∧
            cachedChunkSearch holes fuel X (N :: Y) N (opens X) (succProd X) X.prod = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact cached_chunk_sound C holes hh fuel (N :: X) Y N _ _ _ rfl rfl rfl
            hstep.1.2 (incl hs hy hstep.1.1)
        · exact cached_chunk_sound C holes hh fuel X (N :: Y) N _ _ _ rfl rfl rfl
            hstep.2 (excl hs hy)


def cachedSearch (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  cachedChunkSearch holes fuel X Y N (opens X) (succProd X) X.prod

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cached_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False)
    (fuel : ℕ) (X Y : List ℕ) (N : ℕ) (h : cachedSearch holes fuel X Y N = true) :
    St P X Y N → False :=
  cached_chunk_sound C holes hh fuel X Y N _ _ _ rfl rfl rfl h

end Erdos1052ElevenFourComponentCertificate


/- Primitive and forced guards for the exact charge-four certificate.
The initial exclusion list is checked once per chunk. Every short skip
implies the canonical candidate guard, independently of trace ordering. -/
namespace Erdos1052ElevenFourFast
universe u
open Erdos1052ElevenFourComponentCertificate
  (Ctx St opens succProd subProdsLe candOk hasFactor factors cachedLedger
   cachedWinOk upOk lowOk up_kill low_kill extend incl excl)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def memL (q : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps => Nat.beq p q || memL q ps

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem memL_true (q : ℕ) : ∀ ps, memL q ps = true ↔ q ∈ ps
  | [] => by simp [memL]
  | p :: ps => by
      simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_true q ps]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def withNat {α : Sort u} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem withNat_eq {α : Sort u} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by
  cases n <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def base : List ℕ := [3,7,17,67,83,331,661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def baseOk (Y : List ℕ) : Bool := base.all (fun q => memL q Y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem baseOk_sound {Y : List ℕ} (h : baseOk Y = true) :
    ∀ q ∈ base, q ∈ Y := by
  intro q hq
  exact (memL_true q Y).mp (List.all_eq_true.mp h q hq)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def candidateOk (X Y F : List ℕ) (N N' q : ℕ) : Bool :=
  Nat.ble N' q ||
    (Nat.beq q N && (memL N X || memL N Y)) ||
    (Nat.ble N 661 && memL q base) || hasFactor F q

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem candidate_old {X Y F : List ℕ} {N N' q : ℕ}
    (hb : ∀ q ∈ base, q ∈ Y) (h : candidateOk X Y F N N' q = true) :
    candOk X Y F N' q = true := by
  simp only [candidateOk, Bool.or_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.beq_eq, memL_true] at h
  simp only [candOk, Bool.or_eq_true, decide_eq_true_eq]
  rcases h with ((hhi | ⟨he, hm⟩) | ⟨_, hbase⟩) | hf
  · exact Or.inl (Or.inl (Or.inl hhi))
  · subst q
    rcases hm with hx | hy
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inr (hb q hbase))
  · exact Or.inr hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def window (O : List ℕ) (S : ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Nat.blt N' (2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 4).all (fun j =>
      Nat.beq ((3 ^ j * S) % 3 ^ 4) 0 || Nat.blt N (3 ^ j * d) ||
        withNat (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)
          (candidateOk X Y F N N')))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem window_old {O : List ℕ} {S : ℕ} {X Y F : List ℕ} {N N' : ℕ}
    (hb : ∀ q ∈ base, q ∈ Y) (h : window O S X Y F N N' = true) :
    cachedWinOk O S X Y F N N' = true := by
  simp only [window, withNat_eq, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  simp only [cachedWinOk, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨h.1, ?_⟩
  intro d hd j hj
  rcases h.2 d hd j hj with (hled | hwide) | hc
  · exact Or.inl (Or.inl hled)
  · exact Or.inl (Or.inr hwide)
  · exact Or.inr (candidate_old hb hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def advance (O : List ℕ) (S : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ :=
  (subProdsLe N O).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if Nat.beq ((3 ^ j * S) % 3 ^ 4) 0 || Nat.blt N (3 ^ j * d) then b
      else withNat (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)
        (fun q => if candidateOk X Y factors N b q then b else q)) b) (2 * N - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def upper (S Pi : ℕ) : Bool := Nat.ble (2 * 81 * Pi) (128 * S)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def lower (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 100 + 1) * 128 * S * (N + 1) ^ (O.length + cachedLedger S + 1))
      (2 * 2 ^ 100 * 81 * Pi * (N - 1) ^ (O.length + cachedLedger S) * (N - 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem upper_old (X : List ℕ) : upper (succProd X) X.prod = true ↔ upOk X = true := by
  simp only [upper, upOk, Nat.ble_eq, decide_eq_true_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem lower_old (X : List ℕ) (N : ℕ) :
    lower (opens X) (succProd X) X.prod N = true ↔ lowOk X N = true := by
  change lower (opens X) (succProd X) X.prod N = true ↔
    Erdos1052ElevenFourComponentCertificate.cachedLowOk (opens X) (succProd X) X.prod N = true
  simp only [lower, Erdos1052ElevenFourComponentCertificate.cachedLowOk,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def chunk (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, X, Y, N, O, S, Pi =>
      if (X,Y,N) ∈ holes then true
      else if upper S Pi = true then true
      else if lower O S Pi N = true then true
      else withNat (advance O S X Y N) (fun N' =>
        if Nat.blt N N' then window O S X Y factors N N' && chunk holes fuel X Y N' O S Pi
        else (!memL N X) &&
          chunk holes fuel (N :: X) Y N (opens (N :: X)) ((N + 1) * S) (N * Pi) &&
          chunk holes fuel X (N :: Y) N O S Pi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A,B,k) ∈ holes → St P A B k → False) :
    ∀ fuel X Y N O S Pi,
      O = opens X → S = succProd X → Pi = X.prod →
      (∀ q ∈ base, q ∈ Y) →
      chunk holes fuel X Y N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [chunk] at h
  | fuel + 1, X, Y, N, O, S, Pi, hO, hS, hPi, hb, h, hs => by
      subst O
      subst S
      subst Pi
      by_cases hhole : (X,Y,N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upper (succProd X) X.prod = true
      · exact up_kill C hs ((upper_old X).mp hu)
      by_cases hl : lower (opens X) (succProd X) X.prod N = true
      · exact low_kill C hs ((lower_old X N).mp hl)
      rw [chunk, if_neg hhole, if_neg hu, if_neg hl, withNat_eq] at h
      by_cases hw : Nat.blt N (advance (opens X) (succProd X) X Y N) = true
      · rw [if_pos hw] at h
        simp only [Bool.and_eq_true] at h
        exact chunk_sound C holes hh fuel X Y _ _ _ _ rfl rfl rfl hb h.2
          (extend C hs (window_old hb h.1))
      · rw [if_neg hw] at h
        have hnot : N ∉ X := by
          intro hn
          have hhN : memL N X = true := (memL_true N X).mpr hn
          simp only [Bool.and_eq_true, hhN, Bool.not_true, Bool.false_eq_true,
            false_and] at h
        have hsteps : chunk holes fuel (N :: X) Y N (opens (N :: X))
              ((N + 1) * succProd X) (N * X.prod) = true ∧
            chunk holes fuel X (N :: Y) N (opens X) (succProd X) X.prod = true := by
          simp only [Bool.and_eq_true] at h
          exact ⟨h.1.2,h.2⟩
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N _ _ _ rfl rfl rfl hb
            hsteps.1 (incl hs hy hnot)
        · exact chunk_sound C holes hh fuel X (N :: Y) N _ _ _ rfl rfl rfl
            (fun q hq => List.mem_cons_of_mem N (hb q hq)) hsteps.2 (excl hs hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def search (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (X Y : List ℕ) (N : ℕ) : Bool :=
  baseOk Y && chunk holes fuel X Y N (opens X) (succProd X) X.prod

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A,B,k) ∈ holes → St P A B k → False)
    (fuel : ℕ) (X Y : List ℕ) (N : ℕ) (h : search holes fuel X Y N = true) :
    St P X Y N → False := by
  simp only [search, Bool.and_eq_true] at h
  exact chunk_sound C holes hh fuel X Y N _ _ _ rfl rfl rfl (baseOk_sound h.1) h.2

end Erdos1052ElevenFourFast

namespace Erdos1052ElevenFourComponentCertificate

private def chunkX0 : List ℕ := [131071, 8191, 6143, 607, 19, 5]
private def chunkY0 : List ℕ := [196583, 58271, 36857, 24571, 19423, 16381, 7283, 1213, 1151, 383, 227, 191, 151, 127, 113, 71, 47, 37, 31, 23, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX1 : List ℕ := [6143, 607, 19, 5]
private def chunkY1 : List ℕ := [7283, 1213, 1151, 383, 227, 191, 151, 127, 113, 71, 47, 37, 31, 23, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX2 : List ℕ := [131071, 29131, 8191, 7283, 607, 19, 5]
private def chunkY2 : List ℕ := [196583, 16381, 6143, 1213, 1151, 383, 227, 191, 151, 127, 113, 71, 47, 37, 31, 23, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX3 : List ℕ := [607, 19, 5]
private def chunkY3 : List ℕ := [6143, 1213, 1151, 383, 227, 191, 151, 127, 113, 71, 47, 37, 31, 23, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX4 : List ℕ := [11743, 367, 127, 23, 5]
private def chunkY4 : List ℕ := [48767, 40639, 20479, 15359, 10159, 8807, 8191, 6143, 5119, 2539, 1523, 1279, 761, 733, 479, 383, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX5 : List ℕ := [11743, 367, 127, 23, 5]
private def chunkY5 : List ℕ := [20479, 15359, 10159, 8807, 8191, 6143, 5119, 2539, 1523, 1279, 761, 733, 479, 383, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX6 : List ℕ := [262111, 131071, 10159, 8191, 383, 127, 23, 5]
private def chunkY6 : List ℕ := [524221, 281887, 98047, 94207, 16381, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX7 : List ℕ := [131071, 10159, 8191, 383, 127, 23, 5]
private def chunkY7 : List ℕ := [98047, 94207, 16381, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX8 : List ℕ := [10159, 8191, 383, 127, 23, 5]
private def chunkY8 : List ℕ := [16381, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX9 : List ℕ := [30637, 15319, 8191, 383, 127, 23, 5]
private def chunkY9 : List ℕ := [94207, 16381, 10159, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX10 : List ℕ := [16381, 8191, 383, 127, 23, 5]
private def chunkY10 : List ℕ := [29209, 20479, 15319, 10159, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX11 : List ℕ := [16381, 8191, 383, 127, 23, 5]
private def chunkY11 : List ℕ := [15319, 10159, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX12 : List ℕ := [8191, 383, 127, 23, 5]
private def chunkY12 : List ℕ := [10159, 5119, 2539, 1531, 1471, 1279, 919, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX13 : List ℕ := [40903, 8191, 5113, 2557, 1279, 761, 127, 23, 5]
private def chunkY13 : List ℕ := [16381, 1471, 919, 479, 383, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX14 : List ℕ := [10471423, 524287, 524221, 262111, 131071, 8191, 5113, 2557, 1523, 1471, 1279, 127, 23, 5]
private def chunkY14 : List ℕ := [4194271, 1048573, 40903, 16381, 6091, 1103, 919, 761, 479, 383, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX15 : List ℕ := [131071, 8191, 5113, 2557, 1523, 1471, 1279, 127, 23, 5]
private def chunkY15 : List ℕ := [40903, 16381, 6091, 1103, 919, 761, 479, 383, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX16 : List ℕ := [1279, 127, 23, 5]
private def chunkY16 : List ℕ := [1103, 919, 761, 479, 383, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX17 : List ℕ := [127, 23, 5]
private def chunkY17 : List ℕ := [479, 383, 367, 239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX18 : List ℕ := [127, 23, 5]
private def chunkY18 : List ℕ := [239, 229, 191, 137, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX19 : List ℕ := [23, 5]
private def chunkY19 : List ℕ := [137, 127, 79, 59, 47, 31, 29, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX20 : List ℕ := [655351, 524287, 131071, 81919, 6143, 3967, 47, 31, 5]
private def chunkY20 : List ℕ := [126943, 24571, 20479, 8191, 7933, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX21 : List ℕ := [81919, 6143, 3967, 47, 31, 5]
private def chunkY21 : List ℕ := [24571, 20479, 8191, 7933, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX22 : List ℕ := [6143, 3967, 47, 31, 5]
private def chunkY22 : List ℕ := [81919, 24571, 20479, 8191, 7933, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX23 : List ℕ := [18047, 7933, 3967, 47, 31, 5]
private def chunkY23 : List ℕ := [15359, 11279, 8191, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX24 : List ℕ := [524287, 131071, 20479, 7933, 3967, 47, 31, 5]
private def chunkY24 : List ℕ := [761567, 288767, 245747, 190391, 144383, 63463, 18047, 15359, 11279, 8191, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX25 : List ℕ := [131071, 20479, 7933, 3967, 47, 31, 5]
private def chunkY25 : List ℕ := [190391, 144383, 63463, 18047, 15359, 11279, 8191, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX26 : List ℕ := [20479, 7933, 3967, 47, 31, 5]
private def chunkY26 : List ℕ := [131071, 63463, 18047, 15359, 11279, 8191, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX27 : List ℕ := [7933, 3967, 47, 31, 5]
private def chunkY27 : List ℕ := [18047, 15359, 11279, 8191, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX28 : List ℕ := [288767, 16381, 8191, 3967, 47, 31, 5]
private def chunkY28 : List ℕ := [245759, 238019, 144383, 131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX29 : List ℕ := [770047, 524287, 327619, 16381, 8191, 3967, 47, 31, 5]
private def chunkY29 : List ℕ := [1048573, 786431, 288767, 245759, 238019, 144383, 131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX30 : List ℕ := [524287, 327619, 16381, 8191, 3967, 47, 31, 5]
private def chunkY30 : List ℕ := [786431, 770047, 288767, 245759, 238019, 144383, 131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX31 : List ℕ := [327619, 16381, 8191, 3967, 47, 31, 5]
private def chunkY31 : List ℕ := [288767, 245759, 238019, 144383, 131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX32 : List ℕ := [524287, 16381, 8191, 3967, 47, 31, 5]
private def chunkY32 : List ℕ := [491429, 476039, 393143, 360959, 327619, 288767, 245759, 238019, 144383, 131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX33 : List ℕ := [16381, 8191, 3967, 47, 31, 5]
private def chunkY33 : List ℕ := [360959, 327619, 288767, 245759, 238019, 144383, 131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX34 : List ℕ := [16381, 8191, 3967, 47, 31, 5]
private def chunkY34 : List ℕ := [131071, 126943, 120319, 90239, 81919, 45119, 23801, 20479, 18047, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX35 : List ℕ := [126943, 18047, 8191, 3967, 47, 31, 5]
private def chunkY35 : List ℕ := [163819, 131071, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX36 : List ℕ := [288751, 131071, 18047, 8191, 3967, 47, 31, 5]
private def chunkY36 : List ℕ := [524287, 262111, 163819, 126943, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX37 : List ℕ := [1310719, 1048573, 1048447, 524287, 131071, 18047, 8191, 3967, 47, 31, 5]
private def chunkY37 : List ℕ := [288751, 262111, 163819, 126943, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX38 : List ℕ := [2031103, 1310719, 1048447, 524287, 131071, 18047, 8191, 3967, 47, 31, 5]
private def chunkY38 : List ℕ := [1048573, 288751, 262111, 163819, 126943, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX39 : List ℕ := [1048447, 524287, 131071, 18047, 8191, 3967, 47, 31, 5]
private def chunkY39 : List ℕ := [288751, 262111, 163819, 126943, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX40 : List ℕ := [131071, 18047, 8191, 3967, 47, 31, 5]
private def chunkY40 : List ℕ := [163819, 126943, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX41 : List ℕ := [262111, 18047, 8191, 3967, 47, 31, 5]
private def chunkY41 : List ℕ := [163819, 131071, 126943, 81919, 20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX42 : List ℕ := [18047, 8191, 3967, 47, 31, 5]
private def chunkY42 : List ℕ := [20479, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX43 : List ℕ := [770047, 524287, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY43 : List ℕ := [1048573, 1048447, 786431, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX44 : List ℕ := [2096893, 1965983, 1048447, 524287, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY44 : List ℕ := [7863931, 4194271, 1155071, 1048573, 786431, 770047, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX45 : List ℕ := [2096893, 1048447, 524287, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY45 : List ℕ := [1965983, 1155071, 1048573, 786431, 770047, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX46 : List ℕ := [1048447, 524287, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY46 : List ℕ := [1155071, 1048573, 786431, 770047, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX47 : List ℕ := [1048573, 524287, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY47 : List ℕ := [1048447, 786431, 770047, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX48 : List ℕ := [524287, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY48 : List ℕ := [786431, 770047, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX49 : List ℕ := [770047, 131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY49 : List ℕ := [524287, 288767, 262111, 245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX50 : List ℕ := [131071, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY50 : List ℕ := [245747, 196583, 144383, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX51 : List ℕ := [262111, 126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY51 : List ℕ := [245747, 196583, 144383, 131071, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX52 : List ℕ := [126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY52 : List ℕ := [196583, 144383, 131071, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX53 : List ℕ := [126943, 20479, 8191, 3967, 47, 31, 5]
private def chunkY53 : List ℕ := [131071, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX54 : List ℕ := [524287, 144383, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY54 : List ℕ := [577531, 262111, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX55 : List ℕ := [144383, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY55 : List ℕ := [262111, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX56 : List ℕ := [524287, 262111, 245747, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY56 : List ℕ := [524221, 196583, 144383, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX57 : List ℕ := [245747, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY57 : List ℕ := [196583, 144383, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX58 : List ℕ := [770047, 524287, 524221, 262111, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY58 : List ℕ := [288767, 245747, 196583, 144383, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX59 : List ℕ := [524221, 262111, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY59 : List ℕ := [288767, 245747, 196583, 144383, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX60 : List ℕ := [262111, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY60 : List ℕ := [245747, 196583, 144383, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX61 : List ℕ := [524287, 131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY61 : List ℕ := [288767, 262111, 245747, 196583, 144383, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX62 : List ℕ := [131071, 20479, 8191, 3967, 47, 31, 5]
private def chunkY62 : List ℕ := [126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX63 : List ℕ := [20479, 8191, 3967, 47, 31, 5]
private def chunkY63 : List ℕ := [196583, 144383, 131071, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX64 : List ℕ := [20479, 8191, 3967, 47, 31, 5]
private def chunkY64 : List ℕ := [131071, 126943, 23801, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX65 : List ℕ := [95203, 81919, 23801, 8191, 3967, 47, 31, 5]
private def chunkY65 : List ℕ := [262111, 131071, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX66 : List ℕ := [262111, 131071, 81919, 23801, 8191, 3967, 47, 31, 5]
private def chunkY66 : List ℕ := [95203, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX67 : List ℕ := [770047, 655351, 524287, 131071, 81919, 23801, 8191, 3967, 47, 31, 5]
private def chunkY67 : List ℕ := [262111, 95203, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX68 : List ℕ := [655351, 524287, 131071, 81919, 23801, 8191, 3967, 47, 31, 5]
private def chunkY68 : List ℕ := [770047, 262111, 95203, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX69 : List ℕ := [131071, 81919, 23801, 8191, 3967, 47, 31, 5]
private def chunkY69 : List ℕ := [262111, 95203, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX70 : List ℕ := [524221, 262111, 131071, 95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY70 : List ℕ := [163819, 120319, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX71 : List ℕ := [761623, 524287, 262111, 131071, 95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY71 : List ℕ := [770047, 524221, 163819, 120319, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX72 : List ℕ := [524287, 262111, 131071, 95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY72 : List ℕ := [761623, 524221, 163819, 120319, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX73 : List ℕ := [761623, 524287, 131071, 95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY73 : List ℕ := [262111, 163819, 120319, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX74 : List ℕ := [131071, 95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY74 : List ℕ := [262111, 163819, 120319, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX75 : List ℕ := [95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY75 : List ℕ := [163819, 131071, 120319, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX76 : List ℕ := [95203, 23801, 8191, 3967, 47, 31, 5]
private def chunkY76 : List ℕ := [81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX77 : List ℕ := [23801, 8191, 3967, 47, 31, 5]
private def chunkY77 : List ℕ := [120319, 95203, 81919, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX78 : List ℕ := [23801, 8191, 3967, 47, 31, 5]
private def chunkY78 : List ℕ := [20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX79 : List ℕ := [8191, 3967, 47, 31, 5]
private def chunkY79 : List ℕ := [45119, 23801, 20479, 18047, 16381, 15359, 11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX80 : List ℕ := [8191, 3967, 47, 31, 5]
private def chunkY80 : List ℕ := [11279, 7933, 6143, 5639, 5119, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX81 : List ℕ := [8741, 8191, 5119, 47, 31, 5]
private def chunkY81 : List ℕ := [34963, 16381, 6143, 5827, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX82 : List ℕ := [18047, 16381, 8191, 5119, 47, 31, 5]
private def chunkY82 : List ℕ := [63487, 17483, 11903, 8741, 6143, 5827, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX83 : List ℕ := [16381, 8191, 5119, 47, 31, 5]
private def chunkY83 : List ℕ := [18047, 17483, 11903, 8741, 6143, 5827, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX84 : List ℕ := [5119, 47, 31, 5]
private def chunkY84 : List ℕ := [6143, 5827, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX85 : List ℕ := [8191, 5827, 47, 31, 5]
private def chunkY85 : List ℕ := [6143, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX86 : List ℕ := [8126431, 1048573, 524287, 253951, 24571, 20479, 16381, 8191, 6143, 47, 31, 5]
private def chunkY86 : List ℕ := [3079627, 786271, 770047, 507901, 131071, 63487, 23311, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX87 : List ℕ := [24571, 20479, 16381, 8191, 6143, 47, 31, 5]
private def chunkY87 : List ℕ := [131071, 63487, 23311, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX88 : List ℕ := [1310719, 786271, 745951, 524287, 131071, 24571, 23311, 16381, 8191, 6143, 47, 31, 5]
private def chunkY88 : List ℕ := [10485751, 4194271, 1048573, 327619, 81919, 20479, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX89 : List ℕ := [524287, 131071, 24571, 23311, 16381, 8191, 6143, 47, 31, 5]
private def chunkY89 : List ℕ := [327619, 81919, 20479, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX90 : List ℕ := [24571, 23311, 16381, 8191, 6143, 47, 31, 5]
private def chunkY90 : List ℕ := [81919, 20479, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX91 : List ℕ := [24571, 16381, 8191, 6143, 47, 31, 5]
private def chunkY91 : List ℕ := [23311, 20479, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX92 : List ℕ := [20479, 8191, 6143, 47, 31, 5]
private def chunkY92 : List ℕ := [16381, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX93 : List ℕ := [8191, 6143, 47, 31, 5]
private def chunkY93 : List ℕ := [5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX94 : List ℕ := [47, 31, 5]
private def chunkY94 : List ℕ := [6143, 5827, 5639, 5119, 3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX95 : List ℕ := [47, 31, 5]
private def chunkY95 : List ℕ := [3967, 3719, 2819, 1879, 1487, 1409, 1279, 991, 929, 751, 743, 619, 563, 479, 383, 281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX96 : List ℕ := [47, 31, 5]
private def chunkY96 : List ℕ := [281, 239, 191, 127, 79, 61, 59, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX97 : List ℕ := [59, 31, 5]
private def chunkY97 : List ℕ := [191, 127, 61, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX98 : List ℕ := [1048573, 524287, 374783, 131071, 191, 61, 31, 5]
private def chunkY98 : List ℕ := [4194271, 1955839, 1310719, 488959, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX99 : List ℕ := [524287, 374783, 131071, 191, 61, 31, 5]
private def chunkY99 : List ℕ := [1048573, 488959, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX100 : List ℕ := [524287, 488959, 131071, 191, 61, 31, 5]
private def chunkY100 : List ℕ := [499711, 374783, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX101 : List ℕ := [1048573, 524287, 499711, 131071, 191, 61, 31, 5]
private def chunkY101 : List ℕ := [1310719, 786431, 488959, 374783, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX102 : List ℕ := [524287, 499711, 131071, 191, 61, 31, 5]
private def chunkY102 : List ℕ := [786431, 488959, 374783, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX103 : List ℕ := [524287, 131071, 191, 61, 31, 5]
private def chunkY103 : List ℕ := [699059, 499711, 488959, 374783, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX104 : List ℕ := [131071, 191, 61, 31, 5]
private def chunkY104 : List ℕ := [488959, 374783, 349529, 245759, 234239, 117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX105 : List ℕ := [191, 61, 31, 5]
private def chunkY105 : List ℕ := [117119, 81919, 78079, 36671, 31231, 30559, 20479, 15359, 14639, 8191, 7639, 6143, 5119, 4583, 3659, 2927, 1951, 1279, 487, 479, 383, 239, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX106 : List ℕ := [6143, 3823, 1951, 239, 61, 31, 5]
private def chunkY106 : List ℕ := [1433, 487, 383, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX107 : List ℕ := [239, 61, 31, 5]
private def chunkY107 : List ℕ := [1433, 487, 383, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX108 : List ℕ := [131071, 8191, 2297, 487, 383, 61, 31, 5]
private def chunkY108 : List ℕ := [81919, 38959, 20479, 16381, 15583, 9739, 9187, 5119, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX109 : List ℕ := [8191, 2297, 487, 383, 61, 31, 5]
private def chunkY109 : List ℕ := [9187, 5119, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX110 : List ℕ := [8191, 5843, 5119, 487, 383, 61, 31, 5]
private def chunkY110 : List ℕ := [2297, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX111 : List ℕ := [8191, 6143, 5119, 487, 383, 61, 31, 5]
private def chunkY111 : List ℕ := [5843, 2297, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX112 : List ℕ := [24571, 19477, 16381, 9739, 8191, 6143, 487, 383, 61, 31, 5]
private def chunkY112 : List ℕ := [5843, 5119, 2297, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX113 : List ℕ := [8191, 6143, 487, 383, 61, 31, 5]
private def chunkY113 : List ℕ := [5843, 5119, 2297, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX114 : List ℕ := [487, 383, 61, 31, 5]
private def chunkY114 : List ℕ := [5843, 5119, 2297, 1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX115 : List ℕ := [487, 383, 61, 31, 5]
private def chunkY115 : List ℕ := [1531, 1279, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX116 : List ℕ := [40903, 15607, 5113, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY116 : List ℕ := [131071, 48991, 30677, 18371, 8191, 6143, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX117 : List ℕ := [499423, 131071, 48991, 15607, 5113, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY117 : List ℕ := [4194271, 2996537, 1963391, 786431, 587891, 524287, 40903, 30677, 18371, 8191, 6143, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX118 : List ℕ := [10471423, 524287, 131071, 48991, 15607, 5113, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY118 : List ℕ := [4194271, 3145721, 1963391, 1048573, 786431, 587891, 499423, 40903, 30677, 18371, 8191, 6143, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX119 : List ℕ := [48991, 15607, 5113, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY119 : List ℕ := [40903, 30677, 18371, 8191, 6143, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX120 : List ℕ := [18371, 5113, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY120 : List ℕ := [15607, 8191, 6143, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX121 : List ℕ := [1048573, 1048447, 524287, 8191, 6143, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY121 : List ℕ := [262111, 249727, 195967, 131071, 48991, 24571, 16381, 15607, 5113, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX122 : List ℕ := [8191, 6143, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY122 : List ℕ := [262111, 249727, 195967, 131071, 48991, 24571, 16381, 15607, 5113, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX123 : List ℕ := [6143, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY123 : List ℕ := [5113, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX124 : List ℕ := [16381, 15607, 8191, 2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY124 : List ℕ := [18371, 6143, 5113, 3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX125 : List ℕ := [2557, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY125 : List ℕ := [3061, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX126 : List ℕ := [6143, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY126 : List ℕ := [8191, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX127 : List ℕ := [524287, 499423, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY127 : List ℕ := [2619391, 2350463, 1048573, 1048447, 982271, 786431, 783487, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX128 : List ℕ := [524287, 499423, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY128 : List ℕ := [982271, 786431, 783487, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX129 : List ℕ := [783487, 499423, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY129 : List ℕ := [524287, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX130 : List ℕ := [499423, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY130 : List ℕ := [783487, 524287, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX131 : List ℕ := [783487, 524287, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY131 : List ℕ := [982271, 786431, 499423, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX132 : List ℕ := [1048573, 1048447, 524287, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY132 : List ℕ := [982271, 786431, 783487, 499423, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX133 : List ℕ := [524287, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY133 : List ℕ := [786431, 783487, 499423, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX134 : List ℕ := [524287, 15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY134 : List ℕ := [499423, 262111, 196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX135 : List ℕ := [15607, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY135 : List ℕ := [196583, 131071, 40927, 16381, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX136 : List ℕ := [31432703, 131071, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY136 : List ℕ := [33548287, 15657517, 14971973, 12535807, 10477567, 4194271, 3995647, 2619391, 2350463, 982271, 786431, 783487, 749183, 524287, 393143, 249727, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX137 : List ℕ := [536866807, 67108351, 33548287, 131071, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY137 : List ℕ := [1916412671, 1528585087, 1002081151, 479103167, 383582207, 286609703, 255721471, 250520287, 143304851, 95895551, 75214847, 31432703, 15657517, 14971973, 12535807, 10477567, 4194271, 3995647, 2619391, 2350463, 982271, 786431, 783487, 749183, 524287, 393143, 249727, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX138 : List ℕ := [67108351, 33548287, 131071, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY138 : List ℕ := [536866807, 479103167, 383582207, 286609703, 255721471, 250520287, 143304851, 95895551, 75214847, 31432703, 15657517, 14971973, 12535807, 10477567, 4194271, 3995647, 2619391, 2350463, 982271, 786431, 783487, 749183, 524287, 393143, 249727, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX139 : List ℕ := [33548287, 131071, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY139 : List ℕ := [67108351, 31432703, 15657517, 14971973, 12535807, 10477567, 4194271, 3995647, 2619391, 2350463, 982271, 786431, 783487, 749183, 524287, 393143, 249727, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX140 : List ℕ := [33548287, 131071, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY140 : List ℕ := [31432703, 15657517, 14971973, 12535807, 10477567, 4194271, 3995647, 2619391, 2350463, 982271, 786431, 783487, 749183, 524287, 393143, 249727, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX141 : List ℕ := [131071, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY141 : List ℕ := [33548287, 31432703, 15657517, 14971973, 12535807, 10477567, 4194271, 3995647, 2619391, 2350463, 982271, 786431, 783487, 749183, 524287, 393143, 249727, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX142 : List ℕ := [16777183, 2619391, 783487, 524287, 249727, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY142 : List ℕ := [3145721, 1498361, 1048573, 982271, 786431, 393143, 131071, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX143 : List ℕ := [786431, 524287, 249727, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY143 : List ℕ := [1048573, 783487, 393143, 131071, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX144 : List ℕ := [1048573, 524287, 249727, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY144 : List ℕ := [982271, 786431, 783487, 393143, 131071, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX145 : List ℕ := [524287, 249727, 16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY145 : List ℕ := [393143, 131071, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX146 : List ℕ := [16381, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY146 : List ℕ := [249727, 131071, 40927, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX147 : List ℕ := [131071, 81853, 40927, 8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY147 : List ℕ := [196583, 16381, 15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX148 : List ℕ := [8191, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY148 : List ℕ := [15607, 12241, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX149 : List ℕ := [524287, 499423, 24481, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY149 : List ℕ := [3145721, 2996537, 2619391, 1048573, 982271, 786431, 131071, 40927, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX150 : List ℕ := [24481, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY150 : List ℕ := [131071, 40927, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX151 : List ℕ := [524287, 499423, 391711, 81853, 40927, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY151 : List ℕ := [146891, 131071, 97927, 24481, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX152 : List ℕ := [81853, 40927, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY152 : List ℕ := [146891, 131071, 97927, 24481, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX153 : List ℕ := [97927, 40927, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY153 : List ℕ := [81853, 24481, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX154 : List ℕ := [131071, 40927, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY154 : List ℕ := [146891, 97927, 81853, 24481, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX155 : List ℕ := [40927, 15607, 12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY155 : List ℕ := [97927, 81853, 24481, 8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX156 : List ℕ := [12241, 6121, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY156 : List ℕ := [8191, 7673, 6143, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX157 : List ℕ := [524287, 499423, 15607, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY157 : List ℕ := [262111, 131071, 40927, 24571, 16381, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX158 : List ℕ := [15607, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY158 : List ℕ := [262111, 131071, 40927, 24571, 16381, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX159 : List ℕ := [83820511, 4194271, 2619391, 131071, 16381, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY159 : List ℕ := [1022698591, 300859567, 255721471, 100646911, 63918661, 47776087, 33554167, 33548287, 25161727, 3995647, 1572607, 524287, 249727, 40927, 24571, 15607, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX160 : List ℕ := [2619391, 131071, 16381, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY160 : List ℕ := [1572607, 524287, 249727, 40927, 24571, 15607, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX161 : List ℕ := [3995647, 131071, 16381, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY161 : List ℕ := [2619391, 1572607, 524287, 249727, 40927, 24571, 15607, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX162 : List ℕ := [131071, 16381, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY162 : List ℕ := [3995647, 2619391, 1572607, 524287, 249727, 40927, 24571, 15607, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX163 : List ℕ := [40927, 24571, 8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY163 : List ℕ := [249727, 131071, 81853, 16381, 15607, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX164 : List ℕ := [8191, 6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY164 : List ℕ := [16381, 15607, 6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX165 : List ℕ := [6143, 3061, 1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY165 : List ℕ := [6121, 2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX166 : List ℕ := [1951, 1531, 1279, 383, 61, 31, 5]
private def chunkY166 : List ℕ := [2557, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX167 : List ℕ := [2927, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY167 : List ℕ := [1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX168 : List ℕ := [31231, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY168 : List ℕ := [391711, 374771, 146891, 131071, 97927, 40903, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX169 : List ℕ := [100278271, 67108351, 1048573, 524287, 131071, 40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY169 : List ℕ := [37604351, 31981567, 19960663, 17920823, 14970497, 7995391, 6291437, 4194271, 1566847, 786431, 499711, 391711, 374783, 245417, 146891, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX170 : List ℕ := [4194271, 1566847, 524287, 131071, 40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY170 : List ℕ := [7995391, 3145721, 1048573, 786431, 499711, 391711, 374783, 245417, 146891, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX171 : List ℕ := [524287, 131071, 40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY171 : List ℕ := [1048573, 786431, 499711, 391711, 374783, 245417, 146891, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX172 : List ℕ := [131071, 40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY172 : List ℕ := [499711, 391711, 374783, 245417, 146891, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX173 : List ℕ := [131071, 40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY173 : List ℕ := [374783, 245417, 146891, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX174 : List ℕ := [40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY174 : List ℕ := [245417, 146891, 131071, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX175 : List ℕ := [40903, 12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY175 : List ℕ := [131071, 97927, 31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX176 : List ℕ := [12241, 6121, 5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY176 : List ℕ := [31231, 30677, 24481, 8191, 6143, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX177 : List ℕ := [5113, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY177 : List ℕ := [2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX178 : List ℕ := [8191, 6143, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY178 : List ℕ := [31231, 24571, 16381, 12241, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX179 : List ℕ := [12241, 6143, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY179 : List ℕ := [24481, 8191, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX180 : List ℕ := [24481, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY180 : List ℕ := [374783, 245471, 131071, 31231, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX181 : List ℕ := [24481, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY181 : List ℕ := [131071, 31231, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX182 : List ℕ := [783421, 749543, 524287, 391711, 131071, 31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY182 : List ℕ := [1048573, 393143, 374771, 245471, 146891, 97927, 24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX183 : List ℕ := [783421, 524287, 391711, 131071, 31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY183 : List ℕ := [786431, 749543, 393143, 374771, 245471, 146891, 97927, 24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX184 : List ℕ := [524287, 391711, 131071, 31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY184 : List ℕ := [749543, 393143, 374771, 245471, 146891, 97927, 24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX185 : List ℕ := [131071, 31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY185 : List ℕ := [374771, 245471, 146891, 97927, 24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX186 : List ℕ := [131071, 31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY186 : List ℕ := [146891, 97927, 24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX187 : List ℕ := [31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY187 : List ℕ := [146891, 131071, 97927, 24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX188 : List ℕ := [31231, 16381, 12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY188 : List ℕ := [24481, 6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX189 : List ℕ := [12241, 8191, 6121, 3061, 2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY189 : List ℕ := [6143, 5113, 2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX190 : List ℕ := [2557, 1531, 1279, 383, 61, 31, 5]
private def chunkY190 : List ℕ := [2927, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX191 : List ℕ := [16381, 12241, 8191, 6121, 3061, 2927, 1531, 1279, 383, 61, 31, 5]
private def chunkY191 : List ℕ := [2557, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX192 : List ℕ := [6121, 3061, 1531, 1279, 383, 61, 31, 5]
private def chunkY192 : List ℕ := [2927, 2557, 1951, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX193 : List ℕ := [1531, 1279, 383, 61, 31, 5]
private def chunkY193 : List ℕ := [487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX194 : List ℕ := [262111, 131071, 15607, 9187, 8191, 5113, 2557, 2297, 1951, 1279, 383, 61, 31, 5]
private def chunkY194 : List ℕ := [40903, 16381, 1531, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX195 : List ℕ := [1048447, 524287, 499423, 293983, 131071, 15607, 9187, 8191, 5113, 2557, 2297, 1951, 1279, 383, 61, 31, 5]
private def chunkY195 : List ℕ := [1048573, 262111, 40903, 16381, 1531, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX196 : List ℕ := [293983, 131071, 15607, 9187, 8191, 5113, 2557, 2297, 1951, 1279, 383, 61, 31, 5]
private def chunkY196 : List ℕ := [262111, 40903, 16381, 1531, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX197 : List ℕ := [15607, 9187, 8191, 5113, 2557, 2297, 1951, 1279, 383, 61, 31, 5]
private def chunkY197 : List ℕ := [40903, 16381, 1531, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX198 : List ℕ := [5113, 2557, 2297, 1951, 1279, 383, 61, 31, 5]
private def chunkY198 : List ℕ := [1531, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX199 : List ℕ := [1279, 383, 61, 31, 5]
private def chunkY199 : List ℕ := [1531, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX200 : List ℕ := [3061, 1951, 1531, 383, 61, 31, 5]
private def chunkY200 : List ℕ := [5119, 1279, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX201 : List ℕ := [1951, 1531, 383, 61, 31, 5]
private def chunkY201 : List ℕ := [1279, 487, 479, 359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX202 : List ℕ := [383, 61, 31, 5]
private def chunkY202 : List ℕ := [359, 239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX203 : List ℕ := [61, 31, 5]
private def chunkY203 : List ℕ := [239, 191, 179, 127, 89, 79, 71, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX204 : List ℕ := [507901, 253951, 131071, 947, 127, 79, 31, 5]
private def chunkY204 : List ℕ := [195071, 117427, 95231, 90911, 63487, 60607, 48767, 22727, 11903, 8191, 7873, 6143, 3967, 1523, 1487, 991, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX205 : List ℕ := [131071, 947, 127, 79, 31, 5]
private def chunkY205 : List ℕ := [195071, 117427, 95231, 90911, 63487, 60607, 48767, 22727, 11903, 8191, 7873, 6143, 3967, 1523, 1487, 991, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX206 : List ℕ := [947, 127, 79, 31, 5]
private def chunkY206 : List ℕ := [95231, 90911, 63487, 60607, 48767, 22727, 11903, 8191, 7873, 6143, 3967, 1523, 1487, 991, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX207 : List ℕ := [947, 127, 79, 31, 5]
private def chunkY207 : List ℕ := [60607, 48767, 22727, 11903, 8191, 7873, 6143, 3967, 1523, 1487, 991, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX208 : List ℕ := [524287, 131071, 18287, 991, 127, 79, 31, 5]
private def chunkY208 : List ℕ := [1048573, 156577, 17837, 10111, 8191, 7927, 7583, 6143, 2843, 1523, 1151, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX209 : List ℕ := [991, 127, 79, 31, 5]
private def chunkY209 : List ℕ := [17837, 10111, 8191, 7927, 7583, 6143, 2843, 1523, 1151, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX210 : List ℕ := [524287, 131071, 80263, 16381, 8191, 1151, 127, 79, 31, 5]
private def chunkY210 : List ℕ := [2283583, 1178623, 1048573, 253951, 78367, 63487, 10111, 7873, 4603, 3967, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX211 : List ℕ := [131071, 16381, 8191, 1151, 127, 79, 31, 5]
private def chunkY211 : List ℕ := [80263, 78367, 63487, 10111, 7873, 4603, 3967, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX212 : List ℕ := [16381, 8191, 1151, 127, 79, 31, 5]
private def chunkY212 : List ℕ := [63487, 10111, 7873, 4603, 3967, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX213 : List ℕ := [131071, 10111, 8191, 6143, 1487, 127, 79, 31, 5]
private def chunkY213 : List ℕ := [24571, 16381, 1523, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX214 : List ℕ := [131071, 24571, 16381, 8191, 6143, 1487, 127, 79, 31, 5]
private def chunkY214 : List ℕ := [80263, 10111, 1523, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX215 : List ℕ := [1487, 127, 79, 31, 5]
private def chunkY215 : List ℕ := [1523, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX216 : List ℕ := [524287, 6143, 3967, 1523, 127, 79, 31, 5]
private def chunkY216 : List ℕ := [1048573, 131071, 126943, 24571, 10111, 8191, 7933, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX217 : List ℕ := [1015423, 524287, 131071, 36551, 7933, 3967, 1523, 127, 79, 31, 5]
private def chunkY217 : List ℕ := [146203, 63463, 10111, 9137, 8191, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX218 : List ℕ := [7933, 3967, 1523, 127, 79, 31, 5]
private def chunkY218 : List ℕ := [10111, 9137, 8191, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX219 : List ℕ := [131071, 126943, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY219 : List ℕ := [1294177, 1048447, 524287, 262111, 146203, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX220 : List ℕ := [126943, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY220 : List ℕ := [146203, 131071, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX221 : List ℕ := [146203, 131071, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY221 : List ℕ := [524287, 262111, 126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX222 : List ℕ := [16777183, 4194271, 2339263, 524287, 524221, 262111, 131071, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY222 : List ℕ := [33554167, 18714103, 2588671, 2031103, 1048573, 146203, 126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX223 : List ℕ := [524287, 524221, 262111, 131071, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY223 : List ℕ := [2031103, 1048573, 146203, 126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX224 : List ℕ := [524287, 262111, 131071, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY224 : List ℕ := [524221, 146203, 126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX225 : List ℕ := [524287, 131071, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY225 : List ℕ := [262111, 146203, 126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX226 : List ℕ := [146203, 36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY226 : List ℕ := [131071, 126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX227 : List ℕ := [36551, 8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY227 : List ℕ := [126943, 23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX228 : List ℕ := [8191, 3967, 1523, 127, 79, 31, 5]
private def chunkY228 : List ℕ := [23801, 16381, 10111, 9137, 7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX229 : List ℕ := [3967, 1523, 127, 79, 31, 5]
private def chunkY229 : List ℕ := [7933, 7583, 6143, 6091, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX230 : List ℕ := [3967, 1523, 127, 79, 31, 5]
private def chunkY230 : List ℕ := [1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX231 : List ℕ := [2147483647, 1987903471, 124243967, 1048573, 1048447, 524287, 194911, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY231 : List ℕ := [2147477503, 67108351, 24948607, 20707327, 12189503, 6291437, 6290681, 4194271, 2096893, 786431, 262111, 196583, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX232 : List ℕ := [124243967, 1048573, 1048447, 524287, 194911, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY232 : List ℕ := [67108351, 24948607, 20707327, 12189503, 6291437, 6290681, 4194271, 2096893, 786431, 262111, 196583, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX233 : List ℕ := [4194271, 2096893, 1048447, 524287, 194911, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY233 : List ℕ := [3145721, 1048573, 786431, 262111, 196583, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX234 : List ℕ := [1048447, 524287, 194911, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY234 : List ℕ := [1048573, 786431, 262111, 196583, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX235 : List ℕ := [524287, 194911, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY235 : List ℕ := [262111, 196583, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX236 : List ℕ := [4194271, 1048573, 524287, 524221, 262111, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY236 : List ℕ := [6291437, 786431, 292367, 196583, 194911, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX237 : List ℕ := [524221, 262111, 131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY237 : List ℕ := [292367, 196583, 194911, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX238 : List ℕ := [131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY238 : List ℕ := [196583, 194911, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX239 : List ℕ := [131071, 63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY239 : List ℕ := [73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX240 : List ℕ := [63487, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY240 : List ℕ := [131071, 73091, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX241 : List ℕ := [524287, 262111, 253951, 131071, 73091, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY241 : List ℕ := [524221, 507901, 292363, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX242 : List ℕ := [2096893, 1048447, 524287, 292363, 253951, 131071, 73091, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY242 : List ℕ := [1048573, 507901, 262111, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX243 : List ℕ := [292363, 253951, 131071, 73091, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY243 : List ℕ := [262111, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX244 : List ℕ := [131071, 73091, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY244 : List ℕ := [63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX245 : List ℕ := [73091, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY245 : List ℕ := [131071, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX246 : List ℕ := [194911, 131071, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY246 : List ℕ := [196583, 95231, 73091, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX247 : List ℕ := [131071, 10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY247 : List ℕ := [196583, 194911, 95231, 73091, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX248 : List ℕ := [10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY248 : List ℕ := [131071, 95231, 73091, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX249 : List ℕ := [10111, 8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY249 : List ℕ := [73091, 63487, 16381, 11903, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX250 : List ℕ := [8191, 6091, 1523, 127, 79, 31, 5]
private def chunkY250 : List ℕ := [10111, 7583, 6143, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX251 : List ℕ := [6091, 1523, 127, 79, 31, 5]
private def chunkY251 : List ℕ := [3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX252 : List ℕ := [10111, 8191, 6143, 1523, 127, 79, 31, 5]
private def chunkY252 : List ℕ := [24571, 16381, 6091, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX253 : List ℕ := [24571, 16381, 8191, 6143, 1523, 127, 79, 31, 5]
private def chunkY253 : List ℕ := [10111, 6091, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX254 : List ℕ := [131071, 16381, 10111, 9137, 8191, 1523, 127, 79, 31, 5]
private def chunkY254 : List ℕ := [63487, 7583, 6143, 6091, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX255 : List ℕ := [16381, 10111, 9137, 8191, 1523, 127, 79, 31, 5]
private def chunkY255 : List ℕ := [7583, 6143, 6091, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX256 : List ℕ := [1523, 127, 79, 31, 5]
private def chunkY256 : List ℕ := [6091, 3967, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX257 : List ℕ := [3967, 127, 79, 31, 5]
private def chunkY257 : List ℕ := [2843, 1523, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX258 : List ℕ := [127, 79, 31, 5]
private def chunkY258 : List ℕ := [3967, 2843, 1523, 1487, 1151, 991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX259 : List ℕ := [127, 79, 31, 5]
private def chunkY259 : List ℕ := [991, 947, 761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX260 : List ℕ := [127, 79, 31, 5]
private def chunkY260 : List ℕ := [761, 743, 631, 557, 383, 191, 157, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX261 : List ℕ := [8191, 941, 743, 157, 79, 31, 5]
private def chunkY261 : List ℕ := [16381, 11887, 2971, 557, 383, 313, 191, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX262 : List ℕ := [991, 941, 157, 79, 31, 5]
private def chunkY262 : List ℕ := [743, 557, 383, 313, 191, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX263 : List ℕ := [991, 157, 79, 31, 5]
private def chunkY263 : List ℕ := [941, 743, 557, 383, 313, 191, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX264 : List ℕ := [157, 79, 31, 5]
private def chunkY264 : List ℕ := [557, 383, 313, 191, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX265 : List ℕ := [3967, 1531, 383, 191, 79, 31, 5]
private def chunkY265 : List ℕ := [3061, 991, 631, 157, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX266 : List ℕ := [383, 191, 79, 31, 5]
private def chunkY266 : List ℕ := [991, 631, 157, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX267 : List ℕ := [79, 31, 5]
private def chunkY267 : List ℕ := [157, 127, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX268 : List ℕ := [127, 31, 5]
private def chunkY268 : List ℕ := [179, 89, 79, 71, 61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX269 : List ℕ := [31, 5]
private def chunkY269 : List ℕ := [61, 59, 47, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX270 : List ℕ := [31, 5]
private def chunkY270 : List ℕ := [29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX271 : List ℕ := [524287, 388111, 131071, 16381, 8191, 191, 157, 127, 79, 47, 5]
private def chunkY271 : List ℕ := [39877, 5023, 751, 313, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX272 : List ℕ := [16381, 8191, 191, 157, 127, 79, 47, 5]
private def chunkY272 : List ℕ := [39877, 5023, 751, 313, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX273 : List ℕ := [262111, 24571, 8191, 6143, 6007, 2503, 751, 313, 157, 127, 79, 47, 5]
private def chunkY273 : List ℕ := [131071, 20023, 16381, 1877, 1523, 761, 563, 383, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX274 : List ℕ := [24571, 8191, 6143, 6007, 2503, 751, 313, 157, 127, 79, 47, 5]
private def chunkY274 : List ℕ := [20023, 16381, 1877, 1523, 761, 563, 383, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX275 : List ℕ := [2503, 751, 313, 157, 127, 79, 47, 5]
private def chunkY275 : List ℕ := [1877, 1523, 761, 563, 383, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX276 : List ℕ := [751, 313, 157, 127, 79, 47, 5]
private def chunkY276 : List ℕ := [1523, 761, 563, 383, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX277 : List ℕ := [313, 157, 127, 79, 47, 5]
private def chunkY277 : List ℕ := [383, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX278 : List ℕ := [190753, 131071, 8191, 6121, 5023, 3061, 1531, 751, 383, 157, 127, 79, 47, 5]
private def chunkY278 : List ℕ := [16381, 12241, 6007, 313, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX279 : List ℕ := [262111, 131071, 8191, 6121, 5023, 3061, 1531, 751, 383, 157, 127, 79, 47, 5]
private def chunkY279 : List ℕ := [190753, 16381, 12241, 6007, 313, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX280 : List ℕ := [8191, 6121, 5023, 3061, 1531, 751, 383, 157, 127, 79, 47, 5]
private def chunkY280 : List ℕ := [16381, 12241, 6007, 313, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX281 : List ℕ := [5023, 3061, 1531, 751, 383, 157, 127, 79, 47, 5]
private def chunkY281 : List ℕ := [313, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX282 : List ℕ := [16381, 12241, 8191, 6121, 3061, 1531, 751, 383, 157, 127, 79, 47, 5]
private def chunkY282 : List ℕ := [6007, 5023, 313, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX283 : List ℕ := [3061, 1531, 751, 383, 157, 127, 79, 47, 5]
private def chunkY283 : List ℕ := [5023, 313, 281, 191, 59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX284 : List ℕ := [157, 127, 79, 47, 5]
private def chunkY284 : List ℕ := [59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX285 : List ℕ := [47, 5]
private def chunkY285 : List ℕ := [59, 31, 29, 23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX286 : List ℕ := [5]
private def chunkY286 : List ℕ := [23, 19, 11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX287 : List ℕ := [5]
private def chunkY287 : List ℕ := [11, 3, 7, 17, 67, 83, 331, 661]
private def chunkX288 : List ℕ := [1951, 751, 733, 367, 127, 61, 47, 43, 31, 23, 11]
private def chunkY288 : List ℕ := [5503, 487, 5, 3, 7, 17, 67, 83, 331, 661]
private def chunkX289 : List ℕ := [367, 127, 61, 47, 43, 31, 23, 11]
private def chunkY289 : List ℕ := [487, 5, 3, 7, 17, 67, 83, 331, 661]
private def chunkX290 : List ℕ := [43, 31, 23, 11]
private def chunkY290 : List ℕ := [5, 3, 7, 17, 67, 83, 331, 661]
private def chunkX291 : List ℕ := [11]
private def chunkY291 : List ℕ := [5, 3, 7, 17, 67, 83, 331, 661]
private def chunkX292 : List ℕ := []
private def chunkY292 : List ℕ := [3, 7, 17, 67, 83, 331, 661]

/- Complete finite search with no remaining arithmetic branch. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P) : False := by
  -- Chunk 0: 274 search states, depth 19.
  have chunkChecked0 : Erdos1052ElevenFourFast.search [] 192 chunkX0 chunkY0 262111 = true := by
    decide +kernel
  have chunkKill0 :
      St P chunkX0 chunkY0 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX0 chunkY0 262111 chunkChecked0
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 1: 269 search states, depth 39.
  have chunkChecked1 : Erdos1052ElevenFourFast.search [(chunkX0, chunkY0, 262111)] 192 chunkX1 chunkY1 8191 = true := by
    decide +kernel
  have chunkKill1 :
      St P chunkX1 chunkY1 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX0, chunkY0, 262111)] ?_ 192 chunkX1 chunkY1 8191 chunkChecked1
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill0

  -- Chunk 2: 252 search states, depth 28.
  have chunkChecked2 : Erdos1052ElevenFourFast.search [] 192 chunkX2 chunkY2 262111 = true := by
    decide +kernel
  have chunkKill2 :
      St P chunkX2 chunkY2 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX2 chunkY2 262111 chunkChecked2
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 3: 267 search states, depth 28.
  have chunkChecked3 : Erdos1052ElevenFourFast.search [(chunkX2, chunkY2, 262111)] 192 chunkX3 chunkY3 7283 = true := by
    decide +kernel
  have chunkKill3 :
      St P chunkX3 chunkY3 7283 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX2, chunkY2, 262111)] ?_ 192 chunkX3 chunkY3 7283 chunkChecked3
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill2

  -- Chunk 4: 319 search states, depth 24.
  have chunkChecked4 : Erdos1052ElevenFourFast.search [] 192 chunkX4 chunkY4 70457 = true := by
    decide +kernel
  have chunkKill4 :
      St P chunkX4 chunkY4 70457 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX4 chunkY4 70457 chunkChecked4
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 5: 300 search states, depth 34.
  have chunkChecked5 : Erdos1052ElevenFourFast.search [(chunkX4, chunkY4, 70457)] 192 chunkX5 chunkY5 40639 = true := by
    decide +kernel
  have chunkKill5 :
      St P chunkX5 chunkY5 40639 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX4, chunkY4, 70457)] ?_ 192 chunkX5 chunkY5 40639 chunkChecked5
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill4

  -- Chunk 6: 252 search states, depth 37.
  have chunkChecked6 : Erdos1052ElevenFourFast.search [] 192 chunkX6 chunkY6 524287 = true := by
    decide +kernel
  have chunkKill6 :
      St P chunkX6 chunkY6 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX6 chunkY6 524287 chunkChecked6
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 7: 383 search states, depth 40.
  have chunkChecked7 : Erdos1052ElevenFourFast.search [(chunkX6, chunkY6, 524287)] 192 chunkX7 chunkY7 262111 = true := by
    decide +kernel
  have chunkKill7 :
      St P chunkX7 chunkY7 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX6, chunkY6, 524287)] ?_ 192 chunkX7 chunkY7 262111 chunkChecked7
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill6

  -- Chunk 8: 312 search states, depth 31.
  have chunkChecked8 : Erdos1052ElevenFourFast.search [(chunkX7, chunkY7, 262111)] 192 chunkX8 chunkY8 94207 = true := by
    decide +kernel
  have chunkKill8 :
      St P chunkX8 chunkY8 94207 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX7, chunkY7, 262111)] ?_ 192 chunkX8 chunkY8 94207 chunkChecked8
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill7

  -- Chunk 9: 298 search states, depth 25.
  have chunkChecked9 : Erdos1052ElevenFourFast.search [] 192 chunkX9 chunkY9 131071 = true := by
    decide +kernel
  have chunkKill9 :
      St P chunkX9 chunkY9 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX9 chunkY9 131071 chunkChecked9
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 10: 340 search states, depth 21.
  have chunkChecked10 : Erdos1052ElevenFourFast.search [] 192 chunkX10 chunkY10 40639 = true := by
    decide +kernel
  have chunkKill10 :
      St P chunkX10 chunkY10 40639 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX10 chunkY10 40639 chunkChecked10
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 11: 273 search states, depth 39.
  have chunkChecked11 : Erdos1052ElevenFourFast.search [(chunkX10, chunkY10, 40639)] 192 chunkX11 chunkY11 20479 = true := by
    decide +kernel
  have chunkKill11 :
      St P chunkX11 chunkY11 20479 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX10, chunkY10, 40639)] ?_ 192 chunkX11 chunkY11 20479 chunkChecked11
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill10

  -- Chunk 12: 387 search states, depth 33.
  have chunkChecked12 : Erdos1052ElevenFourFast.search [(chunkX9, chunkY9, 131071), (chunkX11, chunkY11, 20479)] 192 chunkX12 chunkY12 15319 = true := by
    decide +kernel
  have chunkKill12 :
      St P chunkX12 chunkY12 15319 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX9, chunkY9, 131071), (chunkX11, chunkY11, 20479)] ?_ 192 chunkX12 chunkY12 15319 chunkChecked12
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill9
    · exact chunkKill11

  -- Chunk 13: 279 search states, depth 25.
  have chunkChecked13 : Erdos1052ElevenFourFast.search [] 192 chunkX13 chunkY13 94207 = true := by
    decide +kernel
  have chunkKill13 :
      St P chunkX13 chunkY13 94207 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX13 chunkY13 94207 chunkChecked13
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 14: 268 search states, depth 23.
  have chunkChecked14 : Erdos1052ElevenFourFast.search [] 192 chunkX14 chunkY14 12050431 = true := by
    decide +kernel
  have chunkKill14 :
      St P chunkX14 chunkY14 12050431 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX14 chunkY14 12050431 chunkChecked14
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 15: 277 search states, depth 34.
  have chunkChecked15 : Erdos1052ElevenFourFast.search [(chunkX14, chunkY14, 12050431)] 192 chunkX15 chunkY15 262111 = true := by
    decide +kernel
  have chunkKill15 :
      St P chunkX15 chunkY15 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX14, chunkY14, 12050431)] ?_ 192 chunkX15 chunkY15 262111 chunkChecked15
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill14

  -- Chunk 16: 312 search states, depth 29.
  have chunkChecked16 : Erdos1052ElevenFourFast.search [(chunkX15, chunkY15, 262111)] 192 chunkX16 chunkY16 1471 = true := by
    decide +kernel
  have chunkKill16 :
      St P chunkX16 chunkY16 1471 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX15, chunkY15, 262111)] ?_ 192 chunkX16 chunkY16 1471 chunkChecked16
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill15

  -- Chunk 17: 352 search states, depth 33.
  have chunkChecked17 : Erdos1052ElevenFourFast.search [(chunkX13, chunkY13, 94207), (chunkX16, chunkY16, 1471)] 192 chunkX17 chunkY17 761 = true := by
    decide +kernel
  have chunkKill17 :
      St P chunkX17 chunkY17 761 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX13, chunkY13, 94207), (chunkX16, chunkY16, 1471)] ?_ 192 chunkX17 chunkY17 761 chunkChecked17
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill13
    · exact chunkKill16

  -- Chunk 18: 392 search states, depth 51.
  have chunkChecked18 : Erdos1052ElevenFourFast.search [(chunkX5, chunkY5, 40639), (chunkX8, chunkY8, 94207), (chunkX12, chunkY12, 15319), (chunkX17, chunkY17, 761)] 192 chunkX18 chunkY18 367 = true := by
    decide +kernel
  have chunkKill18 :
      St P chunkX18 chunkY18 367 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX5, chunkY5, 40639), (chunkX8, chunkY8, 94207), (chunkX12, chunkY12, 15319), (chunkX17, chunkY17, 761)] ?_ 192 chunkX18 chunkY18 367 chunkChecked18
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill5
    · exact chunkKill8
    · exact chunkKill12
    · exact chunkKill17

  -- Chunk 19: 411 search states, depth 38.
  have chunkChecked19 : Erdos1052ElevenFourFast.search [] 192 chunkX19 chunkY19 191 = true := by
    decide +kernel
  have chunkKill19 :
      St P chunkX19 chunkY19 191 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX19 chunkY19 191 chunkChecked19
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 20: 296 search states, depth 21.
  have chunkChecked20 : Erdos1052ElevenFourFast.search [] 192 chunkX20 chunkY20 770047 = true := by
    decide +kernel
  have chunkKill20 :
      St P chunkX20 chunkY20 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX20 chunkY20 770047 chunkChecked20
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 21: 343 search states, depth 22.
  have chunkChecked21 : Erdos1052ElevenFourFast.search [(chunkX20, chunkY20, 770047)] 192 chunkX21 chunkY21 126943 = true := by
    decide +kernel
  have chunkKill21 :
      St P chunkX21 chunkY21 126943 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX20, chunkY20, 770047)] ?_ 192 chunkX21 chunkY21 126943 chunkChecked21
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill20

  -- Chunk 22: 424 search states, depth 46.
  have chunkChecked22 : Erdos1052ElevenFourFast.search [] 192 chunkX22 chunkY22 120319 = true := by
    decide +kernel
  have chunkKill22 :
      St P chunkX22 chunkY22 120319 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX22 chunkY22 120319 chunkChecked22
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 23: 251 search states, depth 34.
  have chunkChecked23 : Erdos1052ElevenFourFast.search [] 192 chunkX23 chunkY23 18047 = true := by
    decide +kernel
  have chunkKill23 :
      St P chunkX23 chunkY23 18047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX23 chunkY23 18047 chunkChecked23
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 24: 254 search states, depth 18.
  have chunkChecked24 : Erdos1052ElevenFourFast.search [] 192 chunkX24 chunkY24 770047 = true := by
    decide +kernel
  have chunkKill24 :
      St P chunkX24 chunkY24 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX24 chunkY24 770047 chunkChecked24
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 25: 377 search states, depth 28.
  have chunkChecked25 : Erdos1052ElevenFourFast.search [(chunkX24, chunkY24, 770047)] 192 chunkX25 chunkY25 245747 = true := by
    decide +kernel
  have chunkKill25 :
      St P chunkX25 chunkY25 245747 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX24, chunkY24, 770047)] ?_ 192 chunkX25 chunkY25 245747 chunkChecked25
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill24

  -- Chunk 26: 258 search states, depth 23.
  have chunkChecked26 : Erdos1052ElevenFourFast.search [] 192 chunkX26 chunkY26 144383 = true := by
    decide +kernel
  have chunkKill26 :
      St P chunkX26 chunkY26 144383 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX26 chunkY26 144383 chunkChecked26
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 27: 280 search states, depth 29.
  have chunkChecked27 : Erdos1052ElevenFourFast.search [(chunkX25, chunkY25, 245747), (chunkX26, chunkY26, 144383)] 192 chunkX27 chunkY27 20479 = true := by
    decide +kernel
  have chunkKill27 :
      St P chunkX27 chunkY27 20479 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX25, chunkY25, 245747), (chunkX26, chunkY26, 144383)] ?_ 192 chunkX27 chunkY27 20479 chunkChecked27
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill25
    · exact chunkKill26

  -- Chunk 28: 261 search states, depth 25.
  have chunkChecked28 : Erdos1052ElevenFourFast.search [] 192 chunkX28 chunkY28 327619 = true := by
    decide +kernel
  have chunkKill28 :
      St P chunkX28 chunkY28 327619 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX28 chunkY28 327619 chunkChecked28
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 29: 298 search states, depth 25.
  have chunkChecked29 : Erdos1052ElevenFourFast.search [] 192 chunkX29 chunkY29 2031103 = true := by
    decide +kernel
  have chunkKill29 :
      St P chunkX29 chunkY29 2031103 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX29 chunkY29 2031103 chunkChecked29
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 30: 256 search states, depth 18.
  have chunkChecked30 : Erdos1052ElevenFourFast.search [] 192 chunkX30 chunkY30 1048573 = true := by
    decide +kernel
  have chunkKill30 :
      St P chunkX30 chunkY30 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX30 chunkY30 1048573 chunkChecked30
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 31: 293 search states, depth 31.
  have chunkChecked31 : Erdos1052ElevenFourFast.search [(chunkX29, chunkY29, 2031103), (chunkX30, chunkY30, 1048573)] 192 chunkX31 chunkY31 524287 = true := by
    decide +kernel
  have chunkKill31 :
      St P chunkX31 chunkY31 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX29, chunkY29, 2031103), (chunkX30, chunkY30, 1048573)] ?_ 192 chunkX31 chunkY31 524287 chunkChecked31
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill29
    · exact chunkKill30

  -- Chunk 32: 443 search states, depth 21.
  have chunkChecked32 : Erdos1052ElevenFourFast.search [] 192 chunkX32 chunkY32 770047 = true := by
    decide +kernel
  have chunkKill32 :
      St P chunkX32 chunkY32 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX32 chunkY32 770047 chunkChecked32
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 33: 443 search states, depth 26.
  have chunkChecked33 : Erdos1052ElevenFourFast.search [(chunkX32, chunkY32, 770047)] 192 chunkX33 chunkY33 393143 = true := by
    decide +kernel
  have chunkKill33 :
      St P chunkX33 chunkY33 393143 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX32, chunkY32, 770047)] ?_ 192 chunkX33 chunkY33 393143 chunkChecked33
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill32

  -- Chunk 34: 283 search states, depth 31.
  have chunkChecked34 : Erdos1052ElevenFourFast.search [(chunkX28, chunkY28, 327619), (chunkX31, chunkY31, 524287), (chunkX33, chunkY33, 393143)] 192 chunkX34 chunkY34 144383 = true := by
    decide +kernel
  have chunkKill34 :
      St P chunkX34 chunkY34 144383 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX28, chunkY28, 327619), (chunkX31, chunkY31, 524287), (chunkX33, chunkY33, 393143)] ?_ 192 chunkX34 chunkY34 144383 chunkChecked34
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill28
    · exact chunkKill31
    · exact chunkKill33

  -- Chunk 35: 290 search states, depth 25.
  have chunkChecked35 : Erdos1052ElevenFourFast.search [] 192 chunkX35 chunkY35 262111 = true := by
    decide +kernel
  have chunkKill35 :
      St P chunkX35 chunkY35 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX35 chunkY35 262111 chunkChecked35
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 36: 369 search states, depth 34.
  have chunkChecked36 : Erdos1052ElevenFourFast.search [] 192 chunkX36 chunkY36 1048447 = true := by
    decide +kernel
  have chunkKill36 :
      St P chunkX36 chunkY36 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX36 chunkY36 1048447 chunkChecked36
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 37: 309 search states, depth 41.
  have chunkChecked37 : Erdos1052ElevenFourFast.search [] 192 chunkX37 chunkY37 2031103 = true := by
    decide +kernel
  have chunkKill37 :
      St P chunkX37 chunkY37 2031103 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX37 chunkY37 2031103 chunkChecked37
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 38: 279 search states, depth 19.
  have chunkChecked38 : Erdos1052ElevenFourFast.search [] 192 chunkX38 chunkY38 2096893 = true := by
    decide +kernel
  have chunkKill38 :
      St P chunkX38 chunkY38 2096893 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX38 chunkY38 2096893 chunkChecked38
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 39: 318 search states, depth 24.
  have chunkChecked39 : Erdos1052ElevenFourFast.search [(chunkX37, chunkY37, 2031103), (chunkX38, chunkY38, 2096893)] 192 chunkX39 chunkY39 1048573 = true := by
    decide +kernel
  have chunkKill39 :
      St P chunkX39 chunkY39 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX37, chunkY37, 2031103), (chunkX38, chunkY38, 2096893)] ?_ 192 chunkX39 chunkY39 1048573 chunkChecked39
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill37
    · exact chunkKill38

  -- Chunk 40: 467 search states, depth 43.
  have chunkChecked40 : Erdos1052ElevenFourFast.search [(chunkX36, chunkY36, 1048447), (chunkX39, chunkY39, 1048573)] 192 chunkX40 chunkY40 262111 = true := by
    decide +kernel
  have chunkKill40 :
      St P chunkX40 chunkY40 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX36, chunkY36, 1048447), (chunkX39, chunkY39, 1048573)] ?_ 192 chunkX40 chunkY40 262111 chunkChecked40
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill36
    · exact chunkKill39

  -- Chunk 41: 262 search states, depth 22.
  have chunkChecked41 : Erdos1052ElevenFourFast.search [] 192 chunkX41 chunkY41 288751 = true := by
    decide +kernel
  have chunkKill41 :
      St P chunkX41 chunkY41 288751 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX41 chunkY41 288751 chunkChecked41
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 42: 265 search states, depth 31.
  have chunkChecked42 : Erdos1052ElevenFourFast.search [(chunkX35, chunkY35, 262111), (chunkX40, chunkY40, 262111), (chunkX41, chunkY41, 288751)] 192 chunkX42 chunkY42 81919 = true := by
    decide +kernel
  have chunkKill42 :
      St P chunkX42 chunkY42 81919 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX35, chunkY35, 262111), (chunkX40, chunkY40, 262111), (chunkX41, chunkY41, 288751)] ?_ 192 chunkX42 chunkY42 81919 chunkChecked42
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill35
    · exact chunkKill40
    · exact chunkKill41

  -- Chunk 43: 324 search states, depth 23.
  have chunkChecked43 : Erdos1052ElevenFourFast.search [] 192 chunkX43 chunkY43 1965983 = true := by
    decide +kernel
  have chunkKill43 :
      St P chunkX43 chunkY43 1965983 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX43 chunkY43 1965983 chunkChecked43
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 44: 261 search states, depth 22.
  have chunkChecked44 : Erdos1052ElevenFourFast.search [] 192 chunkX44 chunkY44 16248703 = true := by
    decide +kernel
  have chunkKill44 :
      St P chunkX44 chunkY44 16248703 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX44 chunkY44 16248703 chunkChecked44
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 45: 261 search states, depth 24.
  have chunkChecked45 : Erdos1052ElevenFourFast.search [] 192 chunkX45 chunkY45 3145721 = true := by
    decide +kernel
  have chunkKill45 :
      St P chunkX45 chunkY45 3145721 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX45 chunkY45 3145721 chunkChecked45
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 46: 328 search states, depth 22.
  have chunkChecked46 : Erdos1052ElevenFourFast.search [(chunkX44, chunkY44, 16248703), (chunkX45, chunkY45, 3145721)] 192 chunkX46 chunkY46 1965983 = true := by
    decide +kernel
  have chunkKill46 :
      St P chunkX46 chunkY46 1965983 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX44, chunkY44, 16248703), (chunkX45, chunkY45, 3145721)] ?_ 192 chunkX46 chunkY46 1965983 chunkChecked46
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill44
    · exact chunkKill45

  -- Chunk 47: 375 search states, depth 34.
  have chunkChecked47 : Erdos1052ElevenFourFast.search [] 192 chunkX47 chunkY47 1155071 = true := by
    decide +kernel
  have chunkKill47 :
      St P chunkX47 chunkY47 1155071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX47 chunkY47 1155071 chunkChecked47
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 48: 296 search states, depth 36.
  have chunkChecked48 : Erdos1052ElevenFourFast.search [(chunkX46, chunkY46, 1965983), (chunkX47, chunkY47, 1155071)] 192 chunkX48 chunkY48 1048447 = true := by
    decide +kernel
  have chunkKill48 :
      St P chunkX48 chunkY48 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX46, chunkY46, 1965983), (chunkX47, chunkY47, 1155071)] ?_ 192 chunkX48 chunkY48 1048447 chunkChecked48
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill46
    · exact chunkKill47

  -- Chunk 49: 251 search states, depth 23.
  have chunkChecked49 : Erdos1052ElevenFourFast.search [] 192 chunkX49 chunkY49 770047 = true := by
    decide +kernel
  have chunkKill49 :
      St P chunkX49 chunkY49 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX49 chunkY49 770047 chunkChecked49
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 50: 349 search states, depth 33.
  have chunkChecked50 : Erdos1052ElevenFourFast.search [(chunkX43, chunkY43, 1965983), (chunkX48, chunkY48, 1048447), (chunkX49, chunkY49, 770047)] 192 chunkX50 chunkY50 262111 = true := by
    decide +kernel
  have chunkKill50 :
      St P chunkX50 chunkY50 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX43, chunkY43, 1965983), (chunkX48, chunkY48, 1048447), (chunkX49, chunkY49, 770047)] ?_ 192 chunkX50 chunkY50 262111 chunkChecked50
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill43
    · exact chunkKill48
    · exact chunkKill49

  -- Chunk 51: 289 search states, depth 20.
  have chunkChecked51 : Erdos1052ElevenFourFast.search [] 192 chunkX51 chunkY51 288767 = true := by
    decide +kernel
  have chunkKill51 :
      St P chunkX51 chunkY51 288767 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX51 chunkY51 288767 chunkChecked51
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 52: 351 search states, depth 21.
  have chunkChecked52 : Erdos1052ElevenFourFast.search [(chunkX51, chunkY51, 288767)] 192 chunkX52 chunkY52 245747 = true := by
    decide +kernel
  have chunkKill52 :
      St P chunkX52 chunkY52 245747 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX51, chunkY51, 288767)] ?_ 192 chunkX52 chunkY52 245747 chunkChecked52
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill51

  -- Chunk 53: 259 search states, depth 30.
  have chunkChecked53 : Erdos1052ElevenFourFast.search [(chunkX52, chunkY52, 245747)] 192 chunkX53 chunkY53 144383 = true := by
    decide +kernel
  have chunkKill53 :
      St P chunkX53 chunkY53 144383 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX52, chunkY52, 245747)] ?_ 192 chunkX53 chunkY53 144383 chunkChecked53
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill52

  -- Chunk 54: 264 search states, depth 31.
  have chunkChecked54 : Erdos1052ElevenFourFast.search [] 192 chunkX54 chunkY54 1048447 = true := by
    decide +kernel
  have chunkKill54 :
      St P chunkX54 chunkY54 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX54 chunkY54 1048447 chunkChecked54
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 55: 402 search states, depth 35.
  have chunkChecked55 : Erdos1052ElevenFourFast.search [(chunkX54, chunkY54, 1048447)] 192 chunkX55 chunkY55 524287 = true := by
    decide +kernel
  have chunkKill55 :
      St P chunkX55 chunkY55 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX54, chunkY54, 1048447)] ?_ 192 chunkX55 chunkY55 524287 chunkChecked55
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill54

  -- Chunk 56: 290 search states, depth 45.
  have chunkChecked56 : Erdos1052ElevenFourFast.search [] 192 chunkX56 chunkY56 770047 = true := by
    decide +kernel
  have chunkKill56 :
      St P chunkX56 chunkY56 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX56 chunkY56 770047 chunkChecked56
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 57: 393 search states, depth 36.
  have chunkChecked57 : Erdos1052ElevenFourFast.search [(chunkX56, chunkY56, 770047)] 192 chunkX57 chunkY57 262111 = true := by
    decide +kernel
  have chunkKill57 :
      St P chunkX57 chunkY57 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX56, chunkY56, 770047)] ?_ 192 chunkX57 chunkY57 262111 chunkChecked57
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill56

  -- Chunk 58: 280 search states, depth 21.
  have chunkChecked58 : Erdos1052ElevenFourFast.search [] 192 chunkX58 chunkY58 786431 = true := by
    decide +kernel
  have chunkKill58 :
      St P chunkX58 chunkY58 786431 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX58 chunkY58 786431 chunkChecked58
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 59: 274 search states, depth 20.
  have chunkChecked59 : Erdos1052ElevenFourFast.search [(chunkX58, chunkY58, 786431)] 192 chunkX59 chunkY59 524287 = true := by
    decide +kernel
  have chunkKill59 :
      St P chunkX59 chunkY59 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX58, chunkY58, 786431)] ?_ 192 chunkX59 chunkY59 524287 chunkChecked59
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill58

  -- Chunk 60: 392 search states, depth 23.
  have chunkChecked60 : Erdos1052ElevenFourFast.search [(chunkX59, chunkY59, 524287)] 192 chunkX60 chunkY60 288767 = true := by
    decide +kernel
  have chunkKill60 :
      St P chunkX60 chunkY60 288767 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX59, chunkY59, 524287)] ?_ 192 chunkX60 chunkY60 288767 chunkChecked60
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill59

  -- Chunk 61: 263 search states, depth 17.
  have chunkChecked61 : Erdos1052ElevenFourFast.search [] 192 chunkX61 chunkY61 770047 = true := by
    decide +kernel
  have chunkKill61 :
      St P chunkX61 chunkY61 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX61 chunkY61 770047 chunkChecked61
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 62: 311 search states, depth 25.
  have chunkChecked62 : Erdos1052ElevenFourFast.search [(chunkX55, chunkY55, 524287), (chunkX57, chunkY57, 262111), (chunkX60, chunkY60, 288767), (chunkX61, chunkY61, 770047)] 192 chunkX62 chunkY62 144383 = true := by
    decide +kernel
  have chunkKill62 :
      St P chunkX62 chunkY62 144383 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX55, chunkY55, 524287), (chunkX57, chunkY57, 262111), (chunkX60, chunkY60, 288767), (chunkX61, chunkY61, 770047)] ?_ 192 chunkX62 chunkY62 144383 chunkChecked62
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill55
    · exact chunkKill57
    · exact chunkKill60
    · exact chunkKill61

  -- Chunk 63: 262 search states, depth 19.
  have chunkChecked63 : Erdos1052ElevenFourFast.search [] 192 chunkX63 chunkY63 245747 = true := by
    decide +kernel
  have chunkKill63 :
      St P chunkX63 chunkY63 245747 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX63 chunkY63 245747 chunkChecked63
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 64: 251 search states, depth 22.
  have chunkChecked64 : Erdos1052ElevenFourFast.search [(chunkX63, chunkY63, 245747)] 192 chunkX64 chunkY64 144383 = true := by
    decide +kernel
  have chunkKill64 :
      St P chunkX64 chunkY64 144383 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX63, chunkY63, 245747)] ?_ 192 chunkX64 chunkY64 144383 chunkChecked64
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill63

  -- Chunk 65: 311 search states, depth 28.
  have chunkChecked65 : Erdos1052ElevenFourFast.search [] 192 chunkX65 chunkY65 524287 = true := by
    decide +kernel
  have chunkKill65 :
      St P chunkX65 chunkY65 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX65 chunkY65 524287 chunkChecked65
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 66: 251 search states, depth 28.
  have chunkChecked66 : Erdos1052ElevenFourFast.search [] 192 chunkX66 chunkY66 524221 = true := by
    decide +kernel
  have chunkKill66 :
      St P chunkX66 chunkY66 524221 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX66 chunkY66 524221 chunkChecked66
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 67: 260 search states, depth 35.
  have chunkChecked67 : Erdos1052ElevenFourFast.search [] 192 chunkX67 chunkY67 1048447 = true := by
    decide +kernel
  have chunkKill67 :
      St P chunkX67 chunkY67 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX67 chunkY67 1048447 chunkChecked67
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 68: 311 search states, depth 21.
  have chunkChecked68 : Erdos1052ElevenFourFast.search [] 192 chunkX68 chunkY68 1048447 = true := by
    decide +kernel
  have chunkKill68 :
      St P chunkX68 chunkY68 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX68 chunkY68 1048447 chunkChecked68
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 69: 257 search states, depth 18.
  have chunkChecked69 : Erdos1052ElevenFourFast.search [(chunkX67, chunkY67, 1048447), (chunkX68, chunkY68, 1048447)] 192 chunkX69 chunkY69 524287 = true := by
    decide +kernel
  have chunkKill69 :
      St P chunkX69 chunkY69 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX67, chunkY67, 1048447), (chunkX68, chunkY68, 1048447)] ?_ 192 chunkX69 chunkY69 524287 chunkChecked69
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill67
    · exact chunkKill68

  -- Chunk 70: 301 search states, depth 33.
  have chunkChecked70 : Erdos1052ElevenFourFast.search [] 192 chunkX70 chunkY70 524287 = true := by
    decide +kernel
  have chunkKill70 :
      St P chunkX70 chunkY70 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX70 chunkY70 524287 chunkChecked70
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 71: 362 search states, depth 42.
  have chunkChecked71 : Erdos1052ElevenFourFast.search [] 192 chunkX71 chunkY71 1048573 = true := by
    decide +kernel
  have chunkKill71 :
      St P chunkX71 chunkY71 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX71 chunkY71 1048573 chunkChecked71
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 72: 291 search states, depth 24.
  have chunkChecked72 : Erdos1052ElevenFourFast.search [] 192 chunkX72 chunkY72 770047 = true := by
    decide +kernel
  have chunkKill72 :
      St P chunkX72 chunkY72 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX72 chunkY72 770047 chunkChecked72
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 73: 286 search states, depth 23.
  have chunkChecked73 : Erdos1052ElevenFourFast.search [] 192 chunkX73 chunkY73 770047 = true := by
    decide +kernel
  have chunkKill73 :
      St P chunkX73 chunkY73 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX73 chunkY73 770047 chunkChecked73
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 74: 262 search states, depth 19.
  have chunkChecked74 : Erdos1052ElevenFourFast.search [(chunkX73, chunkY73, 770047)] 192 chunkX74 chunkY74 524287 = true := by
    decide +kernel
  have chunkKill74 :
      St P chunkX74 chunkY74 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX73, chunkY73, 770047)] ?_ 192 chunkX74 chunkY74 524287 chunkChecked74
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill73

  -- Chunk 75: 251 search states, depth 16.
  have chunkChecked75 : Erdos1052ElevenFourFast.search [] 192 chunkX75 chunkY75 262111 = true := by
    decide +kernel
  have chunkKill75 :
      St P chunkX75 chunkY75 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX75 chunkY75 262111 chunkChecked75
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 76: 365 search states, depth 29.
  have chunkChecked76 : Erdos1052ElevenFourFast.search [(chunkX70, chunkY70, 524287), (chunkX71, chunkY71, 1048573), (chunkX72, chunkY72, 770047), (chunkX74, chunkY74, 524287), (chunkX75, chunkY75, 262111)] 192 chunkX76 chunkY76 120319 = true := by
    decide +kernel
  have chunkKill76 :
      St P chunkX76 chunkY76 120319 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX70, chunkY70, 524287), (chunkX71, chunkY71, 1048573), (chunkX72, chunkY72, 770047), (chunkX74, chunkY74, 524287), (chunkX75, chunkY75, 262111)] ?_ 192 chunkX76 chunkY76 120319 chunkChecked76
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill70
    · exact chunkKill71
    · exact chunkKill72
    · exact chunkKill74
    · exact chunkKill75

  -- Chunk 77: 254 search states, depth 19.
  have chunkChecked77 : Erdos1052ElevenFourFast.search [] 192 chunkX77 chunkY77 131071 = true := by
    decide +kernel
  have chunkKill77 :
      St P chunkX77 chunkY77 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX77 chunkY77 131071 chunkChecked77
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 78: 340 search states, depth 23.
  have chunkChecked78 : Erdos1052ElevenFourFast.search [(chunkX65, chunkY65, 524287), (chunkX66, chunkY66, 524221), (chunkX69, chunkY69, 524287), (chunkX76, chunkY76, 120319), (chunkX77, chunkY77, 131071)] 192 chunkX78 chunkY78 81919 = true := by
    decide +kernel
  have chunkKill78 :
      St P chunkX78 chunkY78 81919 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX65, chunkY65, 524287), (chunkX66, chunkY66, 524221), (chunkX69, chunkY69, 524287), (chunkX76, chunkY76, 120319), (chunkX77, chunkY77, 131071)] ?_ 192 chunkX78 chunkY78 81919 chunkChecked78
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill65
    · exact chunkKill66
    · exact chunkKill69
    · exact chunkKill76
    · exact chunkKill77

  -- Chunk 79: 268 search states, depth 23.
  have chunkChecked79 : Erdos1052ElevenFourFast.search [] 192 chunkX79 chunkY79 81919 = true := by
    decide +kernel
  have chunkKill79 :
      St P chunkX79 chunkY79 81919 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX79 chunkY79 81919 chunkChecked79
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 80: 294 search states, depth 35.
  have chunkChecked80 : Erdos1052ElevenFourFast.search [(chunkX34, chunkY34, 144383), (chunkX42, chunkY42, 81919), (chunkX50, chunkY50, 262111), (chunkX53, chunkY53, 144383), (chunkX62, chunkY62, 144383), (chunkX64, chunkY64, 144383), (chunkX78, chunkY78, 81919), (chunkX79, chunkY79, 81919)] 192 chunkX80 chunkY80 15359 = true := by
    decide +kernel
  have chunkKill80 :
      St P chunkX80 chunkY80 15359 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX34, chunkY34, 144383), (chunkX42, chunkY42, 81919), (chunkX50, chunkY50, 262111), (chunkX53, chunkY53, 144383), (chunkX62, chunkY62, 144383), (chunkX64, chunkY64, 144383), (chunkX78, chunkY78, 81919), (chunkX79, chunkY79, 81919)] ?_ 192 chunkX80 chunkY80 15359 chunkChecked80
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill34
    · exact chunkKill42
    · exact chunkKill50
    · exact chunkKill53
    · exact chunkKill62
    · exact chunkKill64
    · exact chunkKill78
    · exact chunkKill79

  -- Chunk 81: 261 search states, depth 28.
  have chunkChecked81 : Erdos1052ElevenFourFast.search [] 192 chunkX81 chunkY81 131071 = true := by
    decide +kernel
  have chunkKill81 :
      St P chunkX81 chunkY81 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX81 chunkY81 131071 chunkChecked81
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 82: 305 search states, depth 25.
  have chunkChecked82 : Erdos1052ElevenFourFast.search [] 192 chunkX82 chunkY82 131071 = true := by
    decide +kernel
  have chunkKill82 :
      St P chunkX82 chunkY82 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX82 chunkY82 131071 chunkChecked82
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 83: 467 search states, depth 27.
  have chunkChecked83 : Erdos1052ElevenFourFast.search [] 192 chunkX83 chunkY83 23311 = true := by
    decide +kernel
  have chunkKill83 :
      St P chunkX83 chunkY83 23311 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX83 chunkY83 23311 chunkChecked83
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 84: 252 search states, depth 28.
  have chunkChecked84 : Erdos1052ElevenFourFast.search [(chunkX81, chunkY81, 131071), (chunkX82, chunkY82, 131071), (chunkX83, chunkY83, 23311)] 192 chunkX84 chunkY84 8191 = true := by
    decide +kernel
  have chunkKill84 :
      St P chunkX84 chunkY84 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX81, chunkY81, 131071), (chunkX82, chunkY82, 131071), (chunkX83, chunkY83, 23311)] ?_ 192 chunkX84 chunkY84 8191 chunkChecked84
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill81
    · exact chunkKill82
    · exact chunkKill83

  -- Chunk 85: 277 search states, depth 55.
  have chunkChecked85 : Erdos1052ElevenFourFast.search [] 192 chunkX85 chunkY85 15359 = true := by
    decide +kernel
  have chunkKill85 :
      St P chunkX85 chunkY85 15359 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX85 chunkY85 15359 chunkChecked85
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 86: 263 search states, depth 36.
  have chunkChecked86 : Erdos1052ElevenFourFast.search [] 192 chunkX86 chunkY86 16252861 = true := by
    decide +kernel
  have chunkKill86 :
      St P chunkX86 chunkY86 16252861 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX86 chunkY86 16252861 chunkChecked86
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 87: 258 search states, depth 26.
  have chunkChecked87 : Erdos1052ElevenFourFast.search [(chunkX86, chunkY86, 16252861)] 192 chunkX87 chunkY87 253951 = true := by
    decide +kernel
  have chunkKill87 :
      St P chunkX87 chunkY87 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX86, chunkY86, 16252861)] ?_ 192 chunkX87 chunkY87 253951 chunkChecked87
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill86

  -- Chunk 88: 251 search states, depth 34.
  have chunkChecked88 : Erdos1052ElevenFourFast.search [] 192 chunkX88 chunkY88 10485751 = true := by
    decide +kernel
  have chunkKill88 :
      St P chunkX88 chunkY88 10485751 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX88 chunkY88 10485751 chunkChecked88
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 89: 385 search states, depth 25.
  have chunkChecked89 : Erdos1052ElevenFourFast.search [(chunkX88, chunkY88, 10485751)] 192 chunkX89 chunkY89 745951 = true := by
    decide +kernel
  have chunkKill89 :
      St P chunkX89 chunkY89 745951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX88, chunkY88, 10485751)] ?_ 192 chunkX89 chunkY89 745951 chunkChecked89
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill88

  -- Chunk 90: 353 search states, depth 29.
  have chunkChecked90 : Erdos1052ElevenFourFast.search [(chunkX89, chunkY89, 745951)] 192 chunkX90 chunkY90 131071 = true := by
    decide +kernel
  have chunkKill90 :
      St P chunkX90 chunkY90 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX89, chunkY89, 745951)] ?_ 192 chunkX90 chunkY90 131071 chunkChecked90
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill89

  -- Chunk 91: 341 search states, depth 21.
  have chunkChecked91 : Erdos1052ElevenFourFast.search [] 192 chunkX91 chunkY91 39679 = true := by
    decide +kernel
  have chunkKill91 :
      St P chunkX91 chunkY91 39679 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX91 chunkY91 39679 chunkChecked91
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 92: 263 search states, depth 22.
  have chunkChecked92 : Erdos1052ElevenFourFast.search [] 192 chunkX92 chunkY92 23311 = true := by
    decide +kernel
  have chunkKill92 :
      St P chunkX92 chunkY92 23311 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX92 chunkY92 23311 chunkChecked92
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 93: 350 search states, depth 28.
  have chunkChecked93 : Erdos1052ElevenFourFast.search [(chunkX87, chunkY87, 253951), (chunkX90, chunkY90, 131071), (chunkX91, chunkY91, 39679), (chunkX92, chunkY92, 23311)] 192 chunkX93 chunkY93 16381 = true := by
    decide +kernel
  have chunkKill93 :
      St P chunkX93 chunkY93 16381 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX87, chunkY87, 253951), (chunkX90, chunkY90, 131071), (chunkX91, chunkY91, 39679), (chunkX92, chunkY92, 23311)] ?_ 192 chunkX93 chunkY93 16381 chunkChecked93
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill87
    · exact chunkKill90
    · exact chunkKill91
    · exact chunkKill92

  -- Chunk 94: 277 search states, depth 29.
  have chunkChecked94 : Erdos1052ElevenFourFast.search [] 192 chunkX94 chunkY94 8191 = true := by
    decide +kernel
  have chunkKill94 :
      St P chunkX94 chunkY94 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX94 chunkY94 8191 chunkChecked94
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 95: 338 search states, depth 32.
  have chunkChecked95 : Erdos1052ElevenFourFast.search [(chunkX84, chunkY84, 8191), (chunkX85, chunkY85, 15359), (chunkX93, chunkY93, 16381), (chunkX94, chunkY94, 8191)] 192 chunkX95 chunkY95 5119 = true := by
    decide +kernel
  have chunkKill95 :
      St P chunkX95 chunkY95 5119 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX84, chunkY84, 8191), (chunkX85, chunkY85, 15359), (chunkX93, chunkY93, 16381), (chunkX94, chunkY94, 8191)] ?_ 192 chunkX95 chunkY95 5119 chunkChecked95
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill84
    · exact chunkKill85
    · exact chunkKill93
    · exact chunkKill94

  -- Chunk 96: 251 search states, depth 57.
  have chunkChecked96 : Erdos1052ElevenFourFast.search [(chunkX21, chunkY21, 126943), (chunkX22, chunkY22, 120319), (chunkX23, chunkY23, 18047), (chunkX27, chunkY27, 20479), (chunkX80, chunkY80, 15359), (chunkX95, chunkY95, 5119)] 192 chunkX96 chunkY96 383 = true := by
    decide +kernel
  have chunkKill96 :
      St P chunkX96 chunkY96 383 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX21, chunkY21, 126943), (chunkX22, chunkY22, 120319), (chunkX23, chunkY23, 18047), (chunkX27, chunkY27, 20479), (chunkX80, chunkY80, 15359), (chunkX95, chunkY95, 5119)] ?_ 192 chunkX96 chunkY96 383 chunkChecked96
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill21
    · exact chunkKill22
    · exact chunkKill23
    · exact chunkKill27
    · exact chunkKill80
    · exact chunkKill95

  -- Chunk 97: 294 search states, depth 26.
  have chunkChecked97 : Erdos1052ElevenFourFast.search [] 192 chunkX97 chunkY97 353 = true := by
    decide +kernel
  have chunkKill97 :
      St P chunkX97 chunkY97 353 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX97 chunkY97 353 chunkChecked97
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 98: 260 search states, depth 31.
  have chunkChecked98 : Erdos1052ElevenFourFast.search [] 192 chunkX98 chunkY98 5996527 = true := by
    decide +kernel
  have chunkKill98 :
      St P chunkX98 chunkY98 5996527 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX98 chunkY98 5996527 chunkChecked98
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 99: 285 search states, depth 28.
  have chunkChecked99 : Erdos1052ElevenFourFast.search [] 192 chunkX99 chunkY99 1310719 = true := by
    decide +kernel
  have chunkKill99 :
      St P chunkX99 chunkY99 1310719 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX99 chunkY99 1310719 chunkChecked99
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 100: 293 search states, depth 21.
  have chunkChecked100 : Erdos1052ElevenFourFast.search [] 192 chunkX100 chunkY100 786431 = true := by
    decide +kernel
  have chunkKill100 :
      St P chunkX100 chunkY100 786431 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX100 chunkY100 786431 chunkChecked100
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 101: 253 search states, depth 36.
  have chunkChecked101 : Erdos1052ElevenFourFast.search [] 192 chunkX101 chunkY101 1955839 = true := by
    decide +kernel
  have chunkKill101 :
      St P chunkX101 chunkY101 1955839 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX101 chunkY101 1955839 chunkChecked101
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 102: 340 search states, depth 49.
  have chunkChecked102 : Erdos1052ElevenFourFast.search [(chunkX101, chunkY101, 1955839)] 192 chunkX102 chunkY102 1048573 = true := by
    decide +kernel
  have chunkKill102 :
      St P chunkX102 chunkY102 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX101, chunkY101, 1955839)] ?_ 192 chunkX102 chunkY102 1048573 chunkChecked102
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill101

  -- Chunk 103: 312 search states, depth 19.
  have chunkChecked103 : Erdos1052ElevenFourFast.search [] 192 chunkX103 chunkY103 786431 = true := by
    decide +kernel
  have chunkKill103 :
      St P chunkX103 chunkY103 786431 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX103 chunkY103 786431 chunkChecked103
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 104: 291 search states, depth 43.
  have chunkChecked104 : Erdos1052ElevenFourFast.search [(chunkX102, chunkY102, 1048573), (chunkX103, chunkY103, 786431)] 192 chunkX104 chunkY104 499711 = true := by
    decide +kernel
  have chunkKill104 :
      St P chunkX104 chunkY104 499711 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX102, chunkY102, 1048573), (chunkX103, chunkY103, 786431)] ?_ 192 chunkX104 chunkY104 499711 chunkChecked104
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill102
    · exact chunkKill103

  -- Chunk 105: 412 search states, depth 30.
  have chunkChecked105 : Erdos1052ElevenFourFast.search [(chunkX98, chunkY98, 5996527), (chunkX99, chunkY99, 1310719), (chunkX100, chunkY100, 786431), (chunkX104, chunkY104, 499711)] 192 chunkX105 chunkY105 131071 = true := by
    decide +kernel
  have chunkKill105 :
      St P chunkX105 chunkY105 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX98, chunkY98, 5996527), (chunkX99, chunkY99, 1310719), (chunkX100, chunkY100, 786431), (chunkX104, chunkY104, 499711)] ?_ 192 chunkX105 chunkY105 131071 chunkChecked105
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill98
    · exact chunkKill99
    · exact chunkKill100
    · exact chunkKill104

  -- Chunk 106: 258 search states, depth 35.
  have chunkChecked106 : Erdos1052ElevenFourFast.search [] 192 chunkX106 chunkY106 8191 = true := by
    decide +kernel
  have chunkKill106 :
      St P chunkX106 chunkY106 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX106 chunkY106 8191 chunkChecked106
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 107: 289 search states, depth 26.
  have chunkChecked107 : Erdos1052ElevenFourFast.search [(chunkX106, chunkY106, 8191)] 192 chunkX107 chunkY107 1951 = true := by
    decide +kernel
  have chunkKill107 :
      St P chunkX107 chunkY107 1951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX106, chunkY106, 8191)] ?_ 192 chunkX107 chunkY107 1951 chunkChecked107
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill106

  -- Chunk 108: 262 search states, depth 26.
  have chunkChecked108 : Erdos1052ElevenFourFast.search [] 192 chunkX108 chunkY108 163819 = true := by
    decide +kernel
  have chunkKill108 :
      St P chunkX108 chunkY108 163819 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX108 chunkY108 163819 chunkChecked108
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 109: 252 search states, depth 34.
  have chunkChecked109 : Erdos1052ElevenFourFast.search [(chunkX108, chunkY108, 163819)] 192 chunkX109 chunkY109 9739 = true := by
    decide +kernel
  have chunkKill109 :
      St P chunkX109 chunkY109 9739 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX108, chunkY108, 163819)] ?_ 192 chunkX109 chunkY109 9739 chunkChecked109
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill108

  -- Chunk 110: 262 search states, depth 25.
  have chunkChecked110 : Erdos1052ElevenFourFast.search [] 192 chunkX110 chunkY110 16381 = true := by
    decide +kernel
  have chunkKill110 :
      St P chunkX110 chunkY110 16381 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX110 chunkY110 16381 chunkChecked110
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 111: 318 search states, depth 28.
  have chunkChecked111 : Erdos1052ElevenFourFast.search [] 192 chunkX111 chunkY111 15583 = true := by
    decide +kernel
  have chunkKill111 :
      St P chunkX111 chunkY111 15583 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX111 chunkY111 15583 chunkChecked111
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 112: 272 search states, depth 33.
  have chunkChecked112 : Erdos1052ElevenFourFast.search [] 192 chunkX112 chunkY112 38953 = true := by
    decide +kernel
  have chunkKill112 :
      St P chunkX112 chunkY112 38953 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX112 chunkY112 38953 chunkChecked112
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 113: 367 search states, depth 23.
  have chunkChecked113 : Erdos1052ElevenFourFast.search [(chunkX112, chunkY112, 38953)] 192 chunkX113 chunkY113 9739 = true := by
    decide +kernel
  have chunkKill113 :
      St P chunkX113 chunkY113 9739 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX112, chunkY112, 38953)] ?_ 192 chunkX113 chunkY113 9739 chunkChecked113
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill112

  -- Chunk 114: 285 search states, depth 21.
  have chunkChecked114 : Erdos1052ElevenFourFast.search [(chunkX113, chunkY113, 9739)] 192 chunkX114 chunkY114 6143 = true := by
    decide +kernel
  have chunkKill114 :
      St P chunkX114 chunkY114 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX113, chunkY113, 9739)] ?_ 192 chunkX114 chunkY114 6143 chunkChecked114
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill113

  -- Chunk 115: 474 search states, depth 35.
  have chunkChecked115 : Erdos1052ElevenFourFast.search [(chunkX109, chunkY109, 9739), (chunkX110, chunkY110, 16381), (chunkX111, chunkY111, 15583), (chunkX114, chunkY114, 6143)] 192 chunkX115 chunkY115 2297 = true := by
    decide +kernel
  have chunkKill115 :
      St P chunkX115 chunkY115 2297 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX109, chunkY109, 9739), (chunkX110, chunkY110, 16381), (chunkX111, chunkY111, 15583), (chunkX114, chunkY114, 6143)] ?_ 192 chunkX115 chunkY115 2297 chunkChecked115
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill109
    · exact chunkKill110
    · exact chunkKill111
    · exact chunkKill114

  -- Chunk 116: 283 search states, depth 29.
  have chunkChecked116 : Erdos1052ElevenFourFast.search [] 192 chunkX116 chunkY116 195967 = true := by
    decide +kernel
  have chunkKill116 :
      St P chunkX116 chunkY116 195967 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX116 chunkY116 195967 chunkChecked116
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 117: 307 search states, depth 39.
  have chunkChecked117 : Erdos1052ElevenFourFast.search [] 192 chunkX117 chunkY117 10471423 = true := by
    decide +kernel
  have chunkKill117 :
      St P chunkX117 chunkY117 10471423 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX117 chunkY117 10471423 chunkChecked117
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 118: 278 search states, depth 29.
  have chunkChecked118 : Erdos1052ElevenFourFast.search [] 192 chunkX118 chunkY118 16777183 = true := by
    decide +kernel
  have chunkKill118 :
      St P chunkX118 chunkY118 16777183 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX118 chunkY118 16777183 chunkChecked118
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 119: 339 search states, depth 36.
  have chunkChecked119 : Erdos1052ElevenFourFast.search [(chunkX117, chunkY117, 10471423), (chunkX118, chunkY118, 16777183)] 192 chunkX119 chunkY119 131071 = true := by
    decide +kernel
  have chunkKill119 :
      St P chunkX119 chunkY119 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX117, chunkY117, 10471423), (chunkX118, chunkY118, 16777183)] ?_ 192 chunkX119 chunkY119 131071 chunkChecked119
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill117
    · exact chunkKill118

  -- Chunk 120: 275 search states, depth 39.
  have chunkChecked120 : Erdos1052ElevenFourFast.search [] 192 chunkX120 chunkY120 40903 = true := by
    decide +kernel
  have chunkKill120 :
      St P chunkX120 chunkY120 40903 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX120 chunkY120 40903 chunkChecked120
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 121: 346 search states, depth 32.
  have chunkChecked121 : Erdos1052ElevenFourFast.search [] 192 chunkX121 chunkY121 1572607 = true := by
    decide +kernel
  have chunkKill121 :
      St P chunkX121 chunkY121 1572607 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX121 chunkY121 1572607 chunkChecked121
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 122: 265 search states, depth 22.
  have chunkChecked122 : Erdos1052ElevenFourFast.search [(chunkX121, chunkY121, 1572607)] 192 chunkX122 chunkY122 524287 = true := by
    decide +kernel
  have chunkKill122 :
      St P chunkX122 chunkY122 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX121, chunkY121, 1572607)] ?_ 192 chunkX122 chunkY122 524287 chunkChecked122
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill121

  -- Chunk 123: 403 search states, depth 39.
  have chunkChecked123 : Erdos1052ElevenFourFast.search [(chunkX122, chunkY122, 524287)] 192 chunkX123 chunkY123 8191 = true := by
    decide +kernel
  have chunkKill123 :
      St P chunkX123 chunkY123 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX122, chunkY122, 524287)] ?_ 192 chunkX123 chunkY123 8191 chunkChecked123
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill122

  -- Chunk 124: 299 search states, depth 22.
  have chunkChecked124 : Erdos1052ElevenFourFast.search [] 192 chunkX124 chunkY124 48991 = true := by
    decide +kernel
  have chunkKill124 :
      St P chunkX124 chunkY124 48991 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX124 chunkY124 48991 chunkChecked124
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 125: 407 search states, depth 31.
  have chunkChecked125 : Erdos1052ElevenFourFast.search [(chunkX116, chunkY116, 195967), (chunkX119, chunkY119, 131071), (chunkX120, chunkY120, 40903), (chunkX123, chunkY123, 8191), (chunkX124, chunkY124, 48991)] 192 chunkX125 chunkY125 5113 = true := by
    decide +kernel
  have chunkKill125 :
      St P chunkX125 chunkY125 5113 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX116, chunkY116, 195967), (chunkX119, chunkY119, 131071), (chunkX120, chunkY120, 40903), (chunkX123, chunkY123, 8191), (chunkX124, chunkY124, 48991)] ?_ 192 chunkX125 chunkY125 5113 chunkChecked125
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill116
    · exact chunkKill119
    · exact chunkKill120
    · exact chunkKill123
    · exact chunkKill124

  -- Chunk 126: 252 search states, depth 39.
  have chunkChecked126 : Erdos1052ElevenFourFast.search [] 192 chunkX126 chunkY126 12241 = true := by
    decide +kernel
  have chunkKill126 :
      St P chunkX126 chunkY126 12241 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX126 chunkY126 12241 chunkChecked126
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 127: 301 search states, depth 18.
  have chunkChecked127 : Erdos1052ElevenFourFast.search [] 192 chunkX127 chunkY127 2996537 = true := by
    decide +kernel
  have chunkKill127 :
      St P chunkX127 chunkY127 2996537 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX127 chunkY127 2996537 chunkChecked127
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 128: 251 search states, depth 31.
  have chunkChecked128 : Erdos1052ElevenFourFast.search [(chunkX127, chunkY127, 2996537)] 192 chunkX128 chunkY128 982271 = true := by
    decide +kernel
  have chunkKill128 :
      St P chunkX128 chunkY128 982271 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX127, chunkY127, 2996537)] ?_ 192 chunkX128 chunkY128 982271 chunkChecked128
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill127

  -- Chunk 129: 301 search states, depth 38.
  have chunkChecked129 : Erdos1052ElevenFourFast.search [] 192 chunkX129 chunkY129 786431 = true := by
    decide +kernel
  have chunkKill129 :
      St P chunkX129 chunkY129 786431 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX129 chunkY129 786431 chunkChecked129
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 130: 307 search states, depth 22.
  have chunkChecked130 : Erdos1052ElevenFourFast.search [] 192 chunkX130 chunkY130 786431 = true := by
    decide +kernel
  have chunkKill130 :
      St P chunkX130 chunkY130 786431 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX130 chunkY130 786431 chunkChecked130
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 131: 283 search states, depth 29.
  have chunkChecked131 : Erdos1052ElevenFourFast.search [] 192 chunkX131 chunkY131 1048447 = true := by
    decide +kernel
  have chunkKill131 :
      St P chunkX131 chunkY131 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX131 chunkY131 1048447 chunkChecked131
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 132: 344 search states, depth 27.
  have chunkChecked132 : Erdos1052ElevenFourFast.search [] 192 chunkX132 chunkY132 2096893 = true := by
    decide +kernel
  have chunkKill132 :
      St P chunkX132 chunkY132 2096893 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX132 chunkY132 2096893 chunkChecked132
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 133: 269 search states, depth 22.
  have chunkChecked133 : Erdos1052ElevenFourFast.search [(chunkX132, chunkY132, 2096893)] 192 chunkX133 chunkY133 982271 = true := by
    decide +kernel
  have chunkKill133 :
      St P chunkX133 chunkY133 982271 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX132, chunkY132, 2096893)] ?_ 192 chunkX133 chunkY133 982271 chunkChecked133
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill132

  -- Chunk 134: 324 search states, depth 30.
  have chunkChecked134 : Erdos1052ElevenFourFast.search [(chunkX131, chunkY131, 1048447), (chunkX133, chunkY133, 982271)] 192 chunkX134 chunkY134 783487 = true := by
    decide +kernel
  have chunkKill134 :
      St P chunkX134 chunkY134 783487 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX131, chunkY131, 1048447), (chunkX133, chunkY133, 982271)] ?_ 192 chunkX134 chunkY134 783487 chunkChecked134
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill131
    · exact chunkKill133

  -- Chunk 135: 331 search states, depth 37.
  have chunkChecked135 : Erdos1052ElevenFourFast.search [(chunkX128, chunkY128, 982271), (chunkX129, chunkY129, 786431), (chunkX130, chunkY130, 786431), (chunkX134, chunkY134, 783487)] 192 chunkX135 chunkY135 262111 = true := by
    decide +kernel
  have chunkKill135 :
      St P chunkX135 chunkY135 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX128, chunkY128, 982271), (chunkX129, chunkY129, 786431), (chunkX130, chunkY130, 786431), (chunkX134, chunkY134, 783487)] ?_ 192 chunkX135 chunkY135 262111 chunkChecked135
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill128
    · exact chunkKill129
    · exact chunkKill130
    · exact chunkKill134

  -- Chunk 136: 303 search states, depth 39.
  have chunkChecked136 : Erdos1052ElevenFourFast.search [] 192 chunkX136 chunkY136 63918661 = true := by
    decide +kernel
  have chunkKill136 :
      St P chunkX136 chunkY136 63918661 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX136 chunkY136 63918661 chunkChecked136
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 137: 373 search states, depth 26.
  have chunkChecked137 : Erdos1052ElevenFourFast.search [] 192 chunkX137 chunkY137 2147483647 = true := by
    decide +kernel
  have chunkKill137 :
      St P chunkX137 chunkY137 2147483647 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX137 chunkY137 2147483647 chunkChecked137
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 138: 280 search states, depth 23.
  have chunkChecked138 : Erdos1052ElevenFourFast.search [] 192 chunkX138 chunkY138 805300211 = true := by
    decide +kernel
  have chunkKill138 :
      St P chunkX138 chunkY138 805300211 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX138 chunkY138 805300211 chunkChecked138
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 139: 304 search states, depth 23.
  have chunkChecked139 : Erdos1052ElevenFourFast.search [] 192 chunkX139 chunkY139 75214847 = true := by
    decide +kernel
  have chunkKill139 :
      St P chunkX139 chunkY139 75214847 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX139 chunkY139 75214847 chunkChecked139
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 140: 251 search states, depth 40.
  have chunkChecked140 : Erdos1052ElevenFourFast.search [(chunkX137, chunkY137, 2147483647), (chunkX138, chunkY138, 805300211), (chunkX139, chunkY139, 75214847)] 192 chunkX140 chunkY140 33548287 = true := by
    decide +kernel
  have chunkKill140 :
      St P chunkX140 chunkY140 33548287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX137, chunkY137, 2147483647), (chunkX138, chunkY138, 805300211), (chunkX139, chunkY139, 75214847)] ?_ 192 chunkX140 chunkY140 33548287 chunkChecked140
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill137
    · exact chunkKill138
    · exact chunkKill139

  -- Chunk 141: 316 search states, depth 23.
  have chunkChecked141 : Erdos1052ElevenFourFast.search [] 192 chunkX141 chunkY141 63918661 = true := by
    decide +kernel
  have chunkKill141 :
      St P chunkX141 chunkY141 63918661 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX141 chunkY141 63918661 chunkChecked141
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 142: 303 search states, depth 27.
  have chunkChecked142 : Erdos1052ElevenFourFast.search [] 192 chunkX142 chunkY142 33548287 = true := by
    decide +kernel
  have chunkKill142 :
      St P chunkX142 chunkY142 33548287 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX142 chunkY142 33548287 chunkChecked142
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 143: 301 search states, depth 28.
  have chunkChecked143 : Erdos1052ElevenFourFast.search [] 192 chunkX143 chunkY143 2619391 = true := by
    decide +kernel
  have chunkKill143 :
      St P chunkX143 chunkY143 2619391 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX143 chunkY143 2619391 chunkChecked143
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 144: 345 search states, depth 33.
  have chunkChecked144 : Erdos1052ElevenFourFast.search [] 192 chunkX144 chunkY144 1498361 = true := by
    decide +kernel
  have chunkKill144 :
      St P chunkX144 chunkY144 1498361 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX144 chunkY144 1498361 chunkChecked144
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 145: 316 search states, depth 29.
  have chunkChecked145 : Erdos1052ElevenFourFast.search [(chunkX142, chunkY142, 33548287), (chunkX143, chunkY143, 2619391), (chunkX144, chunkY144, 1498361)] 192 chunkX145 chunkY145 783487 = true := by
    decide +kernel
  have chunkKill145 :
      St P chunkX145 chunkY145 783487 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX142, chunkY142, 33548287), (chunkX143, chunkY143, 2619391), (chunkX144, chunkY144, 1498361)] ?_ 192 chunkX145 chunkY145 783487 chunkChecked145
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill142
    · exact chunkKill143
    · exact chunkKill144

  -- Chunk 146: 340 search states, depth 20.
  have chunkChecked146 : Erdos1052ElevenFourFast.search [] 192 chunkX146 chunkY146 393143 = true := by
    decide +kernel
  have chunkKill146 :
      St P chunkX146 chunkY146 393143 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX146 chunkY146 393143 chunkChecked146
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 147: 264 search states, depth 17.
  have chunkChecked147 : Erdos1052ElevenFourFast.search [] 192 chunkX147 chunkY147 249727 = true := by
    decide +kernel
  have chunkKill147 :
      St P chunkX147 chunkY147 249727 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX147 chunkY147 249727 chunkChecked147
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 148: 397 search states, depth 46.
  have chunkChecked148 : Erdos1052ElevenFourFast.search [(chunkX136, chunkY136, 63918661), (chunkX140, chunkY140, 33548287), (chunkX141, chunkY141, 63918661), (chunkX145, chunkY145, 783487), (chunkX146, chunkY146, 393143), (chunkX147, chunkY147, 249727)] 192 chunkX148 chunkY148 16381 = true := by
    decide +kernel
  have chunkKill148 :
      St P chunkX148 chunkY148 16381 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX136, chunkY136, 63918661), (chunkX140, chunkY140, 33548287), (chunkX141, chunkY141, 63918661), (chunkX145, chunkY145, 783487), (chunkX146, chunkY146, 393143), (chunkX147, chunkY147, 249727)] ?_ 192 chunkX148 chunkY148 16381 chunkChecked148
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill136
    · exact chunkKill140
    · exact chunkKill141
    · exact chunkKill145
    · exact chunkKill146
    · exact chunkKill147

  -- Chunk 149: 270 search states, depth 28.
  have chunkChecked149 : Erdos1052ElevenFourFast.search [] 192 chunkX149 chunkY149 4700351 = true := by
    decide +kernel
  have chunkKill149 :
      St P chunkX149 chunkY149 4700351 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX149 chunkY149 4700351 chunkChecked149
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 150: 257 search states, depth 24.
  have chunkChecked150 : Erdos1052ElevenFourFast.search [(chunkX149, chunkY149, 4700351)] 192 chunkX150 chunkY150 499423 = true := by
    decide +kernel
  have chunkKill150 :
      St P chunkX150 chunkY150 499423 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX149, chunkY149, 4700351)] ?_ 192 chunkX150 chunkY150 499423 chunkChecked150
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill149

  -- Chunk 151: 264 search states, depth 34.
  have chunkChecked151 : Erdos1052ElevenFourFast.search [] 192 chunkX151 chunkY151 783421 = true := by
    decide +kernel
  have chunkKill151 :
      St P chunkX151 chunkY151 783421 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX151 chunkY151 783421 chunkChecked151
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 152: 270 search states, depth 21.
  have chunkChecked152 : Erdos1052ElevenFourFast.search [(chunkX151, chunkY151, 783421)] 192 chunkX152 chunkY152 391711 = true := by
    decide +kernel
  have chunkKill152 :
      St P chunkX152 chunkY152 391711 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX151, chunkY151, 783421)] ?_ 192 chunkX152 chunkY152 391711 chunkChecked152
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill151

  -- Chunk 153: 297 search states, depth 34.
  have chunkChecked153 : Erdos1052ElevenFourFast.search [] 192 chunkX153 chunkY153 131071 = true := by
    decide +kernel
  have chunkKill153 :
      St P chunkX153 chunkY153 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX153 chunkY153 131071 chunkChecked153
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 154: 420 search states, depth 31.
  have chunkChecked154 : Erdos1052ElevenFourFast.search [] 192 chunkX154 chunkY154 245561 = true := by
    decide +kernel
  have chunkKill154 :
      St P chunkX154 chunkY154 245561 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX154 chunkY154 245561 chunkChecked154
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 155: 296 search states, depth 23.
  have chunkChecked155 : Erdos1052ElevenFourFast.search [(chunkX154, chunkY154, 245561)] 192 chunkX155 chunkY155 131071 = true := by
    decide +kernel
  have chunkKill155 :
      St P chunkX155 chunkY155 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX154, chunkY154, 245561)] ?_ 192 chunkX155 chunkY155 131071 chunkChecked155
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill154

  -- Chunk 156: 335 search states, depth 47.
  have chunkChecked156 : Erdos1052ElevenFourFast.search [(chunkX150, chunkY150, 499423), (chunkX152, chunkY152, 391711), (chunkX153, chunkY153, 131071), (chunkX155, chunkY155, 131071)] 192 chunkX156 chunkY156 15607 = true := by
    decide +kernel
  have chunkKill156 :
      St P chunkX156 chunkY156 15607 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX150, chunkY150, 499423), (chunkX152, chunkY152, 391711), (chunkX153, chunkY153, 131071), (chunkX155, chunkY155, 131071)] ?_ 192 chunkX156 chunkY156 15607 chunkChecked156
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill150
    · exact chunkKill152
    · exact chunkKill153
    · exact chunkKill155

  -- Chunk 157: 316 search states, depth 27.
  have chunkChecked157 : Erdos1052ElevenFourFast.search [] 192 chunkX157 chunkY157 1048447 = true := by
    decide +kernel
  have chunkKill157 :
      St P chunkX157 chunkY157 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX157 chunkY157 1048447 chunkChecked157
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 158: 325 search states, depth 24.
  have chunkChecked158 : Erdos1052ElevenFourFast.search [(chunkX157, chunkY157, 1048447)] 192 chunkX158 chunkY158 499423 = true := by
    decide +kernel
  have chunkKill158 :
      St P chunkX158 chunkY158 499423 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX157, chunkY157, 1048447)] ?_ 192 chunkX158 chunkY158 499423 chunkChecked158
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill157

  -- Chunk 159: 251 search states, depth 30.
  have chunkChecked159 : Erdos1052ElevenFourFast.search [] 192 chunkX159 chunkY159 1022698591 = true := by
    decide +kernel
  have chunkKill159 :
      St P chunkX159 chunkY159 1022698591 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX159 chunkY159 1022698591 chunkChecked159
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 160: 383 search states, depth 47.
  have chunkChecked160 : Erdos1052ElevenFourFast.search [(chunkX159, chunkY159, 1022698591)] 192 chunkX160 chunkY160 3995647 = true := by
    decide +kernel
  have chunkKill160 :
      St P chunkX160 chunkY160 3995647 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX159, chunkY159, 1022698591)] ?_ 192 chunkX160 chunkY160 3995647 chunkChecked160
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill159

  -- Chunk 161: 322 search states, depth 28.
  have chunkChecked161 : Erdos1052ElevenFourFast.search [] 192 chunkX161 chunkY161 4194271 = true := by
    decide +kernel
  have chunkKill161 :
      St P chunkX161 chunkY161 4194271 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX161 chunkY161 4194271 chunkChecked161
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 162: 264 search states, depth 19.
  have chunkChecked162 : Erdos1052ElevenFourFast.search [] 192 chunkX162 chunkY162 4194271 = true := by
    decide +kernel
  have chunkKill162 :
      St P chunkX162 chunkY162 4194271 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX162 chunkY162 4194271 chunkChecked162
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 163: 273 search states, depth 32.
  have chunkChecked163 : Erdos1052ElevenFourFast.search [] 192 chunkX163 chunkY163 262111 = true := by
    decide +kernel
  have chunkKill163 :
      St P chunkX163 chunkY163 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX163 chunkY163 262111 chunkChecked163
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 164: 388 search states, depth 27.
  have chunkChecked164 : Erdos1052ElevenFourFast.search [(chunkX163, chunkY163, 262111)] 192 chunkX164 chunkY164 24571 = true := by
    decide +kernel
  have chunkKill164 :
      St P chunkX164 chunkY164 24571 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX163, chunkY163, 262111)] ?_ 192 chunkX164 chunkY164 24571 chunkChecked164
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill163

  -- Chunk 165: 287 search states, depth 32.
  have chunkChecked165 : Erdos1052ElevenFourFast.search [(chunkX158, chunkY158, 499423), (chunkX160, chunkY160, 3995647), (chunkX161, chunkY161, 4194271), (chunkX162, chunkY162, 4194271), (chunkX164, chunkY164, 24571)] 192 chunkX165 chunkY165 8191 = true := by
    decide +kernel
  have chunkKill165 :
      St P chunkX165 chunkY165 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX158, chunkY158, 499423), (chunkX160, chunkY160, 3995647), (chunkX161, chunkY161, 4194271), (chunkX162, chunkY162, 4194271), (chunkX164, chunkY164, 24571)] ?_ 192 chunkX165 chunkY165 8191 chunkChecked165
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill158
    · exact chunkKill160
    · exact chunkKill161
    · exact chunkKill162
    · exact chunkKill164

  -- Chunk 166: 405 search states, depth 28.
  have chunkChecked166 : Erdos1052ElevenFourFast.search [(chunkX126, chunkY126, 12241), (chunkX135, chunkY135, 262111), (chunkX148, chunkY148, 16381), (chunkX156, chunkY156, 15607), (chunkX165, chunkY165, 8191)] 192 chunkX166 chunkY166 3061 = true := by
    decide +kernel
  have chunkKill166 :
      St P chunkX166 chunkY166 3061 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX126, chunkY126, 12241), (chunkX135, chunkY135, 262111), (chunkX148, chunkY148, 16381), (chunkX156, chunkY156, 15607), (chunkX165, chunkY165, 8191)] ?_ 192 chunkX166 chunkY166 3061 chunkChecked166
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill126
    · exact chunkKill135
    · exact chunkKill148
    · exact chunkKill156
    · exact chunkKill165

  -- Chunk 167: 422 search states, depth 38.
  have chunkChecked167 : Erdos1052ElevenFourFast.search [] 192 chunkX167 chunkY167 3061 = true := by
    decide +kernel
  have chunkKill167 :
      St P chunkX167 chunkY167 3061 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX167 chunkY167 3061 chunkChecked167
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 168: 290 search states, depth 38.
  have chunkChecked168 : Erdos1052ElevenFourFast.search [] 192 chunkX168 chunkY168 524287 = true := by
    decide +kernel
  have chunkKill168 :
      St P chunkX168 chunkY168 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX168 chunkY168 524287 chunkChecked168
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 169: 289 search states, depth 18.
  have chunkChecked169 : Erdos1052ElevenFourFast.search [] 192 chunkX169 chunkY169 511703623 = true := by
    decide +kernel
  have chunkKill169 :
      St P chunkX169 chunkY169 511703623 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX169 chunkY169 511703623 chunkChecked169
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 170: 262 search states, depth 25.
  have chunkChecked170 : Erdos1052ElevenFourFast.search [] 192 chunkX170 chunkY170 14970497 = true := by
    decide +kernel
  have chunkKill170 :
      St P chunkX170 chunkY170 14970497 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX170 chunkY170 14970497 chunkChecked170
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 171: 355 search states, depth 29.
  have chunkChecked171 : Erdos1052ElevenFourFast.search [(chunkX170, chunkY170, 14970497)] 192 chunkX171 chunkY171 1566847 = true := by
    decide +kernel
  have chunkKill171 :
      St P chunkX171 chunkY171 1566847 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX170, chunkY170, 14970497)] ?_ 192 chunkX171 chunkY171 1566847 chunkChecked171
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill170

  -- Chunk 172: 258 search states, depth 46.
  have chunkChecked172 : Erdos1052ElevenFourFast.search [(chunkX169, chunkY169, 511703623), (chunkX171, chunkY171, 1566847)] 192 chunkX172 chunkY172 524287 = true := by
    decide +kernel
  have chunkKill172 :
      St P chunkX172 chunkY172 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX169, chunkY169, 511703623), (chunkX171, chunkY171, 1566847)] ?_ 192 chunkX172 chunkY172 524287 chunkChecked172
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill169
    · exact chunkKill171

  -- Chunk 173: 270 search states, depth 39.
  have chunkChecked173 : Erdos1052ElevenFourFast.search [(chunkX172, chunkY172, 524287)] 192 chunkX173 chunkY173 391711 = true := by
    decide +kernel
  have chunkKill173 :
      St P chunkX173 chunkY173 391711 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX172, chunkY172, 524287)] ?_ 192 chunkX173 chunkY173 391711 chunkChecked173
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill172

  -- Chunk 174: 309 search states, depth 21.
  have chunkChecked174 : Erdos1052ElevenFourFast.search [] 192 chunkX174 chunkY174 374783 = true := by
    decide +kernel
  have chunkKill174 :
      St P chunkX174 chunkY174 374783 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX174 chunkY174 374783 chunkChecked174
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 175: 336 search states, depth 28.
  have chunkChecked175 : Erdos1052ElevenFourFast.search [(chunkX174, chunkY174, 374783)] 192 chunkX175 chunkY175 146891 = true := by
    decide +kernel
  have chunkKill175 :
      St P chunkX175 chunkY175 146891 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX174, chunkY174, 374783)] ?_ 192 chunkX175 chunkY175 146891 chunkChecked175
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill174

  -- Chunk 176: 291 search states, depth 36.
  have chunkChecked176 : Erdos1052ElevenFourFast.search [(chunkX173, chunkY173, 391711), (chunkX175, chunkY175, 146891)] 192 chunkX176 chunkY176 40903 = true := by
    decide +kernel
  have chunkKill176 :
      St P chunkX176 chunkY176 40903 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX173, chunkY173, 391711), (chunkX175, chunkY175, 146891)] ?_ 192 chunkX176 chunkY176 40903 chunkChecked176
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill173
    · exact chunkKill175

  -- Chunk 177: 468 search states, depth 47.
  have chunkChecked177 : Erdos1052ElevenFourFast.search [(chunkX168, chunkY168, 524287), (chunkX176, chunkY176, 40903)] 192 chunkX177 chunkY177 6121 = true := by
    decide +kernel
  have chunkKill177 :
      St P chunkX177 chunkY177 6121 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX168, chunkY168, 524287), (chunkX176, chunkY176, 40903)] ?_ 192 chunkX177 chunkY177 6121 chunkChecked177
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill168
    · exact chunkKill176

  -- Chunk 178: 257 search states, depth 17.
  have chunkChecked178 : Erdos1052ElevenFourFast.search [] 192 chunkX178 chunkY178 131071 = true := by
    decide +kernel
  have chunkKill178 :
      St P chunkX178 chunkY178 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX178 chunkY178 131071 chunkChecked178
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 179: 292 search states, depth 23.
  have chunkChecked179 : Erdos1052ElevenFourFast.search [] 192 chunkX179 chunkY179 24571 = true := by
    decide +kernel
  have chunkKill179 :
      St P chunkX179 chunkY179 24571 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX179 chunkY179 24571 chunkChecked179
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 180: 356 search states, depth 34.
  have chunkChecked180 : Erdos1052ElevenFourFast.search [] 192 chunkX180 chunkY180 393143 = true := by
    decide +kernel
  have chunkKill180 :
      St P chunkX180 chunkY180 393143 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX180 chunkY180 393143 chunkChecked180
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 181: 263 search states, depth 26.
  have chunkChecked181 : Erdos1052ElevenFourFast.search [(chunkX180, chunkY180, 393143)] 192 chunkX181 chunkY181 245471 = true := by
    decide +kernel
  have chunkKill181 :
      St P chunkX181 chunkY181 245471 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX180, chunkY180, 393143)] ?_ 192 chunkX181 chunkY181 245471 chunkChecked181
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill180

  -- Chunk 182: 258 search states, depth 17.
  have chunkChecked182 : Erdos1052ElevenFourFast.search [] 192 chunkX182 chunkY182 4194271 = true := by
    decide +kernel
  have chunkKill182 :
      St P chunkX182 chunkY182 4194271 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX182 chunkY182 4194271 chunkChecked182
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 183: 314 search states, depth 29.
  have chunkChecked183 : Erdos1052ElevenFourFast.search [] 192 chunkX183 chunkY183 981887 = true := by
    decide +kernel
  have chunkKill183 :
      St P chunkX183 chunkY183 981887 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX183 chunkY183 981887 chunkChecked183
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 184: 287 search states, depth 22.
  have chunkChecked184 : Erdos1052ElevenFourFast.search [(chunkX183, chunkY183, 981887)] 192 chunkX184 chunkY184 783421 = true := by
    decide +kernel
  have chunkKill184 :
      St P chunkX184 chunkY184 783421 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX183, chunkY183, 981887)] ?_ 192 chunkX184 chunkY184 783421 chunkChecked184
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill183

  -- Chunk 185: 375 search states, depth 22.
  have chunkChecked185 : Erdos1052ElevenFourFast.search [(chunkX182, chunkY182, 4194271), (chunkX184, chunkY184, 783421)] 192 chunkX185 chunkY185 391711 = true := by
    decide +kernel
  have chunkKill185 :
      St P chunkX185 chunkY185 391711 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX182, chunkY182, 4194271), (chunkX184, chunkY184, 783421)] ?_ 192 chunkX185 chunkY185 391711 chunkChecked185
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill182
    · exact chunkKill184

  -- Chunk 186: 304 search states, depth 27.
  have chunkChecked186 : Erdos1052ElevenFourFast.search [(chunkX185, chunkY185, 391711)] 192 chunkX186 chunkY186 245471 = true := by
    decide +kernel
  have chunkKill186 :
      St P chunkX186 chunkY186 245471 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX185, chunkY185, 391711)] ?_ 192 chunkX186 chunkY186 245471 chunkChecked186
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill185

  -- Chunk 187: 257 search states, depth 21.
  have chunkChecked187 : Erdos1052ElevenFourFast.search [] 192 chunkX187 chunkY187 245471 = true := by
    decide +kernel
  have chunkKill187 :
      St P chunkX187 chunkY187 245471 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX187 chunkY187 245471 chunkChecked187
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 188: 254 search states, depth 28.
  have chunkChecked188 : Erdos1052ElevenFourFast.search [(chunkX186, chunkY186, 245471), (chunkX187, chunkY187, 245471)] 192 chunkX188 chunkY188 97927 = true := by
    decide +kernel
  have chunkKill188 :
      St P chunkX188 chunkY188 97927 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX186, chunkY186, 245471), (chunkX187, chunkY187, 245471)] ?_ 192 chunkX188 chunkY188 97927 chunkChecked188
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill186
    · exact chunkKill187

  -- Chunk 189: 330 search states, depth 27.
  have chunkChecked189 : Erdos1052ElevenFourFast.search [(chunkX181, chunkY181, 245471), (chunkX188, chunkY188, 97927)] 192 chunkX189 chunkY189 16381 = true := by
    decide +kernel
  have chunkKill189 :
      St P chunkX189 chunkY189 16381 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX181, chunkY181, 245471), (chunkX188, chunkY188, 97927)] ?_ 192 chunkX189 chunkY189 16381 chunkChecked189
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill181
    · exact chunkKill188

  -- Chunk 190: 435 search states, depth 28.
  have chunkChecked190 : Erdos1052ElevenFourFast.search [(chunkX177, chunkY177, 6121), (chunkX178, chunkY178, 131071), (chunkX179, chunkY179, 24571), (chunkX189, chunkY189, 16381)] 192 chunkX190 chunkY190 3061 = true := by
    decide +kernel
  have chunkKill190 :
      St P chunkX190 chunkY190 3061 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX177, chunkY177, 6121), (chunkX178, chunkY178, 131071), (chunkX179, chunkY179, 24571), (chunkX189, chunkY189, 16381)] ?_ 192 chunkX190 chunkY190 3061 chunkChecked190
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill177
    · exact chunkKill178
    · exact chunkKill179
    · exact chunkKill189

  -- Chunk 191: 287 search states, depth 30.
  have chunkChecked191 : Erdos1052ElevenFourFast.search [] 192 chunkX191 chunkY191 24481 = true := by
    decide +kernel
  have chunkKill191 :
      St P chunkX191 chunkY191 24481 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX191 chunkY191 24481 chunkChecked191
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 192: 290 search states, depth 19.
  have chunkChecked192 : Erdos1052ElevenFourFast.search [] 192 chunkX192 chunkY192 6143 = true := by
    decide +kernel
  have chunkKill192 :
      St P chunkX192 chunkY192 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX192 chunkY192 6143 chunkChecked192
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 193: 254 search states, depth 29.
  have chunkChecked193 : Erdos1052ElevenFourFast.search [(chunkX125, chunkY125, 5113), (chunkX166, chunkY166, 3061), (chunkX167, chunkY167, 3061), (chunkX190, chunkY190, 3061), (chunkX191, chunkY191, 24481), (chunkX192, chunkY192, 6143)] 192 chunkX193 chunkY193 1951 = true := by
    decide +kernel
  have chunkKill193 :
      St P chunkX193 chunkY193 1951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX125, chunkY125, 5113), (chunkX166, chunkY166, 3061), (chunkX167, chunkY167, 3061), (chunkX190, chunkY190, 3061), (chunkX191, chunkY191, 24481), (chunkX192, chunkY192, 6143)] ?_ 192 chunkX193 chunkY193 1951 chunkChecked193
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill125
    · exact chunkKill166
    · exact chunkKill167
    · exact chunkKill190
    · exact chunkKill191
    · exact chunkKill192

  -- Chunk 194: 341 search states, depth 35.
  have chunkChecked194 : Erdos1052ElevenFourFast.search [] 192 chunkX194 chunkY194 293983 = true := by
    decide +kernel
  have chunkKill194 :
      St P chunkX194 chunkY194 293983 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX194 chunkY194 293983 chunkChecked194
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 195: 295 search states, depth 24.
  have chunkChecked195 : Erdos1052ElevenFourFast.search [] 192 chunkX195 chunkY195 2096893 = true := by
    decide +kernel
  have chunkKill195 :
      St P chunkX195 chunkY195 2096893 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX195 chunkY195 2096893 chunkChecked195
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 196: 295 search states, depth 26.
  have chunkChecked196 : Erdos1052ElevenFourFast.search [(chunkX195, chunkY195, 2096893)] 192 chunkX196 chunkY196 499423 = true := by
    decide +kernel
  have chunkKill196 :
      St P chunkX196 chunkY196 499423 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX195, chunkY195, 2096893)] ?_ 192 chunkX196 chunkY196 499423 chunkChecked196
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill195

  -- Chunk 197: 291 search states, depth 20.
  have chunkChecked197 : Erdos1052ElevenFourFast.search [(chunkX194, chunkY194, 293983), (chunkX196, chunkY196, 499423)] 192 chunkX197 chunkY197 131071 = true := by
    decide +kernel
  have chunkKill197 :
      St P chunkX197 chunkY197 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX194, chunkY194, 293983), (chunkX196, chunkY196, 499423)] ?_ 192 chunkX197 chunkY197 131071 chunkChecked197
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill194
    · exact chunkKill196

  -- Chunk 198: 272 search states, depth 31.
  have chunkChecked198 : Erdos1052ElevenFourFast.search [(chunkX197, chunkY197, 131071)] 192 chunkX198 chunkY198 8191 = true := by
    decide +kernel
  have chunkKill198 :
      St P chunkX198 chunkY198 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX197, chunkY197, 131071)] ?_ 192 chunkX198 chunkY198 8191 chunkChecked198
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill197

  -- Chunk 199: 334 search states, depth 21.
  have chunkChecked199 : Erdos1052ElevenFourFast.search [(chunkX198, chunkY198, 8191)] 192 chunkX199 chunkY199 1951 = true := by
    decide +kernel
  have chunkKill199 :
      St P chunkX199 chunkY199 1951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX198, chunkY198, 8191)] ?_ 192 chunkX199 chunkY199 1951 chunkChecked199
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill198

  -- Chunk 200: 252 search states, depth 19.
  have chunkChecked200 : Erdos1052ElevenFourFast.search [] 192 chunkX200 chunkY200 6121 = true := by
    decide +kernel
  have chunkKill200 :
      St P chunkX200 chunkY200 6121 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX200 chunkY200 6121 chunkChecked200
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 201: 269 search states, depth 22.
  have chunkChecked201 : Erdos1052ElevenFourFast.search [(chunkX200, chunkY200, 6121)] 192 chunkX201 chunkY201 3061 = true := by
    decide +kernel
  have chunkKill201 :
      St P chunkX201 chunkY201 3061 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX200, chunkY200, 6121)] ?_ 192 chunkX201 chunkY201 3061 chunkChecked201
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill200

  -- Chunk 202: 285 search states, depth 31.
  have chunkChecked202 : Erdos1052ElevenFourFast.search [(chunkX115, chunkY115, 2297), (chunkX193, chunkY193, 1951), (chunkX199, chunkY199, 1951), (chunkX201, chunkY201, 3061)] 192 chunkX202 chunkY202 479 = true := by
    decide +kernel
  have chunkKill202 :
      St P chunkX202 chunkY202 479 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX115, chunkY115, 2297), (chunkX193, chunkY193, 1951), (chunkX199, chunkY199, 1951), (chunkX201, chunkY201, 3061)] ?_ 192 chunkX202 chunkY202 479 chunkChecked202
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill115
    · exact chunkKill193
    · exact chunkKill199
    · exact chunkKill201

  -- Chunk 203: 407 search states, depth 32.
  have chunkChecked203 : Erdos1052ElevenFourFast.search [(chunkX202, chunkY202, 479)] 192 chunkX203 chunkY203 359 = true := by
    decide +kernel
  have chunkKill203 :
      St P chunkX203 chunkY203 359 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX202, chunkY202, 479)] ?_ 192 chunkX203 chunkY203 359 chunkChecked203
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill202

  -- Chunk 204: 274 search states, depth 25.
  have chunkChecked204 : Erdos1052ElevenFourFast.search [] 192 chunkX204 chunkY204 524287 = true := by
    decide +kernel
  have chunkKill204 :
      St P chunkX204 chunkY204 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX204 chunkY204 524287 chunkChecked204
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 205: 255 search states, depth 25.
  have chunkChecked205 : Erdos1052ElevenFourFast.search [(chunkX204, chunkY204, 524287)] 192 chunkX205 chunkY205 253951 = true := by
    decide +kernel
  have chunkKill205 :
      St P chunkX205 chunkY205 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX204, chunkY204, 524287)] ?_ 192 chunkX205 chunkY205 253951 chunkChecked205
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill204

  -- Chunk 206: 428 search states, depth 37.
  have chunkChecked206 : Erdos1052ElevenFourFast.search [(chunkX205, chunkY205, 253951)] 192 chunkX206 chunkY206 117427 = true := by
    decide +kernel
  have chunkKill206 :
      St P chunkX206 chunkY206 117427 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX205, chunkY205, 253951)] ?_ 192 chunkX206 chunkY206 117427 chunkChecked206
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill205

  -- Chunk 207: 300 search states, depth 35.
  have chunkChecked207 : Erdos1052ElevenFourFast.search [(chunkX206, chunkY206, 117427)] 192 chunkX207 chunkY207 63487 = true := by
    decide +kernel
  have chunkKill207 :
      St P chunkX207 chunkY207 63487 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX206, chunkY206, 117427)] ?_ 192 chunkX207 chunkY207 63487 chunkChecked207
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill206

  -- Chunk 208: 414 search states, depth 22.
  have chunkChecked208 : Erdos1052ElevenFourFast.search [] 192 chunkX208 chunkY208 2029567 = true := by
    decide +kernel
  have chunkKill208 :
      St P chunkX208 chunkY208 2029567 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX208 chunkY208 2029567 chunkChecked208
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 209: 384 search states, depth 36.
  have chunkChecked209 : Erdos1052ElevenFourFast.search [(chunkX208, chunkY208, 2029567)] 192 chunkX209 chunkY209 18287 = true := by
    decide +kernel
  have chunkKill209 :
      St P chunkX209 chunkY209 18287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX208, chunkY208, 2029567)] ?_ 192 chunkX209 chunkY209 18287 chunkChecked209
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill208

  -- Chunk 210: 262 search states, depth 28.
  have chunkChecked210 : Erdos1052ElevenFourFast.search [] 192 chunkX210 chunkY210 4194271 = true := by
    decide +kernel
  have chunkKill210 :
      St P chunkX210 chunkY210 4194271 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX210 chunkY210 4194271 chunkChecked210
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 211: 300 search states, depth 19.
  have chunkChecked211 : Erdos1052ElevenFourFast.search [] 192 chunkX211 chunkY211 253951 = true := by
    decide +kernel
  have chunkKill211 :
      St P chunkX211 chunkY211 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX211 chunkY211 253951 chunkChecked211
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 212: 461 search states, depth 47.
  have chunkChecked212 : Erdos1052ElevenFourFast.search [(chunkX210, chunkY210, 4194271), (chunkX211, chunkY211, 253951)] 192 chunkX212 chunkY212 78367 = true := by
    decide +kernel
  have chunkKill212 :
      St P chunkX212 chunkY212 78367 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX210, chunkY210, 4194271), (chunkX211, chunkY211, 253951)] ?_ 192 chunkX212 chunkY212 78367 chunkChecked212
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill210
    · exact chunkKill211

  -- Chunk 213: 252 search states, depth 19.
  have chunkChecked213 : Erdos1052ElevenFourFast.search [] 192 chunkX213 chunkY213 262111 = true := by
    decide +kernel
  have chunkKill213 :
      St P chunkX213 chunkY213 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX213 chunkY213 262111 chunkChecked213
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 214: 297 search states, depth 22.
  have chunkChecked214 : Erdos1052ElevenFourFast.search [] 192 chunkX214 chunkY214 469891 = true := by
    decide +kernel
  have chunkKill214 :
      St P chunkX214 chunkY214 469891 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX214 chunkY214 469891 chunkChecked214
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 215: 309 search states, depth 33.
  have chunkChecked215 : Erdos1052ElevenFourFast.search [(chunkX213, chunkY213, 262111), (chunkX214, chunkY214, 469891)] 192 chunkX215 chunkY215 6143 = true := by
    decide +kernel
  have chunkKill215 :
      St P chunkX215 chunkY215 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX213, chunkY213, 262111), (chunkX214, chunkY214, 469891)] ?_ 192 chunkX215 chunkY215 6143 chunkChecked215
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill213
    · exact chunkKill214

  -- Chunk 216: 302 search states, depth 26.
  have chunkChecked216 : Erdos1052ElevenFourFast.search [] 192 chunkX216 chunkY216 1572607 = true := by
    decide +kernel
  have chunkKill216 :
      St P chunkX216 chunkY216 1572607 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX216 chunkY216 1572607 chunkChecked216
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 217: 360 search states, depth 31.
  have chunkChecked217 : Erdos1052ElevenFourFast.search [] 192 chunkX217 chunkY217 1048573 = true := by
    decide +kernel
  have chunkKill217 :
      St P chunkX217 chunkY217 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX217 chunkY217 1048573 chunkChecked217
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 218: 352 search states, depth 28.
  have chunkChecked218 : Erdos1052ElevenFourFast.search [(chunkX217, chunkY217, 1048573)] 192 chunkX218 chunkY218 36551 = true := by
    decide +kernel
  have chunkKill218 :
      St P chunkX218 chunkY218 36551 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX217, chunkY217, 1048573)] ?_ 192 chunkX218 chunkY218 36551 chunkChecked218
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill217

  -- Chunk 219: 469 search states, depth 39.
  have chunkChecked219 : Erdos1052ElevenFourFast.search [] 192 chunkX219 chunkY219 2339263 = true := by
    decide +kernel
  have chunkKill219 :
      St P chunkX219 chunkY219 2339263 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX219 chunkY219 2339263 chunkChecked219
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 220: 359 search states, depth 44.
  have chunkChecked220 : Erdos1052ElevenFourFast.search [] 192 chunkX220 chunkY220 262111 = true := by
    decide +kernel
  have chunkKill220 :
      St P chunkX220 chunkY220 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX220 chunkY220 262111 chunkChecked220
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 221: 314 search states, depth 27.
  have chunkChecked221 : Erdos1052ElevenFourFast.search [] 192 chunkX221 chunkY221 1048447 = true := by
    decide +kernel
  have chunkKill221 :
      St P chunkX221 chunkY221 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX221 chunkY221 1048447 chunkChecked221
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 222: 291 search states, depth 36.
  have chunkChecked222 : Erdos1052ElevenFourFast.search [] 192 chunkX222 chunkY222 299425663 = true := by
    decide +kernel
  have chunkKill222 :
      St P chunkX222 chunkY222 299425663 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX222 chunkY222 299425663 chunkChecked222
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 223: 354 search states, depth 38.
  have chunkChecked223 : Erdos1052ElevenFourFast.search [(chunkX222, chunkY222, 299425663)] 192 chunkX223 chunkY223 2339263 = true := by
    decide +kernel
  have chunkKill223 :
      St P chunkX223 chunkY223 2339263 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX222, chunkY222, 299425663)] ?_ 192 chunkX223 chunkY223 2339263 chunkChecked223
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill222

  -- Chunk 224: 321 search states, depth 25.
  have chunkChecked224 : Erdos1052ElevenFourFast.search [] 192 chunkX224 chunkY224 1048573 = true := by
    decide +kernel
  have chunkKill224 :
      St P chunkX224 chunkY224 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX224 chunkY224 1048573 chunkChecked224
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 225: 293 search states, depth 15.
  have chunkChecked225 : Erdos1052ElevenFourFast.search [] 192 chunkX225 chunkY225 1048447 = true := by
    decide +kernel
  have chunkKill225 :
      St P chunkX225 chunkY225 1048447 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX225 chunkY225 1048447 chunkChecked225
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 226: 252 search states, depth 30.
  have chunkChecked226 : Erdos1052ElevenFourFast.search [] 192 chunkX226 chunkY226 262111 = true := by
    decide +kernel
  have chunkKill226 :
      St P chunkX226 chunkY226 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX226 chunkY226 262111 chunkChecked226
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 227: 283 search states, depth 34.
  have chunkChecked227 : Erdos1052ElevenFourFast.search [(chunkX221, chunkY221, 1048447), (chunkX223, chunkY223, 2339263), (chunkX224, chunkY224, 1048573), (chunkX225, chunkY225, 1048447), (chunkX226, chunkY226, 262111)] 192 chunkX227 chunkY227 131071 = true := by
    decide +kernel
  have chunkKill227 :
      St P chunkX227 chunkY227 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX221, chunkY221, 1048447), (chunkX223, chunkY223, 2339263), (chunkX224, chunkY224, 1048573), (chunkX225, chunkY225, 1048447), (chunkX226, chunkY226, 262111)] ?_ 192 chunkX227 chunkY227 131071 chunkChecked227
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill221
    · exact chunkKill223
    · exact chunkKill224
    · exact chunkKill225
    · exact chunkKill226

  -- Chunk 228: 346 search states, depth 39.
  have chunkChecked228 : Erdos1052ElevenFourFast.search [(chunkX219, chunkY219, 2339263), (chunkX220, chunkY220, 262111), (chunkX227, chunkY227, 131071)] 192 chunkX228 chunkY228 36551 = true := by
    decide +kernel
  have chunkKill228 :
      St P chunkX228 chunkY228 36551 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX219, chunkY219, 2339263), (chunkX220, chunkY220, 262111), (chunkX227, chunkY227, 131071)] ?_ 192 chunkX228 chunkY228 36551 chunkChecked228
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill219
    · exact chunkKill220
    · exact chunkKill227

  -- Chunk 229: 293 search states, depth 37.
  have chunkChecked229 : Erdos1052ElevenFourFast.search [(chunkX228, chunkY228, 36551)] 192 chunkX229 chunkY229 8191 = true := by
    decide +kernel
  have chunkKill229 :
      St P chunkX229 chunkY229 8191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX228, chunkY228, 36551)] ?_ 192 chunkX229 chunkY229 8191 chunkChecked229
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill228

  -- Chunk 230: 368 search states, depth 51.
  have chunkChecked230 : Erdos1052ElevenFourFast.search [(chunkX216, chunkY216, 1572607), (chunkX218, chunkY218, 36551), (chunkX229, chunkY229, 8191)] 192 chunkX230 chunkY230 6091 = true := by
    decide +kernel
  have chunkKill230 :
      St P chunkX230 chunkY230 6091 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX216, chunkY216, 1572607), (chunkX218, chunkY218, 36551), (chunkX229, chunkY229, 8191)] ?_ 192 chunkX230 chunkY230 6091 chunkChecked230
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill216
    · exact chunkKill218
    · exact chunkKill229

  -- Chunk 231: 251 search states, depth 33.
  have chunkChecked231 : Erdos1052ElevenFourFast.search [] 192 chunkX231 chunkY231 8588877823 = true := by
    decide +kernel
  have chunkKill231 :
      St P chunkX231 chunkY231 8588877823 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX231 chunkY231 8588877823 chunkChecked231
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 232: 302 search states, depth 37.
  have chunkChecked232 : Erdos1052ElevenFourFast.search [(chunkX231, chunkY231, 8588877823)] 192 chunkX232 chunkY232 1987903471 = true := by
    decide +kernel
  have chunkKill232 :
      St P chunkX232 chunkY232 1987903471 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX231, chunkY231, 8588877823)] ?_ 192 chunkX232 chunkY232 1987903471 chunkChecked232
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill231

  -- Chunk 233: 337 search states, depth 22.
  have chunkChecked233 : Erdos1052ElevenFourFast.search [] 192 chunkX233 chunkY233 12189503 = true := by
    decide +kernel
  have chunkKill233 :
      St P chunkX233 chunkY233 12189503 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX233 chunkY233 12189503 chunkChecked233
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 234: 335 search states, depth 19.
  have chunkChecked234 : Erdos1052ElevenFourFast.search [(chunkX233, chunkY233, 12189503)] 192 chunkX234 chunkY234 2096893 = true := by
    decide +kernel
  have chunkKill234 :
      St P chunkX234 chunkY234 2096893 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX233, chunkY233, 12189503)] ?_ 192 chunkX234 chunkY234 2096893 chunkChecked234
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill233

  -- Chunk 235: 304 search states, depth 41.
  have chunkChecked235 : Erdos1052ElevenFourFast.search [(chunkX232, chunkY232, 1987903471), (chunkX234, chunkY234, 2096893)] 192 chunkX235 chunkY235 786431 = true := by
    decide +kernel
  have chunkKill235 :
      St P chunkX235 chunkY235 786431 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX232, chunkY232, 1987903471), (chunkX234, chunkY234, 2096893)] ?_ 192 chunkX235 chunkY235 786431 chunkChecked235
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill232
    · exact chunkKill234

  -- Chunk 236: 348 search states, depth 29.
  have chunkChecked236 : Erdos1052ElevenFourFast.search [] 192 chunkX236 chunkY236 12189503 = true := by
    decide +kernel
  have chunkKill236 :
      St P chunkX236 chunkY236 12189503 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX236 chunkY236 12189503 chunkChecked236
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 237: 261 search states, depth 29.
  have chunkChecked237 : Erdos1052ElevenFourFast.search [(chunkX236, chunkY236, 12189503)] 192 chunkX237 chunkY237 524287 = true := by
    decide +kernel
  have chunkKill237 :
      St P chunkX237 chunkY237 524287 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX236, chunkY236, 12189503)] ?_ 192 chunkX237 chunkY237 524287 chunkChecked237
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill236

  -- Chunk 238: 257 search states, depth 21.
  have chunkChecked238 : Erdos1052ElevenFourFast.search [(chunkX237, chunkY237, 524287)] 192 chunkX238 chunkY238 262111 = true := by
    decide +kernel
  have chunkKill238 :
      St P chunkX238 chunkY238 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX237, chunkY237, 524287)] ?_ 192 chunkX238 chunkY238 262111 chunkChecked238
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill237

  -- Chunk 239: 303 search states, depth 49.
  have chunkChecked239 : Erdos1052ElevenFourFast.search [(chunkX235, chunkY235, 786431), (chunkX238, chunkY238, 262111)] 192 chunkX239 chunkY239 194911 = true := by
    decide +kernel
  have chunkKill239 :
      St P chunkX239 chunkY239 194911 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX235, chunkY235, 786431), (chunkX238, chunkY238, 262111)] ?_ 192 chunkX239 chunkY239 194911 chunkChecked239
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill235
    · exact chunkKill238

  -- Chunk 240: 295 search states, depth 18.
  have chunkChecked240 : Erdos1052ElevenFourFast.search [] 192 chunkX240 chunkY240 194911 = true := by
    decide +kernel
  have chunkKill240 :
      St P chunkX240 chunkY240 194911 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX240 chunkY240 194911 chunkChecked240
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 241: 263 search states, depth 31.
  have chunkChecked241 : Erdos1052ElevenFourFast.search [] 192 chunkX241 chunkY241 1048573 = true := by
    decide +kernel
  have chunkKill241 :
      St P chunkX241 chunkY241 1048573 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX241 chunkY241 1048573 chunkChecked241
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 242: 273 search states, depth 35.
  have chunkChecked242 : Erdos1052ElevenFourFast.search [] 192 chunkX242 chunkY242 4194271 = true := by
    decide +kernel
  have chunkKill242 :
      St P chunkX242 chunkY242 4194271 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX242 chunkY242 4194271 chunkChecked242
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 243: 306 search states, depth 25.
  have chunkChecked243 : Erdos1052ElevenFourFast.search [(chunkX242, chunkY242, 4194271)] 192 chunkX243 chunkY243 507901 = true := by
    decide +kernel
  have chunkKill243 :
      St P chunkX243 chunkY243 507901 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX242, chunkY242, 4194271)] ?_ 192 chunkX243 chunkY243 507901 chunkChecked243
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill242

  -- Chunk 244: 361 search states, depth 24.
  have chunkChecked244 : Erdos1052ElevenFourFast.search [(chunkX241, chunkY241, 1048573), (chunkX243, chunkY243, 507901)] 192 chunkX244 chunkY244 253951 = true := by
    decide +kernel
  have chunkKill244 :
      St P chunkX244 chunkY244 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX241, chunkY241, 1048573), (chunkX243, chunkY243, 507901)] ?_ 192 chunkX244 chunkY244 253951 chunkChecked244
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill241
    · exact chunkKill243

  -- Chunk 245: 298 search states, depth 19.
  have chunkChecked245 : Erdos1052ElevenFourFast.search [] 192 chunkX245 chunkY245 253951 = true := by
    decide +kernel
  have chunkKill245 :
      St P chunkX245 chunkY245 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX245 chunkY245 253951 chunkChecked245
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 246: 289 search states, depth 18.
  have chunkChecked246 : Erdos1052ElevenFourFast.search [] 192 chunkX246 chunkY246 253951 = true := by
    decide +kernel
  have chunkKill246 :
      St P chunkX246 chunkY246 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX246 chunkY246 253951 chunkChecked246
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 247: 301 search states, depth 17.
  have chunkChecked247 : Erdos1052ElevenFourFast.search [] 192 chunkX247 chunkY247 253951 = true := by
    decide +kernel
  have chunkKill247 :
      St P chunkX247 chunkY247 253951 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX247 chunkY247 253951 chunkChecked247
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 248: 251 search states, depth 20.
  have chunkChecked248 : Erdos1052ElevenFourFast.search [] 192 chunkX248 chunkY248 131071 = true := by
    decide +kernel
  have chunkKill248 :
      St P chunkX248 chunkY248 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX248 chunkY248 131071 chunkChecked248
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 249: 327 search states, depth 27.
  have chunkChecked249 : Erdos1052ElevenFourFast.search [(chunkX246, chunkY246, 253951), (chunkX247, chunkY247, 253951), (chunkX248, chunkY248, 131071)] 192 chunkX249 chunkY249 95231 = true := by
    decide +kernel
  have chunkKill249 :
      St P chunkX249 chunkY249 95231 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX246, chunkY246, 253951), (chunkX247, chunkY247, 253951), (chunkX248, chunkY248, 131071)] ?_ 192 chunkX249 chunkY249 95231 chunkChecked249
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill246
    · exact chunkKill247
    · exact chunkKill248

  -- Chunk 250: 277 search states, depth 24.
  have chunkChecked250 : Erdos1052ElevenFourFast.search [] 192 chunkX250 chunkY250 11903 = true := by
    decide +kernel
  have chunkKill250 :
      St P chunkX250 chunkY250 11903 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX250 chunkY250 11903 chunkChecked250
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 251: 299 search states, depth 43.
  have chunkChecked251 : Erdos1052ElevenFourFast.search [(chunkX239, chunkY239, 194911), (chunkX240, chunkY240, 194911), (chunkX244, chunkY244, 253951), (chunkX245, chunkY245, 253951), (chunkX249, chunkY249, 95231), (chunkX250, chunkY250, 11903)] 192 chunkX251 chunkY251 6143 = true := by
    decide +kernel
  have chunkKill251 :
      St P chunkX251 chunkY251 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX239, chunkY239, 194911), (chunkX240, chunkY240, 194911), (chunkX244, chunkY244, 253951), (chunkX245, chunkY245, 253951), (chunkX249, chunkY249, 95231), (chunkX250, chunkY250, 11903)] ?_ 192 chunkX251 chunkY251 6143 chunkChecked251
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill239
    · exact chunkKill240
    · exact chunkKill244
    · exact chunkKill245
    · exact chunkKill249
    · exact chunkKill250

  -- Chunk 252: 338 search states, depth 21.
  have chunkChecked252 : Erdos1052ElevenFourFast.search [] 192 chunkX252 chunkY252 63487 = true := by
    decide +kernel
  have chunkKill252 :
      St P chunkX252 chunkY252 63487 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX252 chunkY252 63487 chunkChecked252
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 253: 338 search states, depth 25.
  have chunkChecked253 : Erdos1052ElevenFourFast.search [] 192 chunkX253 chunkY253 63487 = true := by
    decide +kernel
  have chunkKill253 :
      St P chunkX253 chunkY253 63487 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX253 chunkY253 63487 chunkChecked253
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 254: 314 search states, depth 33.
  have chunkChecked254 : Erdos1052ElevenFourFast.search [] 192 chunkX254 chunkY254 146191 = true := by
    decide +kernel
  have chunkKill254 :
      St P chunkX254 chunkY254 146191 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX254 chunkY254 146191 chunkChecked254
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 255: 346 search states, depth 34.
  have chunkChecked255 : Erdos1052ElevenFourFast.search [(chunkX254, chunkY254, 146191)] 192 chunkX255 chunkY255 63487 = true := by
    decide +kernel
  have chunkKill255 :
      St P chunkX255 chunkY255 63487 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX254, chunkY254, 146191)] ?_ 192 chunkX255 chunkY255 63487 chunkChecked255
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill254

  -- Chunk 256: 340 search states, depth 22.
  have chunkChecked256 : Erdos1052ElevenFourFast.search [(chunkX252, chunkY252, 63487), (chunkX253, chunkY253, 63487), (chunkX255, chunkY255, 63487)] 192 chunkX256 chunkY256 6143 = true := by
    decide +kernel
  have chunkKill256 :
      St P chunkX256 chunkY256 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX252, chunkY252, 63487), (chunkX253, chunkY253, 63487), (chunkX255, chunkY255, 63487)] ?_ 192 chunkX256 chunkY256 6143 chunkChecked256
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill252
    · exact chunkKill253
    · exact chunkKill255

  -- Chunk 257: 384 search states, depth 21.
  have chunkChecked257 : Erdos1052ElevenFourFast.search [] 192 chunkX257 chunkY257 6143 = true := by
    decide +kernel
  have chunkKill257 :
      St P chunkX257 chunkY257 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX257 chunkY257 6143 chunkChecked257
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 258: 254 search states, depth 19.
  have chunkChecked258 : Erdos1052ElevenFourFast.search [] 192 chunkX258 chunkY258 4463 = true := by
    decide +kernel
  have chunkKill258 :
      St P chunkX258 chunkY258 4463 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX258 chunkY258 4463 chunkChecked258
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 259: 323 search states, depth 39.
  have chunkChecked259 : Erdos1052ElevenFourFast.search [(chunkX212, chunkY212, 78367), (chunkX215, chunkY215, 6143), (chunkX230, chunkY230, 6091), (chunkX251, chunkY251, 6143), (chunkX256, chunkY256, 6143), (chunkX257, chunkY257, 6143), (chunkX258, chunkY258, 4463)] 192 chunkX259 chunkY259 1151 = true := by
    decide +kernel
  have chunkKill259 :
      St P chunkX259 chunkY259 1151 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX212, chunkY212, 78367), (chunkX215, chunkY215, 6143), (chunkX230, chunkY230, 6091), (chunkX251, chunkY251, 6143), (chunkX256, chunkY256, 6143), (chunkX257, chunkY257, 6143), (chunkX258, chunkY258, 4463)] ?_ 192 chunkX259 chunkY259 1151 chunkChecked259
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill212
    · exact chunkKill215
    · exact chunkKill230
    · exact chunkKill251
    · exact chunkKill256
    · exact chunkKill257
    · exact chunkKill258

  -- Chunk 260: 376 search states, depth 82.
  have chunkChecked260 : Erdos1052ElevenFourFast.search [(chunkX207, chunkY207, 63487), (chunkX209, chunkY209, 18287), (chunkX259, chunkY259, 1151)] 192 chunkX260 chunkY260 947 = true := by
    decide +kernel
  have chunkKill260 :
      St P chunkX260 chunkY260 947 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX207, chunkY207, 63487), (chunkX209, chunkY209, 18287), (chunkX259, chunkY259, 1151)] ?_ 192 chunkX260 chunkY260 947 chunkChecked260
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill207
    · exact chunkKill209
    · exact chunkKill259

  -- Chunk 261: 258 search states, depth 27.
  have chunkChecked261 : Erdos1052ElevenFourFast.search [] 192 chunkX261 chunkY261 60223 = true := by
    decide +kernel
  have chunkKill261 :
      St P chunkX261 chunkY261 60223 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX261 chunkY261 60223 chunkChecked261
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 262: 272 search states, depth 34.
  have chunkChecked262 : Erdos1052ElevenFourFast.search [] 192 chunkX262 chunkY262 6143 = true := by
    decide +kernel
  have chunkKill262 :
      St P chunkX262 chunkY262 6143 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX262 chunkY262 6143 chunkChecked262
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 263: 252 search states, depth 28.
  have chunkChecked263 : Erdos1052ElevenFourFast.search [] 192 chunkX263 chunkY263 1151 = true := by
    decide +kernel
  have chunkKill263 :
      St P chunkX263 chunkY263 1151 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX263 chunkY263 1151 chunkChecked263
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 264: 375 search states, depth 27.
  have chunkChecked264 : Erdos1052ElevenFourFast.search [(chunkX261, chunkY261, 60223), (chunkX262, chunkY262, 6143), (chunkX263, chunkY263, 1151)] 192 chunkX264 chunkY264 743 = true := by
    decide +kernel
  have chunkKill264 :
      St P chunkX264 chunkY264 743 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX261, chunkY261, 60223), (chunkX262, chunkY262, 6143), (chunkX263, chunkY263, 1151)] ?_ 192 chunkX264 chunkY264 743 chunkChecked264
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill261
    · exact chunkKill262
    · exact chunkKill263

  -- Chunk 265: 259 search states, depth 25.
  have chunkChecked265 : Erdos1052ElevenFourFast.search [] 192 chunkX265 chunkY265 7933 = true := by
    decide +kernel
  have chunkKill265 :
      St P chunkX265 chunkY265 7933 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX265 chunkY265 7933 chunkChecked265
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 266: 294 search states, depth 37.
  have chunkChecked266 : Erdos1052ElevenFourFast.search [(chunkX265, chunkY265, 7933)] 192 chunkX266 chunkY266 1531 = true := by
    decide +kernel
  have chunkKill266 :
      St P chunkX266 chunkY266 1531 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX265, chunkY265, 7933)] ?_ 192 chunkX266 chunkY266 1531 chunkChecked266
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill265

  -- Chunk 267: 407 search states, depth 29.
  have chunkChecked267 : Erdos1052ElevenFourFast.search [(chunkX266, chunkY266, 1531)] 192 chunkX267 chunkY267 191 = true := by
    decide +kernel
  have chunkKill267 :
      St P chunkX267 chunkY267 191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX266, chunkY266, 1531)] ?_ 192 chunkX267 chunkY267 191 chunkChecked267
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill266

  -- Chunk 268: 387 search states, depth 25.
  have chunkChecked268 : Erdos1052ElevenFourFast.search [] 192 chunkX268 chunkY268 191 = true := by
    decide +kernel
  have chunkKill268 :
      St P chunkX268 chunkY268 191 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX268 chunkY268 191 chunkChecked268
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 269: 308 search states, depth 26.
  have chunkChecked269 : Erdos1052ElevenFourFast.search [(chunkX260, chunkY260, 947), (chunkX264, chunkY264, 743), (chunkX267, chunkY267, 191), (chunkX268, chunkY268, 191)] 192 chunkX269 chunkY269 71 = true := by
    decide +kernel
  have chunkKill269 :
      St P chunkX269 chunkY269 71 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX260, chunkY260, 947), (chunkX264, chunkY264, 743), (chunkX267, chunkY267, 191), (chunkX268, chunkY268, 191)] ?_ 192 chunkX269 chunkY269 71 chunkChecked269
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill260
    · exact chunkKill264
    · exact chunkKill267
    · exact chunkKill268

  -- Chunk 270: 266 search states, depth 85.
  have chunkChecked270 : Erdos1052ElevenFourFast.search [(chunkX96, chunkY96, 383), (chunkX97, chunkY97, 353), (chunkX105, chunkY105, 131071), (chunkX107, chunkY107, 1951), (chunkX203, chunkY203, 359), (chunkX269, chunkY269, 71)] 192 chunkX270 chunkY270 47 = true := by
    decide +kernel
  have chunkKill270 :
      St P chunkX270 chunkY270 47 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX96, chunkY96, 383), (chunkX97, chunkY97, 353), (chunkX105, chunkY105, 131071), (chunkX107, chunkY107, 1951), (chunkX203, chunkY203, 359), (chunkX269, chunkY269, 71)] ?_ 192 chunkX270 chunkY270 47 chunkChecked270
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill96
    · exact chunkKill97
    · exact chunkKill105
    · exact chunkKill107
    · exact chunkKill203
    · exact chunkKill269

  -- Chunk 271: 407 search states, depth 34.
  have chunkChecked271 : Erdos1052ElevenFourFast.search [] 192 chunkX271 chunkY271 770047 = true := by
    decide +kernel
  have chunkKill271 :
      St P chunkX271 chunkY271 770047 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX271 chunkY271 770047 chunkChecked271
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 272: 278 search states, depth 19.
  have chunkChecked272 : Erdos1052ElevenFourFast.search [(chunkX271, chunkY271, 770047)] 192 chunkX272 chunkY272 131071 = true := by
    decide +kernel
  have chunkKill272 :
      St P chunkX272 chunkY272 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX271, chunkY271, 770047)] ?_ 192 chunkX272 chunkY272 131071 chunkChecked272
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill271

  -- Chunk 273: 262 search states, depth 38.
  have chunkChecked273 : Erdos1052ElevenFourFast.search [] 192 chunkX273 chunkY273 524221 = true := by
    decide +kernel
  have chunkKill273 :
      St P chunkX273 chunkY273 524221 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX273 chunkY273 524221 chunkChecked273
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 274: 255 search states, depth 34.
  have chunkChecked274 : Erdos1052ElevenFourFast.search [(chunkX273, chunkY273, 524221)] 192 chunkX274 chunkY274 131071 = true := by
    decide +kernel
  have chunkKill274 :
      St P chunkX274 chunkY274 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX273, chunkY273, 524221)] ?_ 192 chunkX274 chunkY274 131071 chunkChecked274
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill273

  -- Chunk 275: 321 search states, depth 23.
  have chunkChecked275 : Erdos1052ElevenFourFast.search [(chunkX274, chunkY274, 131071)] 192 chunkX275 chunkY275 6007 = true := by
    decide +kernel
  have chunkKill275 :
      St P chunkX275 chunkY275 6007 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX274, chunkY274, 131071)] ?_ 192 chunkX275 chunkY275 6007 chunkChecked275
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill274

  -- Chunk 276: 310 search states, depth 28.
  have chunkChecked276 : Erdos1052ElevenFourFast.search [(chunkX275, chunkY275, 6007)] 192 chunkX276 chunkY276 1877 = true := by
    decide +kernel
  have chunkKill276 :
      St P chunkX276 chunkY276 1877 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX275, chunkY275, 6007)] ?_ 192 chunkX276 chunkY276 1877 chunkChecked276
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill275

  -- Chunk 277: 395 search states, depth 32.
  have chunkChecked277 : Erdos1052ElevenFourFast.search [(chunkX276, chunkY276, 1877)] 192 chunkX277 chunkY277 563 = true := by
    decide +kernel
  have chunkKill277 :
      St P chunkX277 chunkY277 563 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX276, chunkY276, 1877)] ?_ 192 chunkX277 chunkY277 563 chunkChecked277
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill276

  -- Chunk 278: 267 search states, depth 29.
  have chunkChecked278 : Erdos1052ElevenFourFast.search [] 192 chunkX278 chunkY278 262111 = true := by
    decide +kernel
  have chunkKill278 :
      St P chunkX278 chunkY278 262111 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX278 chunkY278 262111 chunkChecked278
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 279: 274 search states, depth 22.
  have chunkChecked279 : Erdos1052ElevenFourFast.search [] 192 chunkX279 chunkY279 524221 = true := by
    decide +kernel
  have chunkKill279 :
      St P chunkX279 chunkY279 524221 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX279 chunkY279 524221 chunkChecked279
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 280: 292 search states, depth 20.
  have chunkChecked280 : Erdos1052ElevenFourFast.search [(chunkX278, chunkY278, 262111), (chunkX279, chunkY279, 524221)] 192 chunkX280 chunkY280 131071 = true := by
    decide +kernel
  have chunkKill280 :
      St P chunkX280 chunkY280 131071 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX278, chunkY278, 262111), (chunkX279, chunkY279, 524221)] ?_ 192 chunkX280 chunkY280 131071 chunkChecked280
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill278
    · exact chunkKill279

  -- Chunk 281: 353 search states, depth 37.
  have chunkChecked281 : Erdos1052ElevenFourFast.search [(chunkX280, chunkY280, 131071)] 192 chunkX281 chunkY281 6007 = true := by
    decide +kernel
  have chunkKill281 :
      St P chunkX281 chunkY281 6007 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX280, chunkY280, 131071)] ?_ 192 chunkX281 chunkY281 6007 chunkChecked281
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill280

  -- Chunk 282: 293 search states, depth 31.
  have chunkChecked282 : Erdos1052ElevenFourFast.search [] 192 chunkX282 chunkY282 24481 = true := by
    decide +kernel
  have chunkKill282 :
      St P chunkX282 chunkY282 24481 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX282 chunkY282 24481 chunkChecked282
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 283: 319 search states, depth 28.
  have chunkChecked283 : Erdos1052ElevenFourFast.search [(chunkX282, chunkY282, 24481)] 192 chunkX283 chunkY283 6007 = true := by
    decide +kernel
  have chunkKill283 :
      St P chunkX283 chunkY283 6007 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX282, chunkY282, 24481)] ?_ 192 chunkX283 chunkY283 6007 chunkChecked283
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill282

  -- Chunk 284: 266 search states, depth 27.
  have chunkChecked284 : Erdos1052ElevenFourFast.search [(chunkX272, chunkY272, 131071), (chunkX277, chunkY277, 563), (chunkX281, chunkY281, 6007), (chunkX283, chunkY283, 6007)] 192 chunkX284 chunkY284 191 = true := by
    decide +kernel
  have chunkKill284 :
      St P chunkX284 chunkY284 191 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX272, chunkY272, 131071), (chunkX277, chunkY277, 563), (chunkX281, chunkY281, 6007), (chunkX283, chunkY283, 6007)] ?_ 192 chunkX284 chunkY284 191 chunkChecked284
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill272
    · exact chunkKill277
    · exact chunkKill281
    · exact chunkKill283

  -- Chunk 285: 266 search states, depth 23.
  have chunkChecked285 : Erdos1052ElevenFourFast.search [(chunkX284, chunkY284, 191)] 192 chunkX285 chunkY285 79 = true := by
    decide +kernel
  have chunkKill285 :
      St P chunkX285 chunkY285 79 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX284, chunkY284, 191)] ?_ 192 chunkX285 chunkY285 79 chunkChecked285
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill284

  -- Chunk 286: 312 search states, depth 24.
  have chunkChecked286 : Erdos1052ElevenFourFast.search [(chunkX270, chunkY270, 47), (chunkX285, chunkY285, 79)] 192 chunkX286 chunkY286 29 = true := by
    decide +kernel
  have chunkKill286 :
      St P chunkX286 chunkY286 29 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX270, chunkY270, 47), (chunkX285, chunkY285, 79)] ?_ 192 chunkX286 chunkY286 29 chunkChecked286
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill270
    · exact chunkKill285

  -- Chunk 287: 444 search states, depth 60.
  have chunkChecked287 : Erdos1052ElevenFourFast.search [(chunkX1, chunkY1, 8191), (chunkX3, chunkY3, 7283), (chunkX18, chunkY18, 367), (chunkX19, chunkY19, 191), (chunkX286, chunkY286, 29)] 192 chunkX287 chunkY287 19 = true := by
    decide +kernel
  have chunkKill287 :
      St P chunkX287 chunkY287 19 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX1, chunkY1, 8191), (chunkX3, chunkY3, 7283), (chunkX18, chunkY18, 367), (chunkX19, chunkY19, 191), (chunkX286, chunkY286, 29)] ?_ 192 chunkX287 chunkY287 19 chunkChecked287
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill1
    · exact chunkKill3
    · exact chunkKill18
    · exact chunkKill19
    · exact chunkKill286

  -- Chunk 288: 353 search states, depth 31.
  have chunkChecked288 : Erdos1052ElevenFourFast.search [] 192 chunkX288 chunkY288 6007 = true := by
    decide +kernel
  have chunkKill288 :
      St P chunkX288 chunkY288 6007 → False := by
    apply Erdos1052ElevenFourFast.sound C [] ?_ 192 chunkX288 chunkY288 6007 chunkChecked288
    exact fun _ _ _ h => (List.not_mem_nil h).elim

  -- Chunk 289: 297 search states, depth 25.
  have chunkChecked289 : Erdos1052ElevenFourFast.search [(chunkX288, chunkY288, 6007)] 192 chunkX289 chunkY289 733 = true := by
    decide +kernel
  have chunkKill289 :
      St P chunkX289 chunkY289 733 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX288, chunkY288, 6007)] ?_ 192 chunkX289 chunkY289 733 chunkChecked289
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill288

  -- Chunk 290: 346 search states, depth 29.
  have chunkChecked290 : Erdos1052ElevenFourFast.search [(chunkX289, chunkY289, 733)] 192 chunkX290 chunkY290 47 = true := by
    decide +kernel
  have chunkKill290 :
      St P chunkX290 chunkY290 47 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX289, chunkY289, 733)] ?_ 192 chunkX290 chunkY290 47 chunkChecked290
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill289

  -- Chunk 291: 253 search states, depth 22.
  have chunkChecked291 : Erdos1052ElevenFourFast.search [(chunkX290, chunkY290, 47)] 192 chunkX291 chunkY291 23 = true := by
    decide +kernel
  have chunkKill291 :
      St P chunkX291 chunkY291 23 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX290, chunkY290, 47)] ?_ 192 chunkX291 chunkY291 23 chunkChecked291
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact chunkKill290

  -- Chunk 292: 66 search states, depth 18.
  have chunkChecked292 : Erdos1052ElevenFourFast.search [(chunkX287, chunkY287, 19), (chunkX291, chunkY291, 23)] 192 chunkX292 chunkY292 3 = true := by
    decide +kernel
  have chunkKill292 :
      St P chunkX292 chunkY292 3 → False := by
    apply Erdos1052ElevenFourFast.sound C [(chunkX287, chunkY287, 19), (chunkX291, chunkY291, 23)] ?_ 192 chunkX292 chunkY292 3 chunkChecked292
    intro X Y N h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact chunkKill287
    · exact chunkKill291
  apply chunkKill292
  change St P [] [3, 7, 17, 67, 83, 331, 661] 3
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052ElevenFourComponentCertificate
/- END ElevenFourComponentCachedMicroUnchecked.lean -/

/- BEGIN ElevenFourComponentWrapperUnchecked.leanpart -/
namespace Erdos1052ElevenFourComponent

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha6 : 6 ≤ a)
    (E : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 81 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 6 + d ∧ 2 ^ a + 1 = 3 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 27) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha6
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 6 = 64 by norm_num] at E
  nlinarith only [E]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha6 : 6 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 81 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ 4 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha6 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 27 → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 3 by simpa using h3))
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 27) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact S6 c hc hc2 (by simp [hc2, hc3]) p hp
  · intro hd
    have hh : 3 ^ 4 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ 3 * 3 ∣ 3 ^ 3 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 3)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excluded {T : ℕ} {P : Finset ℕ}
    (hT : 100 ≤ T) (hodd : T % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hY : ∀ y ∈ ([7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P)
    (E : (2 ^ T + 1) * 64 * ∏ p ∈ P, (p + 1) =
      2 ^ T * 81 * ∏ p ∈ P, p) : False := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by intro h; have := (hP 3 h).2; omega
  obtain ⟨s1, s3, s6, led⟩ := residual_facts hodd (by omega) hP' h3 E
  have E' : (2 ^ T + 1) * 128 * ∏ p ∈ P, (p + 1) =
      2 ^ (T + 1) * 81 * ∏ p ∈ P, p := by
    rw [pow_succ]
    nlinarith only [E]
  apply Erdos1052ElevenFourComponentCertificate.forest_contradiction
    ⟨hP', E', s1, s3, s6, led, hT⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h3
  · exact hY y hy

end Erdos1052ElevenFourComponent
/- END ElevenFourComponentWrapperUnchecked.leanpart -/

/- BEGIN ElevenSmallFactorExactFooter.leanpart -/
namespace Erdos1052ElevenSmallComponents
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem four_excluded (T : ℕ) (P : Finset ℕ) (hodd : Odd T) (hT : 100 ≤ T)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧
      p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ T + 1) * 64 * (∏ p ∈ P, (p + 1)) =
      2 ^ T * 81 * (∏ p ∈ P, p)) : False := by
  apply Erdos1052ElevenFourComponent.excluded hT (Nat.odd_iff.mp hodd)
    (fun p hp => ⟨(pr p hp).1, (pr p hp).2.1⟩) ?_ E
  intro y hy hp
  apply (pr y hp).2.2
  simpa only [List.mem_cons, List.mem_nil_iff, or_false,
    Finset.mem_insert, Finset.mem_singleton] using hy

end Erdos1052ElevenSmallComponents


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem anc_solved : ∀ (n d : ℕ), Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 → padicValNat 2 n % 2 = 1 → 3 ≤ d → d ≤ 13 → d ∣ padicValNat 2 n → padicValNat 2 n ≤ 10000 :=
  fun _ _ h1 h2 h3 h4 h5 h6 h7 =>
    ElevenComponents.small_divisor_bound
      Erdos1052ElevenSmallComponents.small_excluded
      Erdos1052ElevenSmallComponents.four_excluded
      h1 h2 h3 h4 h5 h6 h7

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  refine ⟨10000, ?_⟩
  intro n h0 h1 h2 h3 h4 _ _ _ _ _ _ _ _ _ _
  rcases h4 with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact anc_solved n 7 h0 h1 h2 h3 (by decide) (by decide) (by omega)
  · exact anc_solved n 13 h0 h1 h2 h3 (by decide) (by decide) (by omega)
