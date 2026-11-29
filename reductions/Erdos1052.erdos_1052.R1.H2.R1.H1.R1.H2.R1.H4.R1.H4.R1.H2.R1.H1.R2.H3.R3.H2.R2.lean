import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3
import Mathlib

/-!
# Separating the two special prime powers

Ordinary primes form finite supplier chains ending at a divisor of one of the two
special successors. Their Euler products satisfy separate equations. The common
parameter is the exponent of 19 in the integer quotient from the binary part.
The logarithm fixes the power of two transferred in the opposite direction.
The two open estimates concern the transfer in the 19 part and the number of
ordinary primes in the binary part at a fixed transfer. Both statements are
independent of the ambient unitary perfect number.

Uses @ANaka's compulsory support in #57217, the unitary balance and source lemmas
of @adammcarter and @aroth01, and the supplier observations in #295217 by @defvs.
Notes #336681 and #336750 describe the transfer and finite-fiber argument.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H2_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3

/-- Bound the transferred 19-adic exponent in the complementary Euler equation. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j e : ℕ, ∀ Y : Finset ℕ,
    let h := (19^j).log2
    (j=246 ∨ j=488 ∨ j=507 ∨ 734≤j) → j≤e → 256≤e → e%32=0 →
    3∉Y → 5∉Y →
    (∀ p∈Y, p.Prime ∧ p≠2 ∧ p≠19) →
    (∀ p∈Y, p<943 → p∈({3,5,7,13,127,151}:Finset ℕ)) →
    (7∈Y ↔ 13∈Y) → (13∈Y ↔ 1663∈Y) →
    Y.card≤h+1 →
    (2:ℚ)^h * (∏ p∈({3,5,7,13,127,151,1663}:Finset ℕ)\Y,(1+1/(p:ℚ))) < 19^j →
    (1+1/(19:ℚ)^e)*(∏ p∈Y,(1+1/(p:ℚ)))=(2:ℚ)^(h+1)/19^j →
    j≤J

/-- At a fixed admissible transfer, bound the number of ordinary primes not dividing the binary successor. -/
def H2 : Prop :=
  ∀ j : ℕ, (j=246 ∨ j=488 ∨ j=507 ∨ 734≤j) → ∃ K : ℕ, ∀ a : ℕ, ∀ X : Finset ℕ,
    let h := (19^j).log2
    h≤a → 1046≤a → a%20≠10 → a%28≠14 → a%4=2 → ¬3∣a →
    3∈X → 5∈X →
    (∀ p∈X, p.Prime ∧ p≠2 ∧ p≠19) →
    (∀ p∈X, p<943 → p∈({3,5,7,13,127,151}:Finset ℕ)) →
    (7∈X ↔ 13∈X) → (13∈X ↔ 1663∈X) →
    (19:ℚ)^j * (∏ p∈({3,5,7,13,127,151,1663}:Finset ℕ)\X,(1+1/(p:ℚ))) < 2*2^h →
    (1+1/(2:ℚ)^a)*(∏ p∈X,(1+1/(p:ℚ)))=(19:ℚ)^j/2^h →
    (X.filter fun p=>¬p∣2^a+1).card≤K

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3.H2 := by
  classical
  let Row (P : Finset ℕ) (a e : ℕ) : Prop :=
    (∀ p∈P,p.Prime ∧ p≠2) ∧
    (a%4=2) ∧
    (e%32=0) ∧
    (¬3∣a) ∧
    (13∈P) ∧
    (1663∈P) ∧
    (4≤e) ∧
    ((2^a+1)*(1+19^e)*∏ p∈P,(p+1)=2^(a+1)*19^e*∏p∈P,p)

  have rowPrimes {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : ∀ p∈P,p.Prime ∧ p≠2 := r.1
  have binaryResidue {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : a%4=2 := r.2.1
  have nineteenResidue {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : e%32=0 := r.2.2.1
  have threeFree {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : ¬3∣a := r.2.2.2.1
  have hasThirteen {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : 13∈P := r.2.2.2.2.1
  have has1663 {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : 1663∈P := r.2.2.2.2.2.1
  have nineteenLower {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : 4≤e := r.2.2.2.2.2.2.1
  have unitaryBalance {P : Finset ℕ} {a e : ℕ} (r : Row P a e) : (2^a+1)*(1+19^e)*∏ p∈P,(p+1)=2^(a+1)*19^e*∏p∈P,p := r.2.2.2.2.2.2.2

  have row_of {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
      (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
      (e32 : n.factorization 19%32=0) (h4 : padicValNat 2 n%4=2) (h3 : ¬3∣padicValNat 2 n)
      (d13 : 13∣n) (d1663 : 1663∣n) :
      ∃ P : Finset ℕ, 19∉P ∧ Row P (padicValNat 2 n) (n.factorization 19) := by
    obtain ⟨dn,hs⟩:=simple_of_unique_repeated good.2.ne' single
    obtain ⟨hp,bal⟩:=kernel_balance_one good (Nat.mem_primeFactors.mpr ⟨by decide,dn,good.2.ne'⟩) (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at bal
    let P := (n.primeFactors.erase 2).filter (fun p=>p∉({19}:Finset ℕ))
    have mem (p : ℕ) (pp : p.Prime) (h2 : p≠2) (h19 : p≠19) (d : p∣n) : p∈P := by
      have h:=Nat.mem_primeFactors.mpr ⟨pp,d,good.2.ne'⟩
      simp [P,h2,h19,h]
    have pos := (show Nat.Prime 19 by decide).factorization_pos_of_dvd good.2.ne' dn
    refine ⟨P,(by simp [P]),?_,h4,e32,h3,?_,?_,?_,?_⟩
    · exact hp
    · exact mem 13 (by decide) (by decide) (by decide) d13
    · exact mem 1663 (by decide) (by decide) (by decide) d1663
    · omega
    · exact bal
  have small_base {P : Finset ℕ} {a e p : ℕ} (r : Row P a e) (m : p∈P) (h : p<943) :
      p∈({3,5,7,13,127,151}:Finset ℕ) :=
    NineteenPositive.small_support (rowPrimes r) (binaryResidue r) (threeFree r) (hasThirteen r) (nineteenLower r) (unitaryBalance r) m h

  have next_source {P : Finset ℕ} {a e c : ℕ} (r : Row P a e) (mc : c∈P)
      (no2 : ¬c∣2^a+1) (no19 : ¬c∣19^e+1) : ∃p∈P,c∣p+1 := by
    have hd:=(dvd_prod_of_mem (fun p:ℕ=>p) mc).mul_left (2^(a+1)*19^e)
    rw [←(unitaryBalance r)] at hd
    have pr:=((rowPrimes r) c mc).1
    rcases pr.dvd_mul.mp hd with u|u
    · rcases pr.dvd_mul.mp u with u|u
      · exact (no2 u).elim
      · exact (no19 (by simpa only [add_comm] using u)).elim
    exact (Prime.dvd_finsetProd_iff pr.prime _).mp u

  let edge (P : Finset ℕ) (c p : ℕ) := c∈P ∧ p∈P ∧ c∣p+1

  let blue (P : Finset ℕ) (a t : ℕ) := ∃s∈P,s∣2^a+1 ∧ Relation.ReflTransGen (edge P) t s
  let side (P : Finset ℕ) (a : ℕ) := by classical exact P.filter (blue P a)

  have same_color {P : Finset ℕ} {a e : ℕ} (r : Row P a e) {c p : ℕ} (different : c≠19)
      (ec : edge P c p) : blue P a c ↔ blue P a p := by
    have hk : ∀q:ℕ,q.Prime → q∣19^e → q∈({19}:Finset ℕ) := fun q pr d=>
      mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d))
    obtain ⟨_,_,unique,cant,_,_,_,_⟩:=facts (rowPrimes r) hk (unitaryBalance r)
    have nc : c∉({19}:Finset ℕ) := by simpa using different
    constructor
    · rintro ⟨s,ms,seed,path⟩
      rcases path.cases_head with eq|⟨q,eq,tail⟩
      · exact (cant c ((rowPrimes r) c ec.1).1 ((rowPrimes r) c ec.1).2 nc (eq ▸ seed) p ec.2.1 ec.2.2).elim
      · have pe:=unique c ((rowPrimes r) c ec.1).1 ((rowPrimes r) c ec.1).2 nc p ec.2.1 q eq.2.1 ec.2.2 eq.2.2
        exact ⟨s,ms,seed,pe ▸ tail⟩
    · rintro ⟨s,ms,d,path⟩;exact ⟨s,ms,d,path.head ec⟩

  let top (S : Finset ℕ) := ∏p∈S,(p+1)
  let bot (S : Finset ℕ) := ∏p∈S,p

  have raw {P : Finset ℕ} {a e : ℕ} (r : Row P a e) :
      let X:=side P a
      let Y:=P\X
      ∃u≤a, ∃j≤e, (2^a+1)*top X=2^u*19^j*bot X := by
    classical
    let X:=side P a
    let Y:=P\X
    have sub : X⊆P := filter_subset ..
    have ysub : Y⊆P := sdiff_subset
    have half : 1+19^e=2*((1+19^e)/2) := by
      have odd:=Nat.odd_iff.mp ((show Odd (19:ℕ) by decide).pow (n:=e))
      omega
    let A:=(2^a+1)*top X
    let B:=((1+19^e)/2)*top Y
    have dX : bot X ∣ A := by
      apply prod_primes_dvd _ (fun p m=>((rowPrimes r) p (sub m)).1.prime)
      intro p m
      obtain ⟨t,mt,seed,path⟩:= (mem_filter.mp m).2
      rcases path.cases_head with eq|⟨c,hc,reach⟩
      · exact (eq ▸ seed).mul_right _
      · have cX : c∈X := mem_filter.mpr ⟨hc.2.1,t,mt,seed,reach⟩
        exact (hc.2.2.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) cX)).mul_left _
    have dY : bot Y ∣ B := by
      apply prod_primes_dvd _ (fun p m=>((rowPrimes r) p (ysub m)).1.prime)
      intro p m
      have mp:=ysub m
      have no:= (mem_sdiff.mp m).2
      have nb : ¬p∣2^a+1 := fun d=>no (mem_filter.mpr ⟨mp,p,mp,d,.refl⟩)
      by_cases s : p∣19^e+1
      · have d : p∣2*((1+19^e)/2) := half ▸ (show p∣1+19^e by simpa only [add_comm] using s)
        have n2 : ¬p∣2 := fun h=>((rowPrimes r) p mp).2 ((Nat.prime_dvd_prime_iff_eq ((rowPrimes r) p mp).1 Nat.prime_two).mp h)
        exact (((rowPrimes r) p mp).1.dvd_mul.mp d |>.resolve_left n2).mul_right _
      · obtain ⟨c,mc,hd⟩:=next_source r mp nb s
        have nX : c∉X := by
          intro h
          obtain ⟨t,mt,dt,path⟩:=(mem_filter.mp h).2
          exact no (mem_filter.mpr ⟨mp,t,mt,dt,path.head ⟨mp,mc,hd⟩⟩)
        exact (hd.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) (mem_sdiff.mpr ⟨mc,nX⟩ : c∈Y))).mul_left _
    have prodTop : top Y*top X=top P := prod_sdiff sub
    have prodBot : bot Y*bot X=bot P := prod_sdiff sub
    have main : A*B=2^a*19^e*(bot X*bot Y) := by
      have g:=(unitaryBalance r)
      change (2^a+1)*(1+19^e)*top P=2^(a+1)*19^e*bot P at g
      rw [half,pow_succ,←prodTop,←prodBot] at g
      dsimp [A,B]
      linarith only [g]
    obtain ⟨C,f⟩:=dX
    obtain ⟨D,g⟩:=dY
    have pos (S : Finset ℕ) (su : S⊆P) : 0<bot S := prod_pos (fun p m=>((rowPrimes r) p (su m)).1.pos)
    have eq : C*D=2^a*19^e := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos X sub) (pos Y ysub))
      calc
        _ = A*B := by rw [f,g];ring
        _ = _ := main.trans (Nat.mul_comm ..)
    have cd : C∣2^a*19^e := ⟨D,eq.symm⟩
    obtain ⟨v,w,v2,w19,cvw⟩:=Nat.dvd_mul.mp cd
    obtain ⟨u,ua,vu⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp v2
    obtain ⟨j,je,wj⟩:=(Nat.dvd_prime_pow (by decide : Nat.Prime 19)).mp w19
    exact ⟨u,ua,j,je,by change A=_;rw [f,←cvw,vu,wj];ring⟩

  let mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

  have mass_mono {S T : Finset ℕ} (sub : S⊆T) : mass S ≤ mass T :=
    prod_le_prod_of_subset_of_one_le sub (by intros; positivity) (fun i _ _=>le_add_of_nonneg_right (by positivity))

  have positive (S : Finset ℕ) : 0 < mass S := prod_pos (by intros;positivity)

  have eval_mass {S P : Finset ℕ} {a e : ℕ} (r : Row P a e) (sub : S⊆P) :
      mass S * (bot S:ℚ) = top S := by
    unfold mass top bot
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p mp
    have nz : (p:ℚ)≠0 := by exact_mod_cast ((rowPrimes r) p (sub mp)).1.ne_zero
    field_simp

  have ratio {P : Finset ℕ} {a e : ℕ} (r : Row P a e) :
      let X := side P a
      let Y := P\X
      ∃j≤e, ∃h≤a,
        (2:ℚ)^h * mass X < 19^j ∧ 19^j * mass Y < 2 * 2^h ∧
        (((2:ℚ)^a+1)*mass X)*2^h=2^a*19^j := by
    classical
    let X:=side P a
    let Y:=P\X
    have sub : X⊆P := filter_subset ..
    have ysub : Y⊆P := sdiff_subset
    obtain ⟨u,ua,j,je,rawX⟩:=raw r
    let h:=a-u
    have ah : a=u+h := by dsimp [h];omega
    have powa : (2:ℚ)^a=2^u*2^h := by conv_lhs=>rw [ah,pow_add]
    have nonzero (s : Finset ℕ) (hs : s⊆P) : (0:ℚ)<bot s := by
      exact_mod_cast (show 0<bot s from prod_pos (fun p m=>((rowPrimes r) p (hs m)).1.pos))
    have rx : ((2:ℚ)^a+1)*(top X:ℚ)=2^u*19^j*(bot X:ℚ) := by exact_mod_cast rawX
    rw [←eval_mass r sub,←mul_assoc] at rx
    have xeq := mul_right_cancel₀ (nonzero X sub).ne' rx
    have total : (((2:ℚ)^a+1)*(1+19^e))*mass P=2^(a+1)*19^e := by
      have eq : (((2:ℚ)^a+1)*(1+19^e))*(top P:ℚ)=2^(a+1)*19^e*(bot P:ℚ) := by exact_mod_cast (unitaryBalance r)
      rw [←eval_mass r (Subset.rfl : P⊆P),←mul_assoc] at eq
      exact mul_right_cancel₀ (nonzero P Subset.rfl).ne' eq
    have split : mass Y*mass X=mass P := prod_sdiff sub
    rw [←split,pow_succ,powa] at total
    have eqY : (2:ℚ)^u * ((1+19^e)*mass Y*19^j) = 2^u * (2^h*2*19^e) := by
      rw [powa] at xeq
      linear_combination total - (1+(19:ℚ)^e)*mass Y*xeq
    have yr:=mul_left_cancel₀ (by positivity : (2:ℚ)^u≠0) eqY
    have xr : (((2:ℚ)^a+1)*mass X)*2^h=2^a*19^j := by rw [xeq,powa];ring
    refine ⟨j,je,h,by dsimp [h];omega,?_,?_,xr⟩
    · apply (mul_lt_mul_iff_right₀ (by positivity : 0<(2:ℚ)^a)).mp
      nlinarith [xr,mul_pos (positive X) (show (0:ℚ)<2^h by positivity)]
    · apply (mul_lt_mul_iff_right₀ (by positivity : 0<(19:ℚ)^e)).mp
      nlinarith [yr,mul_pos (positive Y) (show (0:ℚ)<19^j by positivity)]

  let intervals : List (ℚ×ℚ) := [(318767104/159456755,1/1),(2097152/1056005,152/151),(2490368/1255565,128/127),(16384/8315,19456/19177),(155648/95885,2048/1663),(1024/635,311296/251113),(1216/755,262144/211201),(8/5,39845888/31891351)]
  have rotation {P : Finset ℕ} {a e : ℕ} (r : Row P a e) :
      ∀j h : ℕ, j≤e → h≤a → (2:ℚ)^h*mass (side P a)<19^j →
        (19:ℚ)^j*mass (P\side P a)<2*2^h →
        h=(19^j).log2 ∧ ∃w∈intervals,(2:ℚ)^h*w.1 < 19^j ∧ 19^j*w.2<2*2^h := by
    classical
    let X:=side P a
    let Y:=P\X
    intro j h je ha lo hi
    have pos := mass_mono (empty_subset X)
    have posY := mass_mono (empty_subset Y)
    have em : mass ∅=1 := by simp [mass]
    rw [em] at pos posY
    have lg : (19^j).log2=h := by
      apply (Nat.log2_eq_iff (by positivity)).mpr
      constructor
      · exact_mod_cast (show (2:ℚ)^h ≤ 19^j by
          have := mul_le_mul_of_nonneg_left pos (show (0:ℚ)≤2^h by positivity)
          change (2:ℚ)^h*mass X < 19^j at lo
          linarith)
      · exact_mod_cast (show (19:ℚ)^j < 2^(h+1) by
          have := mul_le_mul_of_nonneg_left posY (show (0:ℚ)≤19^j by positivity)
          change (19:ℚ)^j*mass Y < 2*2^h at hi
          rw [pow_succ];linarith)
    refine ⟨lg.symm,?_⟩
    have take (U V : Finset ℕ) (inList : (mass U,mass V)∈intervals) (ux : U⊆X) (vy : V⊆Y) :
        ∃w∈intervals,(2:ℚ)^h*w.1 < 19^j ∧ 19^j*w.2<2*2^h :=
      ⟨_,inList,(mul_le_mul_of_nonneg_left (mass_mono ux) (by positivity)).trans_lt lo,
        (mul_le_mul_of_nonneg_left (mass_mono vy) (by positivity)).trans_lt hi⟩
    obtain ⟨m3,m5,_,_⟩:=setup5 (rowPrimes r) (by decide) (by decide) (unitaryBalance r) (binaryResidue r)
    obtain ⟨m7,_,_⟩:=Nineteen.thirteen_excludes (rowPrimes r) (binaryResidue r) (hasThirteen r) (unitaryBalance r)
    obtain ⟨m127,m151⟩:=NineteenPositive.compulsory (rowPrimes r) (binaryResidue r) (threeFree r) (hasThirteen r) (nineteenLower r) (unitaryBalance r)
    have memI {p : ℕ} (m : p∈P) : p∈X ↔ blue P a p := ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨m,h⟩⟩
    have x5 : 5∈X := (memI m5).mpr ⟨5,m5,five_dvd_two_pow_add_one (binaryResidue r),.refl⟩
    have relay {p z : ℕ} (ne : p≠19) (mp : p∈P) (mz : z∈P) (d : p∣z+1) : p∈X ↔ z∈X :=
      (memI mp).trans ((same_color r ne ⟨mp,mz,d⟩).trans (memI mz).symm)
    have x3 := (relay (by decide) m3 m5 (by decide)).mpr x5
    have to13 := relay (by decide) m7 (hasThirteen r) (by decide)
    have to1663 := relay (by decide) (hasThirteen r) (has1663 r) (by decide)
    have group : (7∈X ∧ 13∈X ∧ 1663∈X) ∨ (7∈Y ∧ 13∈Y ∧ 1663∈Y) := by
      by_cases yes : 7∈X
      · exact Or.inl ⟨yes,to13.mp yes,to1663.mp (to13.mp yes)⟩
      · exact Or.inr ⟨mem_sdiff.mpr ⟨m7,yes⟩,mem_sdiff.mpr ⟨(hasThirteen r),fun m=>yes (to13.mpr m)⟩,
          mem_sdiff.mpr ⟨(has1663 r),fun m=>yes (to13.mpr (to1663.mpr m))⟩⟩
    have part {p : ℕ} (m : p∈P) : p∈X ∨ p∈Y := by
      by_cases hh : p∈X
      · exact Or.inl hh
      · exact Or.inr (mem_sdiff.mpr ⟨m,hh⟩)
    rcases group with ⟨g1,g2,g3⟩|⟨g1,g2,g3⟩ <;> rcases part m127 with a127|a127 <;> rcases part m151 with a151|a151
    · apply take {3,5,7,13,1663,127,151} ∅ (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · exact empty_subset _
    · apply take {3,5,7,13,1663,127} {151} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro p m
        simp only [mem_singleton] at m
        rcases m with rfl; assumption
    · apply take {3,5,7,13,1663,151} {127} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro p m
        simp only [mem_singleton] at m
        rcases m with rfl; assumption
    · apply take {3,5,7,13,1663} {127,151} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl <;> assumption
    · apply take {3,5,127,151} {7,13,1663} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl <;> assumption
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl <;> assumption
    · apply take {3,5,127} {7,13,1663,151} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl <;> assumption
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl <;> assumption
    · apply take {3,5,151} {7,13,1663,127} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl <;> assumption
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl <;> assumption
    · apply take {3,5} {7,13,1663,127,151} (by decide +kernel)
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl <;> assumption
      · intro p m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl|rfl <;> assumption

  let boundsList : List (ℕ×ℕ×ℕ×ℕ) := [(318767104,159456755,1,1),(2097152,1056005,152,151),(2490368,1255565,128,127),(16384,8315,19456,19177),(155648,95885,2048,1663),(1024,635,311296,251113),(1216,755,262144,211201),(8,5,39845888,31891351)]
  have represent : ∀w∈intervals,∃u∈boundsList,w.1=(u.1:ℚ)/u.2.1 ∧ w.2=(u.2.2.1:ℚ)/u.2.2.2 ∧ 0<u.2.1 ∧ 0<u.2.2.2 := by decide +kernel
  let fits (k : ℕ) (v : ℕ×ℕ×ℕ×ℕ) : Bool :=
    let y:=19^k
    let x:=2^y.log2
    decide (x*v.1 < y*v.2.1 ∧ y*v.2.2.1 < 2*x*v.2.2.2)
  have fits_of {j h : ℕ} {w : ℚ×ℚ} (lg : h=(19^j).log2) (m : w∈intervals)
      (lo : (2:ℚ)^h*w.1<19^j) (hi : (19:ℚ)^j*w.2<2*2^h) : boundsList.any (fits j)=true := by
    obtain ⟨v,mv,l,r,dp,ep⟩:=represent w m
    subst h
    apply List.any_eq_true.mpr
    refine ⟨v,mv,decide_eq_true ⟨?_,?_⟩⟩
    · rw [l,←mul_div_assoc] at lo
      exact_mod_cast (div_lt_iff₀ (show (0:ℚ)<v.2.1 by exact_mod_cast dp)).mp lo
    · rw [r,←mul_div_assoc] at hi
      exact_mod_cast (div_lt_iff₀ (show (0:ℚ)<v.2.2.2 by exact_mod_cast ep)).mp hi
  have early_nat : ∀k∈List.range 734,boundsList.any (fits k)=true → k=246 ∨ k=488 ∨ k=507 := by
    have ck : (List.range 734).all (fun k=>decide (boundsList.any (fits k)=true → k=246 ∨ k=488 ∨ k=507))=true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using ck

  let value (q : ℕ) : ℚ := 1+1/(q:ℚ)

  have fibers (k : ℕ) (R : ℚ) :
      {f : Fin k→ℕ | (∀i,0<f i) ∧ (∏i,value (f i))=R}.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro f mf g mg ne le
    obtain ⟨pf,eqf⟩:=mf
    obtain ⟨pg,eqg⟩:=mg
    obtain ⟨i,d⟩ : ∃i,f i≠g i := by by_contra! h;exact ne (funext h)
    have comp : ∀i,value (g i)≤value (f i) := fun i=>add_le_add_right
      (one_div_le_one_div_of_le (by exact_mod_cast pf i) (by exact_mod_cast le i)) _
    have strict : value (g i)<value (f i) := by
      unfold value
      apply add_lt_add_right
      exact one_div_lt_one_div_of_lt (by exact_mod_cast pf i) (by exact_mod_cast lt_of_le_of_ne (le i) d)
    have lt:=prod_lt_prod (s:=univ) (fun i _=>show 0<value (g i) by unfold value;positivity)
      (fun i _=>comp i) ⟨i,mem_univ _,strict⟩
    rw [eqf,eqg] at lt
    exact lt_irrefl _ lt

  have first_bounded (k : ℕ) (R : ℚ) : ∃ B : ℕ,∀ f : Fin (k+1)→ℕ,
      (∀i,0<f i) → (∏i,value (f i))=R → f 0≤B := by
    obtain ⟨B,h⟩:=((fibers (k+1) R).image (fun f=>f 0)).bddAbove
    exact ⟨B, fun f pos eq=>h ⟨f,⟨pos,eq⟩,rfl⟩⟩

  have designated (H : ℕ) (R : ℚ) : ∃ B : ℕ,∀ m : ℕ,∀S : Finset ℕ,
      0 < m → (∀p∈S,0<p) → S.card≤H → value m*mass S=R → m≤B := by
    classical
    choose b hb using fun k=> first_bounded k R
    refine ⟨(range (H+1)).sup b,?_⟩
    intro m S pos all cap eq
    let g : Fin S.card→S := S.equivFin.symm
    let f : Fin (S.card+1)→ℕ := Fin.cons m (fun i=>(g i:ℕ))
    have pf : ∀i,0<f i := Fin.cases pos (fun i=>all _ (g i).2)
    have val : (∏i,value (f i))=R := by
      rw [Fin.prod_univ_succ]
      change value m*(∏i : Fin S.card,value (g i))=R
      have w : (∏i : Fin S.card,value (g i))=mass S := by
        unfold mass
        rw [←Finset.prod_coe_sort S]
        exact Equiv.prod_comp S.equivFin.symm (fun p:S=>value p)
      rwa [w]
    exact (hb S.card f pf val).trans (le_sup (f:=b) (mem_range.mpr (by omega)))

  have exchange {P : Finset ℕ} {a e : ℕ} (r : Row P a e) :
      let Y:=P\side P a
      ∀j h : ℕ, (((2:ℚ)^a+1)*mass (side P a))*2^h=2^a*19^j →
        Y.card≤h+1 ∧ value (19^e) * mass Y=(2:ℚ)^(h+1)/19^j := by
    classical
    let X:=side P a
    let Y:=P\X
    have xs : X⊆P := filter_subset ..
    have ys : Y⊆P := sdiff_subset
    intro _ j h xr
    have total : (((2:ℚ)^a+1)*(1+19^e))*mass P=2^(a+1)*19^e := by
      have eq : (((2:ℚ)^a+1)*(1+19^e))*(top P:ℚ)=2^(a+1)*19^e*(bot P:ℚ) := by exact_mod_cast (unitaryBalance r)
      rw [←eval_mass r (Subset.rfl : P⊆P),←mul_assoc] at eq
      have pos : 0<bot P := prod_pos (fun p m=>((rowPrimes r) p m).1.pos)
      exact mul_right_cancel₀ (by exact_mod_cast pos.ne') eq
    have split : mass Y*mass X=mass P := prod_sdiff xs
    rw [←split,pow_succ] at total
    change (((2:ℚ)^a+1)*mass X)*2^h=2^a*19^j at xr
    have yr : ((1:ℚ)+19^e)*mass Y*19^j=2^(h+1)*19^e := by
      apply mul_left_cancel₀ (by positivity : (2:ℚ)^a≠0)
      rw [pow_succ (2:ℚ) h]
      linear_combination (2:ℚ)^h*total - (1+(19:ℚ)^e)*mass Y*xr
    have natural : (1+19^e)*top Y*19^j=2^(h+1)*19^e*bot Y := by
      have eq := congrArg (fun t:ℚ=>t*(bot Y:ℚ)) yr
      change _*(bot Y:ℚ)=_ at eq
      have ev:=eval_mass r ys
      exact_mod_cast (show ((1:ℚ)+19^e)*(top Y:ℚ)*19^j=2^(h+1)*19^e*(bot Y:ℚ) by
        rw [←ev];linear_combination eq)
    have tw : 2^Y.card ∣ top Y := by
      rw [←prod_const (s:=Y) (b:=(2:ℕ))]
      exact prod_dvd_prod_of_dvd _ _ (fun p m=>even_iff_two_dvd.mp (((rowPrimes r) p (ys m)).1.odd_of_ne_two ((rowPrimes r) p (ys m)).2).add_one)
    have div := ((tw.mul_left (1+19^e)).mul_right (19^j))
    rw [natural,mul_assoc] at div
    have cop : Nat.Coprime 2 (19^e*bot Y) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 2 19).pow_right _) (Nat.Coprime.prod_right (fun p mp=>
        (Nat.coprime_primes Nat.prime_two ((rowPrimes r) p (ys mp)).1).mpr (Ne.symm ((rowPrimes r) p (ys mp)).2)))
    have cap:=Nat.le_of_dvd (show 0<2^(h+1) by positivity) ((cop.pow_left _).dvd_of_dvd_mul_right div)
    refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap,?_⟩
    unfold value
    push_cast
    field_simp
    linarith only [yr]

  have seed_count {X : Finset ℕ} {a j h : ℕ}
      (primes : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠19) (a4 : a%4=2)
      (eq : (2^a+1)*2^(h+1)*top X=2^(a+1)*19^j*bot X) :
      X.card ≤ j+2*(X.filter fun p=>¬p∣2^a+1).card := by
    classical
    let B:=X.filter fun p=>¬p∣2^a+1
    let E:=X.filter fun p=>19∣p+1
    let G:=X\(B∪E)
    let f (p : ℕ) := ((p+1)/2).minFac
    have bs : B⊆X:=filter_subset ..
    have es : E⊆X:=filter_subset ..
    have gs : G⊆X:=sdiff_subset
    have hk : ∀q:ℕ,q.Prime → q∣19^j → q∈({19}:Finset ℕ) := fun q pr d=>
      mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d))
    obtain ⟨child,_,unique,cant,_,_,_,_⟩:=facts (fun p m=>⟨(primes p m).1,(primes p m).2.1⟩) hk eq
    have ecard : E.card≤j := by
      have d : 19^(E.card)∣top E := by
        rw [←prod_const (s:=E) (b:=(19:ℕ))]
        exact prod_dvd_prod_of_dvd _ _ (fun p m=>(mem_filter.mp m).2)
      have dt : top E∣top X:=prod_dvd_prod_of_subset E X (fun p=>p+1) es
      have div := (d.trans dt).mul_left ((2^a+1)*2^(h+1))
      rw [eq] at div
      have cop : Nat.Coprime 19 (2^(a+1)*bot X) := Nat.Coprime.mul_right
        ((by decide : Nat.Coprime 19 2).pow_right _) (Nat.Coprime.prod_right (fun p m=>
          (Nat.coprime_primes (by decide) (primes p m).1).mpr (primes p m).2.2.symm))
      have rearr : 2^(a+1)*19^j*bot X=19^j*(2^(a+1)*bot X) := by ring
      rw [rearr] at div
      exact (Nat.pow_le_pow_iff_right (by decide : 1<19)).mp
        (Nat.le_of_dvd (by positivity) ((cop.pow_left _).dvd_of_dvd_mul_right div))
    have witness (p : ℕ) (m : p∈G) : (f p).Prime ∧ f p≠2 ∧ f p≠19 ∧ f p∣p+1 := by
      have mp:=gs m
      obtain ⟨pp,n2,_⟩:=primes p mp
      have seed : p∣2^a+1 := by
        by_contra no
        exact (mem_sdiff.mp m).2 (mem_union_left E (mem_filter.mpr ⟨mp,no⟩))
      have no19 : ¬19∣p+1 := fun d=>(mem_sdiff.mp m).2 (mem_union_right B (mem_filter.mpr ⟨mp,d⟩))
      letI : Fact p.Prime := ⟨pp⟩
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
      have ax : a=a/2*2 := by omega
      have hh : (((2:ZMod p)^(a/2))^2) = -1 := by
        rw [←pow_mul,←ax]
        push_cast at hz
        linear_combination hz
      have four:=ZMod.mod_four_ne_three_of_sq_eq_neg_one hh
      have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two n2)
      have gt:=pp.two_le
      have prime:=Nat.minFac_prime (show (p+1)/2≠1 by omega)
      have dv:=Nat.minFac_dvd ((p+1)/2)
      have twice : (p+1)/2∣p+1:=⟨2,by omega⟩
      have d:=dv.trans twice
      refine ⟨prime,?_,fun e=>no19 (e ▸ d),d⟩
      intro two
      change ((p+1)/2).minFac=2 at two
      rw [two] at dv
      omega
    have count : G.card≤B.card := by
      apply card_le_card_of_injOn f
      · intro p mp
        obtain ⟨pr,n2,n19,d⟩:=witness p mp
        have ne : f p∉({19}:Finset ℕ):=by simpa using n19
        exact mem_filter.mpr ⟨child _ pr n2 ne p (gs mp) d,fun k=>cant _ pr n2 ne k p (gs mp) d⟩
      · intro p mp q mq same
        obtain ⟨pr,n2,n19,d⟩:=witness p mp
        exact unique _ pr n2 (by simpa using n19) p (gs mp) q (gs mq) d (same ▸ (witness q mq).2.2.2)
    have cover : X⊆G∪(B∪E) := by
      intro p mp
      by_cases m : p∈B∪E
      · exact mem_union_right _ m
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mp,m⟩)
    have bound:=(card_le_card cover).trans (card_union_le G (B∪E))
    have other:=card_union_le B E
    change X.card≤j+2*B.card
    omega

  rintro ⟨J,red⟩ binary
  let admissible (j : ℕ) := j=246 ∨ j=488 ∨ j=507 ∨ 734≤j
  have cap (j : ℕ) : ∃K : ℕ,∀ v : admissible j, ∀ a : ℕ, ∀X : Finset ℕ,
      X.card≤j+2*Classical.choose (binary j v) →
      (∀p∈X,0<p) → value (2^a)*mass X=(19:ℚ)^j/2^(19^j).log2 → a≤K := by
    by_cases v : admissible j
    · obtain ⟨B,b⟩:=designated (j+2*Classical.choose (binary j v)) ((19:ℚ)^j/2^(19^j).log2)
      refine ⟨B,?_⟩
      intro _ a X card pos eq
      exact (show a < 2^a from Nat.lt_two_pow_self).le.trans (b (2^a) X (by positivity) pos card eq)
    · exact ⟨0,fun yes=>(v yes).elim⟩
  choose b hb using cap
  refine ⟨(range (J+1)).sup b,?_⟩
  intro n good single e32 a20 a28 a4 n3 d13 d1663
  let a:=padicValNat 2 n
  let e:=n.factorization 19
  obtain ⟨P,no19,r⟩:=row_of good single e32 a4 n3 d13 d1663
  let X:=side P a
  let Y:=P\X
  have xs : X⊆P := filter_subset ..
  have ys : Y⊆P := sdiff_subset
  obtain ⟨j,je,h,ha,lo,hi,xr⟩:=ratio r
  obtain ⟨lg,w,mw,wl,wh⟩:=rotation r j h je ha lo hi
  have valid : admissible j := by
    by_cases cut : j<734
    · have early:=early_nat j (List.mem_range.mpr cut) (fits_of lg mw wl wh)
      rcases early with eq|eq|eq <;> simp [admissible,eq]
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  have floorj : 246≤j := by rcases valid with eq|eq|eq|eq <;> omega
  have floorh : 1044≤h := by
    rw [lg]
    apply (Nat.le_log2 (by positivity)).mpr
    exact (show 2^1044≤19^246 by decide).trans (Nat.pow_le_pow_right (by decide) floorj)
  have ca : 1046≤a := by change a%4=2 at a4;omega
  have ce : 256≤e := by change e%32=0 at e32;omega
  obtain ⟨cardY,yr⟩:=exchange r j h xr
  have XX : value (2^a)*mass X=(19:ℚ)^j/2^h := by
    change (((2:ℚ)^a+1)*mass X)*2^h=2^a*19^j at xr
    unfold value
    push_cast
    field_simp
    linarith only [xr]
  have px {p : ℕ} (mp : p∈P) : p.Prime ∧ p≠2 ∧ p≠19 :=
    ⟨((rowPrimes r) p mp).1,((rowPrimes r) p mp).2,fun eq=>no19 (eq ▸ mp)⟩
  have natEq : (2^a+1)*2^(h+1)*top X=2^(a+1)*19^j*bot X := by
    change (((2:ℚ)^a+1)*mass X)*2^h=2^a*19^j at xr
    have ev:=eval_mass r xs
    exact_mod_cast (show ((2:ℚ)^a+1)*2^(h+1)*(top X:ℚ)=2^(a+1)*19^j*(bot X:ℚ) by
      rw [←ev,pow_succ (2:ℚ) h,pow_succ (2:ℚ) a]
      linear_combination 2*(bot X:ℚ)*xr)
  have rank:=seed_count (fun p m=>px (xs m)) a4 natEq
  obtain ⟨m3,m5,_,_⟩:=setup5 (rowPrimes r) (by decide) (by decide) (unitaryBalance r) (binaryResidue r)
  obtain ⟨m7,_,_⟩:=Nineteen.thirteen_excludes (rowPrimes r) (binaryResidue r) (hasThirteen r) (unitaryBalance r)
  obtain ⟨m127,m151⟩:=NineteenPositive.compulsory (rowPrimes r) (binaryResidue r) (threeFree r) (hasThirteen r) (nineteenLower r) (unitaryBalance r)
  have xSeed : 5∈X := mem_filter.mpr ⟨m5,5,m5,five_dvd_two_pow_add_one a4,.refl⟩
  have relay {p q : ℕ} (mp : p∈P) (mq : q∈P) (d : p∣q+1) : p∈X ↔ q∈X := by
    have eq:=same_color r (px mp).2.2 (show edge P p q from ⟨mp,mq,d⟩)
    exact ⟨fun m=>mem_filter.mpr ⟨mq,eq.mp (mem_filter.mp m).2⟩,fun m=>mem_filter.mpr ⟨mp,eq.mpr (mem_filter.mp m).2⟩⟩
  have x3 := (relay m3 m5 (by decide)).mpr xSeed
  have x7:=relay m7 (hasThirteen r) (by decide)
  have x13:=relay (hasThirteen r) (has1663 r) (by decide)
  have ymem {p : ℕ} (mp : p∈P) : p∈Y ↔ p∉X := by simp [Y,mp]
  have y7 := (ymem m7).trans (x7.not.trans (ymem (hasThirteen r)).symm)
  have y13 := (ymem (hasThirteen r)).trans (x13.not.trans (ymem (has1663 r)).symm)
  let core : Finset ℕ := {3,5,7,13,127,151,1663}
  have incl : core⊆P := by
    intro p m
    simp only [core,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact (hasThirteen r) | exact (has1663 r)
  have cx : core\Y⊆X := fun p m=>by
    by_contra no
    exact (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨incl (mem_sdiff.mp m).1,no⟩)
  have cy : core\X⊆Y := fun p m=>mem_sdiff.mpr ⟨incl (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩
  have low := (mul_le_mul_of_nonneg_left (mass_mono cx) (show (0:ℚ)≤2^h by positivity)).trans_lt lo
  have high := (mul_le_mul_of_nonneg_left (mass_mono cy) (show (0:ℚ)≤19^j by positivity)).trans_lt hi
  rw [lg] at low high XX yr cardY ha
  have jcap := red j e Y valid je ce e32 (fun m=>(ymem m3).mp m x3) (fun m=>(ymem m5).mp m xSeed)
    (fun _ m=>px (ys m)) (fun _ m=>small_base r (ys m)) y7 y13 cardY low (by simpa only [value,Nat.cast_pow,Nat.cast_ofNat] using yr)
  have count := (Classical.choose_spec (binary j valid)) a X ha ca a20 a28 a4 n3 x3 xSeed
    (fun _ m=>px (xs m)) (fun _ m=>small_base r (xs m)) x7 x13 high (by simpa only [value,Nat.cast_pow,Nat.cast_ofNat] using XX)
  exact (hb j valid a X (rank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 count) j)) (fun p m=>(px (xs m)).1.pos) XX).trans (le_sup (f:=b) (mem_range.mpr (by omega)))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H2_R2
