import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1
import Mathlib

/-!
# Recovering Mersenne prime divisors from the complementary primes

Remove the marked primes M and the two donors p,y, where p divides y+1.
For the complementary primes T and the fixed odd powerful core c, put
  C = ∏ (1+r^v_r(c)),   X = C ∏ (1+t),   B = c ∏ t,   F = oddpart(X).
Here oddpart removes all factors of two. The reduced numerator of
(2^a+1)F / B recovers y. Two more odd-part and gcd operations recover p
and the exact squarefree product of M, including the empty product.

Put ν = v₂(X), R = ν + floor(log₂ c). Following the increasing chain of
prime donors to a divisor of 2^a+1 gives |M| ≤ R+2 and
a ≤ ν + R² + 9R + 16. A binary digit estimate also bounds each
Mersenne exponent. If all non-Mersenne primes of T are at most c+1,
there is a uniform bound depending only on c. The case F=1 is impossible
under the parent's lower bound on the size of the support.

Only two kinds of completion remain. In the first, F divides B and y
divides 2^a+1. In the second, the reduced numerator of F/B already
equals y, and 2^a+1 divides the reduced denominator. Each child asks
for a uniform bound in its own finite range of exponents for each T.
The converse theorem checks that every admissible completion comes
from an instance of the parent.

The problem is recorded by Richard Guy. The unitary-divisor balance was
studied by M. V. Subbarao and L. J. Warren. The registered parent is
by Jiho Lee. The binary-weight lemma follows the work of Kenneth Stolarsky.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1_H4_R1

namespace MersenneDivisors

theorem mersenne_linear_bound_sharp {A B a e q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hshape : 2 ^ e = 1 + q)
    (hdiv : q ∣ A * 2 ^ a + B) : q ≤ A * B + A + B := by
  by_cases he : e = 0
  · subst e
    simp at hshape
    omega
  let r := a % e
  let x := 2 ^ r
  let z := 2 ^ (e - r)
  have hre : r ≤ e := (Nat.mod_lt a (Nat.pos_of_ne_zero he)).le
  have hprod : x * z = 1 + q := by
    dsimp [x, z]
    rwa [← pow_add, Nat.add_sub_of_le hre]
  have ht : 2 ^ e ≡ 1 [MOD q] := by
    rw [hshape]
    simp [Nat.ModEq]
  have hax : 2 ^ a ≡ x [MOD q] := by
    calc
      2 ^ a = x * (2 ^ e) ^ (a / e) := by
        change 2 ^ a = 2 ^ (a % e) * (2 ^ e) ^ (a / e)
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ x * 1 ^ (a / e) [MOD q] := (ht.pow _).mul_left x
      _ = x := by simp
  have hfirst : A * x + B ≡ 0 [MOD q] :=
    (((hax.mul_left A).add_right B).symm).trans hdiv.modEq_zero_nat
  have hsecond : A + B * z ≡ 0 [MOD q] := by
    calc
      A + B * z ≡ A * (1 + q) + B * z [MOD q] := by
        have h1 : 1 + q ≡ 1 [MOD q] := by simp [Nat.ModEq]
        simpa using ((h1.mul_left A).add_right (B * z)).symm
      _ = (A * x + B) * z := by rw [← hprod]; ring
      _ ≡ 0 * z [MOD q] := hfirst.mul_right z
      _ = 0 := zero_mul _
  have hfirstle : q ≤ A * x + B :=
    Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp hfirst)
  have hsecondle : q ≤ A + B * z :=
    Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp hsecond)
  by_cases hqa : q ≤ A
  · omega
  by_cases hqb : q ≤ B
  · omega
  have h : (q - A) * (q - B) ≤ A * B * (1 + q) := by
    calc
      (q - A) * (q - B) ≤ (B * z) * (A * x) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = A * B * (1 + q) := by rw [← hprod]; ring
  zify [show A ≤ q by omega, show B ≤ q by omega] at h ⊢
  by_contra! hlarge
  have hqpos : (0:ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  nlinarith [mul_pos hqpos (sub_pos.mpr hlarge)]

end MersenneDivisors

namespace MersenneDivisors

theorem mersenne_linear_bound {A B a e q : ℕ} (hA : 0<A) (hB : 0<B)
    (shape : 2^e=1+q) (div : q∣A*2^a+B) : q≤(A+B)^2 := by
  apply (mersenne_linear_bound_sharp hA hB shape div).trans
  have aa := Nat.mul_le_mul_left A (show 1≤A by omega)
  have bb := Nat.mul_le_mul_left B (show 1≤B by omega)
  nlinarith

end MersenneDivisors

namespace MersenneDivisors

theorem dyadic_linear_bound (F a Z : ℕ) (hZ : 0 < Z) :
    ordProj[2] (F * 2 ^ a + Z) ≤ (F + 1) * Z := by
  let N := F * 2 ^ a + Z
  have hN : 0 < N := by dsimp [N]; positivity
  have dv : ordProj[2] N ∣ N := Nat.ordProj_dvd _ _
  by_cases hc : N.factorization 2 ≤ a
  · have dvF : ordProj[2] N ∣ F * 2 ^ a :=
      dvd_mul_of_dvd_right (pow_dvd_pow 2 hc) F
    have dvZ := (Nat.dvd_add_right dvF).mp dv
    exact (Nat.le_of_dvd hZ dvZ).trans (by rw [add_mul]; omega)
  · have dvA : 2 ^ a ∣ N :=
      (pow_dvd_pow 2 (show a ≤ N.factorization 2 by omega)).trans dv
    have dvZ : 2 ^ a ∣ Z := (Nat.dvd_add_right (dvd_mul_left _ F)).mp dvA
    have leZ := Nat.le_of_dvd hZ dvZ
    have leN : N ≤ (F + 1) * Z := by
      dsimp [N]
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left F leZ) _
    exact (Nat.ordProj_le 2 hN.ne').trans leN

theorem dyadic_divisor_bound {D F a Z : ℕ} (hZ : 0 < Z) (hd : D ∣ F * 2 ^ a + Z) :
    ordProj[2] D ≤ (F + 1) * Z := by
  have hp : 0 < F * 2 ^ a + Z := by positivity
  exact (Nat.le_of_dvd (Nat.ordProj_pos _ _)
    (Nat.ordProj_dvd_ordProj_of_dvd hp.ne' hd 2)).trans (dyadic_linear_bound F a Z hZ)

end MersenneDivisors

namespace BinaryDigits
open Finset

theorem rotate_sum {e : ℕ} (he : 0 < e) (b : ℕ) :
    (∑ j : Fin e, (2:ℕ)^((b+j.val)%e)) = 2^e-1 := by
  let _ : NeZero e := ⟨he.ne'⟩
  calc
    _ = ∑ j : Fin e, (2:ℕ)^j.val := by
      refine Fintype.sum_equiv (Equiv.addLeft (⟨b%e,Nat.mod_lt b he⟩ : Fin e)) _ _ (fun j => ?_)
      change (2:ℕ)^((b+j.val)%e) = 2^(((b%e)+j.val)%e)
      rw [Nat.mod_add_mod]
    _ = ∑ j ∈ range e, (2:ℕ)^j := Fin.sum_univ_eq_sum_range (fun j => (2:ℕ)^j) e
    _ = _ := by simpa using Nat.geomSum_eq (by decide : 2 ≤ 2) e

theorem fold_exp (e t : ℕ) :
    2^(t%e) ≡ 2^t [MOD 2^e-1] := by
  have pos : 1≤(2:ℕ)^e := Nat.one_le_two_pow
  have jump : 1 ≡ 2^e [MOD 2^e-1] := (Nat.modEq_iff_dvd' pos).mpr dvd_rfl
  calc
    2^(t%e) = 2^(t%e) * 1^(t/e) := by simp
    _ ≡ 2^(t%e)*(2^e)^(t/e) [MOD 2^e-1] := (Nat.ModEq.refl _).mul (jump.pow _)
    _ = 2^t := by rw [←pow_mul,←pow_add,Nat.mod_add_div]

theorem sparse_multiple (L : List ℕ) {e : ℕ} (he : 0 < e) (hne : L ≠ [])
    (hdiv : 2^e-1 ∣ (L.map (fun b => (2:ℕ)^b)).sum) : e ≤ L.length := by
  let rot (s : List ℕ) (j : Fin e) := (s.map (fun b => (2:ℕ)^((b+j.val)%e))).sum
  have allrot (s : List ℕ) : (∑ j : Fin e, rot s j) = s.length*(2^e-1) := by
    induction s with
    | nil => simp [rot]
    | cons b s ih =>
      simp only [rot,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at ih ⊢
      rw [rotate_sum he,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have residue (s : List ℕ) (j : Fin e) :
      rot s j ≡ (s.map (fun b => (2:ℕ)^b)).sum * 2^j.val [MOD 2^e-1] := by
    induction s with
    | nil => simp [rot, Nat.ModEq]
    | cons b s ih =>
      change 2^((b+j.val)%e)+rot s j ≡ (2^b+(s.map (fun b => (2:ℕ)^b)).sum)*2^j.val [MOD 2^e-1]
      rw [Nat.add_mul,←pow_add]
      exact (fold_exp e _).add ih
  have every (j : Fin e) : 2^e-1 ≤ rot L j := by
    have hz : (L.map (fun b => (2:ℕ)^b)).sum*2^j.val ≡ 0 [MOD 2^e-1] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdiv _)
    have hpos : 0 < rot L j := by
      cases L with
      | nil => exact (hne rfl).elim
      | cons b l => simp only [rot,List.map_cons,List.sum_cons]; positivity
    exact Nat.le_of_dvd hpos (Nat.modEq_zero_iff_dvd.mp ((residue L j).trans hz))
  have both := Finset.sum_le_sum (s:=univ) (fun j _ => every j)
  rw [allrot] at both
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at both
  exact Nat.le_of_mul_le_mul_right both (by have := Nat.one_lt_two_pow he.ne'; omega)

theorem positive_multiple {e n : ℕ} (he : 0 < e) (hn : 0 < n) (hdiv : 2^e-1 ∣ n) :
    e ≤ n.bitIndices.length := by
  have repr := Nat.sum_map_two_pow_bitIndices n
  have nonempty : n.bitIndices ≠ [] := by intro h; rw [h] at repr; simp_all
  exact sparse_multiple _ he nonempty (repr.symm ▸ hdiv)

theorem two_blocks {e a A B : ℕ} (he : 0 < e) (hp : 0 < 2^a*A+B)
    (hdiv : 2^e-1 ∣ 2^a*A+B) : e ≤ A.bitIndices.length + B.bitIndices.length := by
  let L := (2^a*A).bitIndices ++ B.bitIndices
  have repr : (L.map (fun b => (2:ℕ)^b)).sum = 2^a*A+B := by
    simp only [L,List.map_append,List.sum_append,Nat.sum_map_two_pow_bitIndices]
  have nonempty : L ≠ [] := by intro h; rw [h] at repr; simp at repr; omega
  have h := sparse_multiple L he nonempty (repr.symm ▸ hdiv)
  simpa [L] using h

end BinaryDigits

namespace ReducedFractions
open Finset
open scoped Classical

theorem reduced {A B j y : ℕ} (bp : 0<B) (jp : 0<j) (yp : 0<y)
    (bal : A*j=B*y) (cop : y.Coprime j) :
    A/(A.gcd B)=y ∧ B/(A.gcd B)=j ∧ (A.gcd B)*y=A := by
  have div : y∣A*j := bal ▸ dvd_mul_left _ _
  obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_right div
  have Bk : B=k*j := by
    apply Nat.eq_of_mul_eq_mul_left yp
    rw [hk] at bal
    simpa only [mul_assoc,mul_comm B y] using bal.symm
  have kp : 0<k := by by_contra! hz; rw [show k=0 by omega,zero_mul] at Bk; omega
  have Ak : A=k*y := by simpa only [mul_comm y k] using hk
  have gcd : A.gcd B=k := by rw [Ak,Bk,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  rw [gcd,Ak,Bk,Nat.mul_div_cancel_left _ kp,Nat.mul_div_cancel_left _ kp]
  exact ⟨rfl,rfl,rfl⟩

theorem strip {x : ℕ} (oh : Odd x) : ordCompl[2] x=x :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x Nat.prime_two).mpr (.inr (by
    obtain ⟨k,e⟩ := oh
    omega))

theorem decode {F B a p y U V D : ℕ} (fp : 0<F) (bp : 0<B)
    (pp : p.Prime) (yp : y.Prime) (po : Odd p) (do' : Odd D)
    (up : 0<U) (vp : 0<V) (cp : p.Coprime U) (cy : y.Coprime (U*V))
    (pnext : 1+p=U*D) (ynext : 1+y=V*p)
    (bal : ((2^a+1)*F)*ordCompl[2](U*V)=B*y) :
    let A := (2^a+1)*F
    let g := A.gcd B
    let Y := A/g
    let J := B/g
    let O := ordCompl[2](1+Y)
    let V' := O.gcd J
    let P := O/V'
    let U' := J/V'
    let D' := ordCompl[2](1+P)/U'
    Y=y ∧ P=p ∧ D'=D ∧ J=ordCompl[2](U*V) ∧ V'=ordCompl[2] V ∧
      U'=ordCompl[2] U ∧ g*y=A ∧ g≤B := by
  intro A g Y J O V' P U' D'
  have jp := Nat.ordCompl_pos 2 (Nat.mul_pos up vp).ne'
  have rec1 := reduced bp jp yp.pos bal (cy.coprime_dvd_right (Nat.ordCompl_dvd _ _))
  change Y=y ∧ J=ordCompl[2](U*V) ∧ g*y=A at rec1
  obtain ⟨ye,je,ge⟩ := rec1
  have ov := Nat.ordCompl_pos 2 vp.ne'
  have ou := Nat.ordCompl_pos 2 up.ne'
  have Oexp : O=ordCompl[2] V*p := by
    change ordCompl[2](1+Y)=_
    rw [ye,ynext,Nat.ordCompl_mul,strip po]
  have Jexp : J=ordCompl[2] V*ordCompl[2] U := by
    rw [je,Nat.ordCompl_mul,Nat.mul_comm]
  have vexp : V'=ordCompl[2] V := by
    change O.gcd J=_
    rw [Oexp,Jexp,Nat.gcd_mul_left,(cp.coprime_dvd_right (Nat.ordCompl_dvd U 2)).gcd_eq_one,mul_one]
  have pe : P=p := by
    change O/V'=p
    rw [Oexp,vexp,Nat.mul_div_cancel_left _ ov]
  have ue : U'=ordCompl[2] U := by
    change J/V'=_
    rw [Jexp,vexp,Nat.mul_div_cancel_left _ ov]
  have de : D'=D := by
    change ordCompl[2](1+P)/U'=D
    rw [pe,pnext,Nat.ordCompl_mul,strip do',ue,Nat.mul_div_cancel_left _ ou]
  exact ⟨ye,pe,de,je,vexp,ue,ge,Nat.le_of_dvd bp (Nat.gcd_dvd_right _ _)⟩

/-- Before the binary source is restored, the numerator is either one or the whole upper prime. -/
theorem sector {F B X J y : ℕ} (fp : 0<F) (bp : 0<B) (jp : 0<J) (yp : y.Prime)
    (cop : y.Coprime J) (bal : (X*F)*J=B*y) :
    (F∣B ∧ y∣X) ∨ (¬F∣B ∧ F/F.gcd B=y ∧ X∣B/F.gcd B) := by
  let g := F.gcd B
  let f := F/g
  let b := B/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ bp
  have fe : f*g=F := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have be : b*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have red : (X*f)*J=b*y := by
    apply Nat.eq_of_mul_eq_mul_right gp
    calc
      (X*f*J)*g = (X*(f*g))*J := by ring
      _ = B*y := by rw [fe,bal]
      _ = (b*y)*g := by rw [←be];ring
  have fc : f.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  have fdy : f∣b*y := by rw [←red]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have single := yp.eq_one_or_self_of_dvd f (fc.dvd_of_dvd_mul_left fdy)
  rcases single with one | prime
  · left
    have fg : F=g := by rw [one,one_mul] at fe; exact fe.symm
    refine ⟨fg ▸ Nat.gcd_dvd_right F B,?_⟩
    rw [one,mul_one] at red
    exact cop.dvd_of_dvd_mul_right (red ▸ dvd_mul_left _ _)
  · right
    have notdiv : ¬F∣B := by
      intro fd
      have eqg : g=F := Nat.gcd_eq_left fd
      have : f=1 := by change F/g=1; rw [eqg,Nat.div_self fp]
      exact yp.ne_one (prime.symm.trans this)
    have bye : b=X*J := by
      apply Nat.eq_of_mul_eq_mul_right yp.pos
      rw [prime] at red
      simpa only [mul_assoc,mul_comm J y] using red.symm
    refine ⟨notdiv,prime,?_⟩
    change X∣b
    rw [bye]
    exact dvd_mul_right _ _

end ReducedFractions

namespace PrimeBalance
open Finset
open scoped Classical

private theorem odd_part_of_odd {z : ℕ} (odd : Odd z) : ordCompl[2] z=z := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd z Nat.prime_two).mpr
  right
  obtain ⟨t,ht⟩ := odd
  omega

private theorem odd_part_prod (A : Finset ℕ) (f : ℕ→ℕ) :
    ordCompl[2] (∏q∈A,f q) = ∏q∈A,ordCompl[2] (f q) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert t A ht ih => simp only [prod_insert ht,Nat.ordCompl_mul,ih]

theorem contract {a c u p y U V : ℕ} {S M : Finset ℕ} (hc : Odd c)
    (support : ∀ t ∈ S, t.Prime ∧ Odd t) (pS : p∈S) (yS : y∈S)
    (py : p<y) (mS : M⊆S) (leaf : ∀ q∈M, ordCompl[2] (1+q)=1 ∧ q∣1+p)
    (parentEq : 1+p=U*(∏ q∈M,q)) (upperEq : 1+y=V*p)
    (balance : u*(∏ t∈S,(1+t))=(2*(2^a*c))*(∏ t∈S,t)) :
    let T := S \ (M ∪ {p,y})
    ordCompl[2] (u*(∏t∈T,(1+t)))*ordCompl[2] (U*V)=(c*(∏t∈T,t))*y := by
  intro T
  have pp := (support p pS).1
  have yol := (support y yS).2
  have gap : 1+p<y := by obtain ⟨k,hk⟩:=(support p pS).2;obtain ⟨j,hj⟩:=yol;omega
  have pm : p∉M := by
    intro h
    apply pp.not_dvd_one
    simpa using Nat.dvd_sub (leaf p h).2 (dvd_refl p)
  have ym : y∉M := fun h => (not_le_of_gt gap) (Nat.le_of_dvd (by omega) (leaf y h).2)
  have unionSub : M ∪ {p,y} ⊆ S := by
    intro z hz
    simp only [mem_union,mem_insert,mem_singleton] at hz
    rcases hz with h|rfl|rfl
    · exact mS h
    · exact pS
    · exact yS
  have dis : Disjoint M {p,y} := by
    rw [Finset.disjoint_left]
    intro z hz h
    rcases Finset.mem_insert.mp h with rfl|hh
    · exact pm hz
    · exact ym (Finset.mem_singleton.mp hh ▸ hz)
  have split (f : ℕ→ℕ) :
      (∏z∈S,f z)=(∏z∈T,f z)*(∏z∈M,f z)*f p*f y := by
    calc
      (∏z∈S,f z) = ∏z∈(T∪(M∪{p,y})),f z := by rw [Finset.sdiff_union_of_subset unionSub]
      _ = _ := by
        rw [Finset.prod_union (Disjoint.symm Finset.disjoint_sdiff),Finset.prod_union dis,Finset.prod_pair py.ne]
        ring
  have Dpos : 0<∏q∈M,q := Finset.prod_pos (fun q h => (support q (mS h)).1.pos)
  have full : (u*(∏t∈T,(1+t)))*(U*V)*(∏q∈M,(1+q)) =
      ((2*(2^a*c))*(∏t∈T,t))*y := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Dpos pp.pos)
    rw [split (fun t => 1+t),split (fun t => t),parentEq,upperEq] at balance
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
  have leaves : ordCompl[2] (∏q∈M,(1+q))=1 := by
    rw [odd_part_prod]
    exact prod_eq_one (fun q h => (leaf q h).1)
  have oddT : ordCompl[2] (∏t∈T,t)=∏t∈T,t := by
    rw [odd_part_prod]
    exact prod_congr rfl fun t h => odd_part_of_odd (support t (mem_sdiff.mp h).1).2
  have two : ordCompl[2] 2=1 := by simpa using (Nat.ordCompl_self_pow (k:=1) Nat.prime_two)
  have result := congrArg (fun n => ordCompl[2] n) full
  simpa only [Nat.ordCompl_mul,leaves,oddT,odd_part_of_odd hc,odd_part_of_odd yol,
    Nat.ordCompl_self_pow Nat.prime_two,two,mul_one,one_mul] using result

/-- Both consecutive quotients are positive and even, and avoid the prime in their own shift. -/
theorem cofactors {p y D U V : ℕ} (pp : p.Prime) (yp : y.Prime) (po : Odd p) (yo : Odd y)
    (dodd : Odd D) (py : p<y) (ep : 1+p=U*D) (ey : 1+y=V*p) :
    0<U ∧ Even U ∧ 0<V ∧ Even V ∧ p.Coprime U ∧ y.Coprime (U*V) := by
  have up : 0<U := Nat.pos_of_mul_pos_right (by omega : 0<U*D)
  have vp : 0<V := Nat.pos_of_mul_pos_right (by omega : 0<V*p)
  have evenU : Even U := by
    have h : Even (U*D) := by rw [←ep];obtain ⟨k,hk⟩:=po;exact ⟨k+1,by omega⟩
    exact (Nat.even_mul.mp h).resolve_right (by obtain ⟨k,hk⟩:=dodd; rintro ⟨j,hj⟩; omega)
  have evenV : Even V := by
    have h : Even (V*p) := by rw [←ey];obtain ⟨k,hk⟩:=yo;exact ⟨k+1,by omega⟩
    exact (Nat.even_mul.mp h).resolve_right (by obtain ⟨k,hk⟩:=po; rintro ⟨j,hj⟩; omega)
  have gcdU : p.Coprime U := by
    apply pp.coprime_iff_not_dvd.mpr
    intro d
    apply pp.not_dvd_one
    have hh := d.trans (dvd_mul_right U D)
    rw [←ep] at hh
    simpa using Nat.dvd_sub hh (dvd_refl p)
  have gap : 1+p<y := by obtain ⟨k,hk⟩:=po;obtain ⟨j,hj⟩:=yo;omega
  have gcdYU : y.Coprime U := yp.coprime_iff_not_dvd.mpr fun h => by
    have ul : U≤1+p := ep ▸ Nat.le_mul_of_pos_right U dodd.pos
    exact (not_le_of_gt gap) ((Nat.le_of_dvd up h).trans ul)
  have gcdYV : y.Coprime V := by
    apply yp.coprime_iff_not_dvd.mpr
    intro d
    apply yp.not_dvd_one
    have hh := d.trans (dvd_mul_right V p)
    rw [←ey] at hh
    simpa using Nat.dvd_sub hh (dvd_refl y)
  exact ⟨up,evenU,vp,evenV,gcdU,gcdYU.mul_right gcdYV⟩

end PrimeBalance

namespace PrimeBalance
open Finset
open scoped Classical

private theorem two_val_odd {n : ℕ} (odd : Odd n) : n.factorization 2=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  obtain ⟨k,h⟩:=odd
  omega

theorem dyadic {a c C p y : ℕ} {S M : Finset ℕ} (ap : 0<a) (Cp : 0<C) (hc : Odd c)
    (support : ∀t∈S,t.Prime ∧ Odd t) (pS : p∈S) (yS : y∈S) (py : p<y) (mS : M⊆S)
    (div : ∀q∈M,q∣1+p)
    (bal : ((2^a+1)*C)*(∏t∈S,(1+t))=(2*(2^a*c))*(∏t∈S,t)) :
    let T := S \ (M ∪ {p,y})
    let X := C*(∏t∈T,(1+t))
    a+1 = X.factorization 2 + (∑q∈M,(1+q).factorization 2) +
      (1+p).factorization 2 + (1+y).factorization 2 := by
  intro T X
  have pp := (support p pS).1
  have gap : 1+p<y := by obtain ⟨k,hk⟩:=(support p pS).2; obtain ⟨j,hj⟩:=(support y yS).2; omega
  have pm : p∉M := by
    intro h
    apply pp.not_dvd_one
    simpa using Nat.dvd_sub (div p h) (dvd_refl p)
  have ym : y∉M := fun h => (not_le_of_gt gap) (Nat.le_of_dvd (by omega) (div y h))
  have unionSub : M ∪ {p,y} ⊆ S := by
    intro z hz
    simp only [mem_union,mem_insert,mem_singleton] at hz
    rcases hz with h|rfl|rfl
    · exact mS h
    · exact pS
    · exact yS
  have dis : Disjoint M {p,y} := by
    rw [Finset.disjoint_left]
    intro z hz h
    rcases Finset.mem_insert.mp h with rfl|hh
    · exact pm hz
    · exact ym (Finset.mem_singleton.mp hh ▸ hz)
  have split (f : ℕ→ℕ) : (∑z∈S,f z)=(∑z∈T,f z)+(∑z∈M,f z)+f p+f y := by
    calc
      (∑z∈S,f z) = ∑z∈(T∪(M∪{p,y})),f z := by rw [Finset.sdiff_union_of_subset unionSub]
      _ = _ := by
        rw [Finset.sum_union (Disjoint.symm Finset.disjoint_sdiff), Finset.sum_union dis,
          Finset.sum_pair py.ne]
        dsimp only [T]
        omega
  have nz (A : Finset ℕ) : (∏t∈A,(1+t))≠0 := (prod_pos fun t _ => by omega).ne'
  have ps : (∏t∈S,t)≠0 := (prod_pos (fun t h => (support t h).1.pos)).ne'
  have oddSeed : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have even : 2∣2^a := dvd_pow_self 2 ap.ne'
    omega
  have oddFactors : (∏t∈S,t).factorization 2=0 := by
    rw [Nat.factorization_prod_apply (fun t h => (support t h).1.ne_zero)]
    exact sum_eq_zero fun t h => two_val_odd (support t h).2
  have val (v w : ℕ) (hv : v≠0) (hw : w≠0) :
      (v*w).factorization 2=v.factorization 2+w.factorization 2 := by
    rw [Nat.factorization_mul hv hw,Finsupp.add_apply]
  have vp (A : Finset ℕ) : (∏t∈A,(1+t)).factorization 2=∑t∈A,(1+t).factorization 2 :=
    Nat.factorization_prod_apply (fun t _ => by omega)
  have proj := congrArg (fun n:ℕ => n.factorization 2) bal
  have p2 := (Nat.two_pow_pos a).ne'
  have seed : (2:ℕ)^a+1≠0 := Nat.succ_ne_zero _
  rw [val _ _ (mul_ne_zero seed Cp.ne') (nz S),val _ _ seed Cp.ne',oddSeed,zero_add,vp S,
      val _ _ (mul_ne_zero (by decide) (mul_ne_zero p2 hc.pos.ne')) ps,oddFactors,add_zero,
      val _ _ (by decide) (mul_ne_zero p2 hc.pos.ne'),val _ _ p2 hc.pos.ne',
      Nat.prime_two.factorization_self,Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
      two_val_odd hc,add_zero] at proj
  change a+1 = (C*(∏t∈T,(1+t))).factorization 2 + _ + _ + _
  rw [val _ _ Cp.ne' (nz T), vp T]
  rw [split (fun t => (1+t).factorization 2)] at proj
  omega

end PrimeBalance

namespace SourcePaths
open Finset
open scoped Classical

private theorem one_bit {a Z q e : ℕ} (ep : 0<e) (shape : 2^e=1+q)
    (dv : q∣2^a+Z) : 1+q≤2*Z+2 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ep.ne'
  have fold := BinaryDigits.fold_exp (k+1) a
  rw [show 2^(k+1)-1=q by omega] at fold
  have ds := Nat.modEq_zero_iff_dvd.mp ((fold.add_right Z).trans dv.modEq_zero_nat)
  have b := Nat.le_of_dvd (Nat.add_pos_left (Nat.two_pow_pos _) _) ds
  have e : a%(k+1)≤k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hi := Nat.pow_le_pow_right (by decide : 0<2) e
  rw [pow_succ] at shape
  omega

private theorem budgets {c ν p y : ℕ} {M : Finset ℕ}
    (leaf : ∀q∈M, let e := (1+q).factorization 2
        3≤e ∧ Odd e ∧ 2^e=1+q)
    (base : ∀q∈M, 1+q≤16*(c*2^ν)^2)
    (pc : ordProj[2](1+p)≤16*(c*2^ν)^2) (yc : ordProj[2](1+y)≤4*(c*2^ν)) :
    let R := ν+Nat.log 2 c
    M.card≤R+2 ∧ (∑q∈M,(1+q).factorization 2)≤(R+2)*(R+4) ∧
      (1+p).factorization 2≤2*R+6 ∧ (1+y).factorization 2≤R+3 := by
  intro R
  let K := c*2^ν
  have Kpow : K≤2^(R+1) := calc
    _ = 2^ν*c := Nat.mul_comm _ _
    _ ≤ 2^ν*2^(Nat.log 2 c+1) :=
      Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) c).le
    _ = 2^(R+1) := by rw [←pow_add];dsimp only [R];congr 1
  have high : 16*K^2≤2^(2*R+6) := calc
    _ ≤ 16*(2^(R+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Kpow 2)
    _ = 2^(2*R+6) := by rw [show (16:ℕ)=2^4 by decide,←pow_mul,←pow_add];congr 1;omega
  have pcap := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (pc.trans high)
  have highY : 4*K≤2^(R+3) := calc
    _ ≤ 4*2^(R+1) := Nat.mul_le_mul_left _ Kpow
    _ = 2^(R+3) := by rw [show (4:ℕ)=2^2 by decide,←pow_add];congr 1;omega
  have ycap := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (yc.trans highY)
  let e (q:ℕ) := (1+q).factorization 2
  let j (q:ℕ) := (e q-3)/2
  have bounded (q) (hq:q∈M) : e q≤2*R+6 :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((leaf q hq).2.2.trans_le ((base q hq).trans high))
  have ind (q) (hq:q∈M) : e q=2*j q+3 := by
    have lo : 3≤e q := (leaf q hq).1
    obtain ⟨k,hk⟩ : Odd (e q) := (leaf q hq).2.1
    dsimp only [j];omega
  have small (q) (hq:q∈M) : j q∈range (R+2) := by
    have A:=bounded q hq
    have B:=ind q hq
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn j (M : Set ℕ) := by
    intro q hq r hr eq
    have eqe : e q=e r := by rw [ind q hq,ind r hr,eq]
    have hq' : 2^(e q)=1+q := (leaf q hq).2.2
    have hr' : 2^(e r)=1+r := (leaf r hr).2.2
    rw [eqe] at hq';omega
  have card := card_le_card_of_injOn j small inj
  have linear (n : ℕ) : (∑i∈range n,(2*i+3))=n*(n+2) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];ring
  have toRange : M.image j⊆range (R+2) := by
    intro k hk
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hk
    exact small q hq
  have total : (∑q∈M,e q)≤(R+2)*(R+4) := calc
    (∑q∈M,e q) = ∑k∈M.image j,(2*k+3) := by
      rw [sum_image inj]
      exact sum_congr rfl ind
    _ ≤ ∑k∈range (R+2),(2*k+3) := sum_le_sum_of_subset_of_nonneg toRange (fun _ _ _ => Nat.zero_le _)
    _ = (R+2)*(R+4) := linear (R+2)
  exact ⟨by simpa only [card_range] using card,total,pcap,ycap⟩

/-- Affine form of an increasing path, with a smaller nonnegative constant term. -/
theorem ancestor {S : Finset ℕ} {y A : ℕ} (yS : y∈S)
    (source : ∀ z∈S, y≤z → z∣A ∨ ∃ t∈S,z<t ∧ z∣1+t) :
    ∃r∈S, r∣A ∧ ∃H I:ℕ, 0<H ∧ I<H ∧ r+I=H*y := by
  let bound := S.sup id
  have hi (z : ℕ) (hz:z∈S) : z≤bound := Finset.le_sup (f:=id) hz
  have recursion (k : ℕ) : ∀z∈S,y≤z → bound-z=k →
      ∃r∈S,r∣A ∧ ∃H I:ℕ,0<H ∧ I<H ∧ r+I=H*z := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz lo dep
      rcases source z hz lo with seed | ⟨t,ht,up,div⟩
      · exact ⟨z,hz,seed,1,0,by decide,by decide,by omega⟩
      obtain ⟨w,wt⟩:=div
      have wp : 2≤w := by
        by_contra! small
        rcases (show w=0 ∨ w=1 by omega) with h|h <;> simp [h] at wt <;> omega
      have short : bound-t<k := by have := hi t ht;omega
      obtain ⟨r,hr,hA,H,I,hp,small,eq⟩:=ih (bound-t) short t ht (lo.trans up.le) rfl
      refine ⟨r,hr,hA,H*w,I+H,Nat.mul_pos hp (by omega),?_,?_⟩
      · have := Nat.mul_le_mul_left H wp
        omega
      · calc
          r+(I+H)=H*(1+t) := by rw [←Nat.add_assoc,eq];ring
          _ = H*w*z := by rw [wt];ring
  exact recursion (bound-y) y yS le_rfl rfl

theorem bounded_fork {a c X B F p y U V : ℕ} {S M : Finset ℕ}
    (cp : 0<c) (xp : 0<X) (Fshape : F=ordCompl[2] X) (BX : B≤c*X)
    (up : 0<U) (vp : 0<V) (py : p<y) (yS : y∈S)
    (balance : ((2^a+1)*F)*ordCompl[2](U*V)=B*y)
    (locate : ∀z∈S,y≤z → z∣2^a+1 ∨ ∃t∈S,z<t ∧ z∣1+t)
    (edge : 1+y=V*p)
    (leaf : ∀q∈M, let e := (1+q).factorization 2
        3≤e ∧ Odd e ∧ 2^e=1+q ∧ q∣1+p)
    (budget : a+1=X.factorization 2+(∑q∈M,(1+q).factorization 2)+
      (1+p).factorization 2+(1+y).factorization 2) :
    let ν := X.factorization 2
    let K := c*2^ν
    let R := ν+Nat.log 2 c
    (∀q∈M, 1+q≤16*K^2) ∧ M.card≤R+2 ∧ (1+p).factorization 2≤2*R+6 ∧
      (1+y).factorization 2≤R+3 ∧ a≤ν+R^2+9*R+16 := by
  intro ν K R
  let J := ordCompl[2](U*V)
  let Vo := ordCompl[2] V
  have fp : 0<F := Fshape ▸ Nat.ordCompl_pos 2 xp.ne'
  have vop : 0<Vo := Nat.ordCompl_pos 2 vp.ne'
  have kp : 0<K := Nat.mul_pos cp (Nat.two_pow_pos _)
  have smallOdd : Vo≤J := by
    dsimp only [J,Vo];rw [Nat.ordCompl_mul]
    exact Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos 2 up.ne')
  have BF : B≤F*K := BX.trans (le_of_eq (calc
    c*X = c*(ordProj[2] X*ordCompl[2] X) := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    _ = F*K := by rw [Fshape];dsimp only [K,ν];ring))
  have window : (2^a+1)*Vo≤K*y := by
    apply Nat.le_of_mul_le_mul_left _ fp
    calc
      F*((2^a+1)*Vo) = ((2^a+1)*F)*Vo := by ring
      _ ≤ ((2^a+1)*F)*J := Nat.mul_le_mul_left _ smallOdd
      _ = B*y := balance
      _ ≤ F*K*y := Nat.mul_le_mul_right _ BF
      _ = F*(K*y) := by ring
  have caps : (∀ q∈M, 1+q≤16*K^2) ∧ ordProj[2](1+p)≤16*K^2 ∧ ordProj[2](1+y)≤4*K := by
    by_cases close : y≤K+1
    · have sq := Nat.le_mul_of_pos_left K kp
      refine ⟨?_,?_,?_⟩
      · intro q hq
        have qle := Nat.le_of_dvd (Nat.succ_pos p)
          (show q∣p+1 by simpa [Nat.add_comm] using (leaf q hq).2.2.2)
        nlinarith only [qle,py,close,sq,kp]
      · exact (Nat.ordProj_le 2 (Nat.ne_of_gt (Nat.add_pos_left (by decide : 0<1) p))).trans (by nlinarith only [py,close,sq,kp])
      · exact (Nat.ordProj_le 2 (Nat.ne_of_gt (Nat.add_pos_left (by decide : 0<1) y))).trans (by omega)
    obtain ⟨r,_,seed,H,I,hp,ih,rel⟩:=ancestor yS locate
    obtain ⟨g,rg⟩:=seed
    have src : g*r=2^a+1 := by simpa only [Nat.mul_comm] using rg.symm
    have gp : 0<g := Nat.pos_of_mul_pos_right (show 0<g*r by rw [src];exact Nat.succ_pos _)
    let h := g*H
    let D := 1+g*I
    have dh : D≤h := by
      have lt := Nat.mul_lt_mul_of_pos_left ih gp
      dsimp only [D,h];omega
    have equation : h*y=2^a+D := calc
      _ = g*(H*y) := by dsimp only [h];ring
      _ = g*r+g*I := by rw [←rel];ring
      _ = 2^a+D := by rw [src];dsimp only [D];ring
    have hv : h*Vo≤K := by
      by_contra! no
      have rbig : H*(y-1)≤r := by rw [Nat.mul_sub,Nat.mul_one,←rel];omega
      have bound : (h*Vo)*(y-1)≤K*y := calc
        _ = (g*(H*(y-1)))*Vo := by dsimp only [h];ring
        _ ≤ (g*r)*Vo := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rbig)
        _ = (2^a+1)*Vo := by rw [src]
        _ ≤ K*y := window
      have imposs : K*y < (K+1)*(y-1) := calc
        _ = K*(y-1)+K := by rw [←Nat.mul_succ];congr 1 <;> omega
        _ < K*(y-1)+(y-1) := Nat.add_lt_add_left (by omega) _
        _ = (K+1)*(y-1) := by ring
      exact (not_le_of_gt imposs) ((Nat.mul_le_mul_right _ no).trans bound)
    have hk : h≤K := (Nat.le_mul_of_pos_right h vop).trans hv
    have linY : h*(y+1)=2^a+(D+h) := by rw [mul_add,equation];ring
    have dy : y+1∣1*2^a+(D+h) := by rw [one_mul,←linY];exact dvd_mul_left _ _
    have dp : 0<D := Nat.add_pos_left (by decide : 0<1) _
    have ytwo : ordProj[2](y+1)≤2*(D+h) := MersenneDivisors.dyadic_divisor_bound (by omega) dy
    have vdy : V∣y+1 := ⟨p,by simpa only [Nat.add_comm] using edge⟩
    have vtwo := (Nat.le_of_dvd (Nat.ordProj_pos (y+1) 2)
      (Nat.ordProj_dvd_ordProj_of_dvd (Nat.succ_ne_zero y) vdy 2)).trans ytwo
    have hV : h*V≤2*(D+h)*K := calc
      h*V = h*(ordProj[2] V*Vo) := by rw [Nat.ordProj_mul_ordCompl_eq_self]
      _ = ordProj[2] V*(h*Vo) := by ring
      _ ≤ 2*(D+h)*K := Nat.mul_le_mul vtwo hv
    let Z := D+h+h*V
    have zcap : Z≤6*K^2 := by
      have lim : D+h≤2*K := by omega
      have gr := Nat.mul_le_mul_right K (Nat.mul_le_mul_left 2 lim)
      have sq := Nat.le_mul_of_pos_left K kp
      dsimp only [Z];nlinarith only [lim,hV,gr,sq]
    have linear : h*V*(1+p)=2^a+Z := calc
      _ = h*V+h*(V*p) := by ring
      _ = h*V+h*(y+1) := by rw [←edge,Nat.add_comm 1 y]
      _ = 2^a+Z := by rw [linY];dsimp only [Z];ring
    have pd : 1+p∣1*2^a+Z := by rw [one_mul,←linear];exact dvd_mul_left _ _
    have ptwo : ordProj[2](1+p)≤2*Z := MersenneDivisors.dyadic_divisor_bound (by dsimp only [Z];omega) pd
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨ep,_,sh,div⟩:=leaf q hq
      have hit : q∣2^a+Z := linear ▸ dvd_mul_of_dvd_right div _
      have small := one_bit (by omega : 0<(1+q).factorization 2) sh hit
      have big := Nat.pow_pos (n:=2) kp
      omega
    · exact ptwo.trans (by omega)
    · rw [Nat.add_comm 1 y]
      exact ytwo.trans (by omega)
  obtain ⟨card,total,pcap,ycap⟩ := budgets (p:=p) (y:=y)
    (fun q hq => ⟨(leaf q hq).1,(leaf q hq).2.1,(leaf q hq).2.2.1⟩) caps.1 caps.2.1 caps.2.2
  change (∑q∈M,(1+q).factorization 2) ≤ (R+2)*(R+4) at total
  change (1+p).factorization 2≤2*R+6 at pcap
  change (1+y).factorization 2≤R+3 at ycap
  change a+1=ν+(∑q∈M,(1+q).factorization 2)+(1+p).factorization 2+(1+y).factorization 2 at budget
  exact ⟨caps.1,card,pcap,ycap,by nlinarith only [total,pcap,ycap,budget]⟩

end SourcePaths

namespace Reconstruction
open Finset
open scoped Classical

/-- The exponent of every deleted Mersenne prime also obeys a sparse binary-digit bound. -/
theorem digit_budget {a F g V p y q e : ℕ} (fp:0<F) (source:g*y=(2^a+1)*F)
    (edge:1+y=V*p) (shape:2^e=1+q) (ep:0<e) (dv:q∣1+p) :
    e ≤ F.bitIndices.length + (F+g+g*V).bitIndices.length := by
  have eq : 2^a*F+(F+g+g*V)=g*V*(1+p) := by
    calc
      _ = g*y+g+g*V := by rw [source];ring
      _ = g*(V*p)+g*V := by rw [←edge];ring
      _ = _ := by ring
  have hd : 2^e-1 ∣ 2^a*F+(F+g+g*V) := by
    rw [eq,shape,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right dv _
  exact BinaryDigits.two_blocks ep (by positivity) hd

theorem reconstruct {a c p y : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hS : ∀r∈S,r.Prime ∧ ¬r∣2^a*c) (pS : p∈S) (yS : y∈S) (py : p<y) (pdy : p∣1+y)
    (balance : (∏q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q)) * (∏t∈S,(1+t)) =
      (2*(2^a*c))*(∏t∈S,t)) :
    let M := S.filter (fun q => 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+p)
    let T := S \ (M ∪ {p,y})
    let C := ∏r∈c.primeFactors,(1+r^c.factorization r)
    let X := C*(∏t∈T,(1+t))
    let F := ordCompl[2] X
    let B := c*(∏t∈T,t)
    let A := (2^a+1)*F
    let g := A.gcd B
    let Y := A/g
    let J := B/g
    let O := ordCompl[2](1+Y)
    let v := O.gcd J
    let P := O/v
    let D := ordCompl[2](1+P)/(J/v)
    let ν := X.factorization 2
    let R := ν+Nat.log 2 c
    Y=y ∧ P=p ∧ D.primeFactors=M ∧ T ∪ D.primeFactors ∪ {P,Y}=S ∧
    ((F∣B ∧ y∣2^a+1) ∨ (¬F∣B ∧ F/F.gcd B=y ∧ 2^a+1∣B/F.gcd B)) ∧
    (c+1<p → M.card≤R+2 ∧ a≤ν+R^2+9*R+16) ∧
    g*y=A ∧ ∃ V : ℕ, 0<V ∧ 1+y=V*p ∧ ordCompl[2] V∣J := by
  intro M T C X F B A g Y J O v P D ν R
  have support (r : ℕ) (hr : r∈S) : r.Prime ∧ Odd r := by
    refine ⟨(hS r hr).1,(hS r hr).1.odd_of_ne_two ?_⟩
    rintro rfl
    exact (hS 2 hr).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have PP := support p pS
  have YY := support y yS
  have ms : M⊆S := filter_subset _ _
  have good (q : ℕ) (hq : q∈M) : 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+p := (mem_filter.mp hq).2
  let G := ∏q∈M,q
  have oddG : Odd G := Finset.prod_induction id Odd (fun _ _ u w => u.mul w) odd_one
    (fun q hq => (support q (ms hq)).2)
  have dM : G∣1+p := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.prod_primes_dvd
    (fun q hq => (support q (ms hq)).1) (fun q hq => (good q hq).2.2)
  obtain ⟨U,eU⟩ := dM
  obtain ⟨V,eV⟩ := pdy
  have ue : 1+p=U*G := eU.trans (Nat.mul_comm _ _)
  have ve : 1+y=V*p := eV.trans (Nat.mul_comm _ _)
  obtain ⟨up,_,vp,_,pu,yuv⟩ := PrimeBalance.cofactors PP.1 YY.1 PP.2 YY.2 oddG py ue ve
  have ck : 0<C := prod_pos (fun r _ => by omega)
  have xp : 0<X := Nat.mul_pos ck (prod_pos (fun t _ => by omega))
  have fp : 0<F := Nat.ordCompl_pos 2 xp.ne'
  have bp : 0<B := Nat.mul_pos hc.pos (prod_pos (fun t ht => (support t (mem_sdiff.mp ht).1).1.pos))
  have bshape := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ha hc
  change (∏q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q))=(2^a+1)*C at bshape
  have original := balance
  rw [bshape] at balance
  have stripped := PrimeBalance.contract hc support pS yS py ms (fun q hq => (good q hq).2) ue ve balance
  have odds : Odd (2^a+1) := by
    have e : Even (2^a:ℕ) := (even_iff_two_dvd.mpr (dvd_pow_self 2 ha.ne'))
    exact e.add_one
  have oddbal : A*ordCompl[2](U*V)=B*y := by
    change ordCompl[2](((2^a+1)*C)*(∏t∈T,(1+t)))*ordCompl[2](U*V)=B*y at stripped
    rwa [mul_assoc (2^a+1) C,Nat.ordCompl_mul,ReducedFractions.strip odds] at stripped
  obtain ⟨ye,pe,de,je,_,_,ge,_⟩ :=
    ReducedFractions.decode fp bp PP.1 YY.1 PP.2 oddG up vp pu yuv ue ve oddbal
  change Y=y at ye
  change P=p at pe
  change D=G at de
  change J=ordCompl[2](U*V) at je
  change g*y=A at ge
  have df : D.primeFactors=M := by
    rw [de]
    exact Nat.primeFactors_prod (fun q hq => (support q (ms hq)).1)
  have allset : T∪D.primeFactors∪{P,Y}=S := by
    rw [df,pe,ye,Finset.union_assoc]
    apply sdiff_union_of_subset
    intro r hr
    rcases mem_union.mp hr with a | a
    · exact ms a
    · rcases mem_insert.mp a with rfl | a
      · exact pS
      · exact (mem_singleton.mp a) ▸ yS
  have jp := Nat.ordCompl_pos 2 (Nat.mul_pos up vp).ne'
  have poss := ReducedFractions.sector fp bp jp YY.1 (yuv.coprime_dvd_right (Nat.ordCompl_dvd _ _)) oddbal
  have limit := PrimeBalance.dyadic ha ck hc support pS yS py ms (fun q hq => (good q hq).2.2) balance
  have ovJ : ordCompl[2] V∣J := by rw [je,Nat.ordCompl_mul]; exact dvd_mul_left _ _
  have BX : B≤c*X := by
    apply Nat.mul_le_mul_left c
    have raw : (∏t∈T,t)≤∏t∈T,(1+t) := prod_le_prod' (fun t _ => by omega)
    exact raw.trans (Nat.le_mul_of_pos_left _ ck)
  have charged (large : c+1<p) : M.card≤R+2 ∧ a≤ν+R^2+9*R+16 := by
    have locate (z : ℕ) (zS : z∈S) (yz : y≤z) : z∣2^a+1 ∨ ∃t∈S,z<t ∧ z∣1+t :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.large_parent_source
        ha hc zS hS ((large.trans py).trans_le yz) original
    have leaves (q : ℕ) (hq : q∈M) :
        3≤(1+q).factorization 2 ∧ Odd ((1+q).factorization 2) ∧
        2^(1+q).factorization 2=1+q ∧ q∣1+p := by
      obtain ⟨lo,odd,shape⟩ :=
        OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.mersenne_exponent_odd_ge_three
          (support q (ms hq)).1 (good q hq).1 (good q hq).2.1
      exact ⟨lo,odd,shape,(good q hq).2.2⟩
    obtain ⟨_,card,_,_,exponent⟩ :=
      SourcePaths.bounded_fork hc.pos xp rfl BX up vp py yS oddbal locate ve leaves limit
    exact ⟨card,exponent⟩
  exact ⟨ye,pe,df,allset,poss,charged,ge,V,vp,ve,ovJ⟩

end Reconstruction

namespace MersenneDivisors
open Finset
open scoped Classical

theorem pure_factor {X D : ℕ} (pure : ordCompl[2] X = 1) (dv : D ∣ X) :
    ∃ k : ℕ, D = 2 ^ k := by
  have hx := Nat.ordProj_mul_ordCompl_eq_self X 2
  rw [pure, mul_one] at hx
  have dv2 : D ∣ 2 ^ X.factorization 2 := by rw [hx]; exact dv
  obtain ⟨k, _, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv2
  exact ⟨k, eq⟩

theorem odd_power_shift_not_dyadic {r e k : ℕ} (r1 : 1 < r) (ro : Odd r)
    (e2 : 2 ≤ e) : 1 + r ^ e ≠ 2 ^ k := by
  intro eq
  obtain ⟨u, hu⟩ := ro
  have rpow : 1 ≤ r ^ 2 := by calc
    1 ≤ r := by omega
    _ ≤ r ^ 2 := by nlinarith [Nat.mul_le_mul_left r (show 1 ≤ r by omega)]
  have sq : r ^ 2 ≡ 1 [MOD 2 * (r + 1)] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' rpow).mpr
    refine ⟨u, ?_⟩
    zify [rpow]
    rw [hu]
    push_cast
    ring
  have big : r + 1 < 1 + r ^ e := by
    have h := Nat.pow_lt_pow_right r1 (show 1 < e by omega)
    simp only [pow_one] at h
    omega
  rcases Nat.even_or_odd e with ⟨v, hv⟩ | ⟨v, hv⟩
  · have exp : e = 2 * v := by omega
    have r2e : r ^ e ≡ 1 [MOD 2 * (r + 1)] := by
      rw [exp, pow_mul]
      simpa using sq.pow v
    have d4 : 4 ∣ 2 * (r + 1) := ⟨u + 1, by omega⟩
    have rem : r ^ e ≡ 1 [MOD 4] := r2e.of_dvd d4
    have k2 : 2 ≤ k := by
      by_contra! hk
      interval_cases k <;> norm_num at eq <;> omega
    have div : 4 ∣ 1 + r ^ e := eq ▸ (pow_dvd_pow 2 k2)
    change r ^ e % 4 = 1 % 4 at rem
    omega
  · have exp : e = 2 * v + 1 := by omega
    have r2e : r ^ e ≡ r [MOD 2 * (r + 1)] := by
      rw [exp, pow_succ, pow_mul]
      simpa using (sq.pow v).mul_right r
    have out : 2 ^ k ≡ r + 1 [MOD 2 * (r + 1)] := by
      rw [←eq, Nat.add_comm 1]
      exact r2e.add_right 1
    have factor : r + 1 ∣ 2 ^ k :=
      Nat.modEq_zero_iff_dvd.mp ((out.of_dvd (dvd_mul_left _ _)).trans
        (dvd_refl (r + 1)).modEq_zero_nat)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp factor
    have lt : j < k := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      simpa only [←hj, ←eq] using big
    have factor2 : 2 * (r + 1) ∣ 2 ^ k := by
      rw [hj, ←pow_succ']
      exact pow_dvd_pow _ lt
    have bad : 2 * (r + 1) ∣ r + 1 :=
      Nat.modEq_zero_iff_dvd.mp (out.symm.trans factor2.modEq_zero_nat)
    have := Nat.le_of_dvd (Nat.succ_pos r) bad
    omega

theorem pure_core {c : ℕ} {T : Finset ℕ} (hc : Odd c)
    (powerful : ∀ r ∈ c.primeFactors, 2 ≤ c.factorization r)
    (pure : ordCompl[2] ((∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)) *
      (∏ t ∈ T, (1 + t))) = 1) : c = 1 := by
  by_contra ne
  have cp := Nat.minFac_prime ne
  let r := c.minFac
  have rc : r ∣ c := Nat.minFac_dvd c
  have rm : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨cp, rc, hc.pos.ne'⟩
  have pr : r.Prime := cp
  have ro : Odd r := pr.odd_of_ne_two (fun he => by
    obtain ⟨u, hu⟩ := hc
    rw [he] at rc
    omega)
  have d : 1 + r ^ c.factorization r ∣ (∏ z ∈ c.primeFactors, (1 + z ^ c.factorization z)) *
      (∏ t ∈ T, (1 + t)) := dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun z => 1 + z ^ c.factorization z) rm) _
  obtain ⟨k, eq⟩ := pure_factor pure d
  exact odd_power_shift_not_dyadic cp.one_lt ro (powerful r rm) eq

theorem no_binary_dvd {q k a : ℕ} (qp : q.Prime) (q3 : 3 < q)
    (shape : 1 + q = 2 ^ k) : ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  have limit := mersenne_linear_bound (A := 1) (B := 1) (a := a) (by decide) (by decide)
    shape.symm (by simpa using hd)
  have q4 : q = 4 := by norm_num at limit; omega
  subst q
  exact (by decide : ¬ Nat.Prime 4) qp

end MersenneDivisors

namespace MersenneDivisors
open Finset
open scoped Classical

theorem pure_support {a p y : ℕ} {S T : Finset ℕ} (ha : 2 ≤ a) (tS : T ⊆ S)
    (primes : ∀ t ∈ S, t.Prime ∧ 3 ≤ t)
    (dyad : ∀ t ∈ T, ∃ k : ℕ, 1 + t = 2 ^ k)
    (rest : ∀ z ∈ S, z = p ∨ z = y ∨ ∃ k : ℕ, 1 + z = 2 ^ k)
    (notp : ∀ t ∈ T, 3 < t → ¬ t ∣ 1 + p)
    (bal : (2 ^ a + 1) * (∏ z ∈ S, (1 + z)) = (2 * 2 ^ a) * (∏ z ∈ S, z))
    (seed : (2 ^ a + 1).gcd (∏ t ∈ T, t) * y = 2 ^ a + 1) :
    T ⊆ {3} := by
  let g := (2 ^ a + 1).gcd (∏ t ∈ T, t)
  have dg : g ∣ ∏ t ∈ T, t := Nat.gcd_dvd_right _ _
  have cop : (2 ^ a + 1).Coprime (∏ t ∈ T.erase 3, t) := by
    apply Nat.Coprime.prod_right
    intro t ht
    obtain ⟨ne, mem⟩ := mem_erase.mp ht
    obtain ⟨pp, lo⟩ := primes t (tS mem)
    obtain ⟨k, shp⟩ := dyad t mem
    exact (pp.coprime_iff_not_dvd.mpr (no_binary_dvd pp (by omega) shp)).symm
  have dg' : g ∣ 3 * (∏ t ∈ T.erase 3, t) := by
    by_cases h3 : 3 ∈ T
    · have he := Finset.mul_prod_erase T id h3
      change 3 * (∏ t ∈ T.erase 3, t) = ∏ t ∈ T, t at he
      rwa [he]
    · rw [erase_eq_of_notMem h3]
      exact dvd_mul_of_dvd_right dg _
  have gd3 : g ∣ 3 :=
    (cop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right dg'
  intro t ht
  obtain ⟨pp, t3⟩ := primes t (tS ht)
  by_contra hn
  have ne : t ≠ 3 := by simpa only [mem_singleton] using hn
  have big : 3 < t := by omega
  obtain ⟨k, shape⟩ := dyad t ht
  have nd (j : ℕ) : ¬ t ∣ 2 ^ j :=
    fun hd => (by omega : ¬ t ≤ 2) (Nat.le_of_dvd (by decide) (pp.dvd_of_dvd_pow hd))
  have nyt : ¬ t ∣ 1 + y := by
    intro hd
    have de : t ∣ 2 ^ a + (1 + g) := by
      have eq : g * (1 + y) = 2 ^ a + (1 + g) := by
        change g * y = 2 ^ a + 1 at seed
        calc
          _ = g * y + g := by ring
          _ = _ := by rw [seed]; ring
      rw [← eq]
      exact dvd_mul_of_dvd_right hd _
    have dgpow : ∃ j : ℕ, j ≤ a ∧ 1 + g = 2 ^ j := by
      rcases (Nat.dvd_prime Nat.prime_three).mp gd3 with gg | gg
      · exact ⟨1, by omega, by rw [gg]; decide⟩
      · exact ⟨2, ha, by rw [gg]; decide⟩
    obtain ⟨j, jle, jg⟩ := dgpow
    have split : 2 ^ a + (1 + g) = 2 ^ j * (2 ^ (a-j) + 1) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le jle, jg]
    exact no_binary_dvd pp big shape ((pp.dvd_mul.mp (split ▸ de)).resolve_left (nd j))
  have d : t ∣ (2 ^ a + 1) * (∏ z ∈ S, (1 + z)) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (tS ht)) _
  have d' := (pp.dvd_mul.mp d).resolve_left (no_binary_dvd pp big shape)
  obtain ⟨z, hz, zdiv⟩ := pp.prime.exists_mem_finset_dvd d'
  rcases rest z hz with rfl | rfl | ⟨j, hj⟩
  · exact notp t ht big zdiv
  · exact nyt zdiv
  · exact nd j (hj ▸ zdiv)

theorem pure_core_support {a c p y : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : Odd c) (powerful : ∀ r ∈ c.primeFactors, 2 ≤ c.factorization r)
    (pr : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2 ^ a * c) (pS : p ∈ S) (yS : y ∈ S)
    (py : p < y) (pdy : p ∣ 1 + y)
    (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r)) :
    let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
    let T := S \ (M ∪ {p, y})
    ordCompl[2] ((∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)) *
      (∏ t ∈ T, (1 + t))) = 1 → c = 1 ∧ T ⊆ {3} := by
  intro M T pure
  have one := pure_core hc powerful pure
  refine ⟨one, ?_⟩
  subst c
  have pureT : ordCompl[2] (∏ t ∈ T, (1 + t)) = 1 := by simpa using pure
  have ts : T ⊆ S := sdiff_subset
  have base : ∀ t ∈ S, t.Prime ∧ 3 ≤ t := by
    intro t ht
    obtain ⟨pp, nd⟩ := pr t ht
    refine ⟨pp, ?_⟩
    have ne : t ≠ 2 := by
      rintro rfl
      exact nd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) 1)
    have := pp.two_le
    omega
  have shapeT (t : ℕ) (ht : t ∈ T) : ∃ k : ℕ, 1+t=2^k :=
    pure_factor pureT (Finset.dvd_prod_of_mem (fun r => 1+r) ht)
  have shapeM (t : ℕ) (ht : t ∈ M) : ∃ k : ℕ, 1+t=2^k :=
    pure_factor (mem_filter.mp ht).2.2.1 (dvd_refl _)
  have rest (z : ℕ) (hz : z ∈ S) : z=p ∨ z=y ∨ ∃ k : ℕ, 1+z=2^k := by
    by_cases zp : z=p
    · exact .inl zp
    by_cases zy : z=y
    · exact .inr (.inl zy)
    by_cases zm : z∈M
    · exact .inr (.inr (shapeM z zm))
    exact .inr (.inr (shapeT z (mem_sdiff.mpr ⟨hz, by simp [zp,zy,zm]⟩)))
  have notp (t : ℕ) (ht : t ∈ T) (big : 3<t) (div : t∣1+p) : False := by
    obtain ⟨k, shape⟩ := shapeT t ht
    have puret : ordCompl[2] (1+t)=1 := by rw [shape, Nat.ordCompl_self_pow Nat.prime_two]
    have mem : t∈M := mem_filter.mpr ⟨ts ht,big,puret,div⟩
    exact (mem_sdiff.mp ht).2 (mem_union_left _ mem)
  have ap : 0 < a := by omega
  have sigma := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ap hc
  have nb : (2 ^ a + 1) * (∏ z ∈ S, (1 + z)) = (2 * 2 ^ a) * (∏ z ∈ S, z) := by
    rw [sigma] at bal
    simpa using bal
  have recon := (Reconstruction.reconstruct ap hc pr pS yS py pdy bal).1
  change ((2^a+1)*ordCompl[2] ((∏ r ∈ (1:ℕ).primeFactors, (1+r^(1:ℕ).factorization r))*
    (∏t∈T, (1+t))))/(((2^a+1)*ordCompl[2] ((∏ r ∈ (1:ℕ).primeFactors,
    (1+r^(1:ℕ).factorization r))*(∏t∈T,(1+t)))).gcd (1*∏t∈T,t)) = y at recon
  simp only [Nat.primeFactors_one,prod_empty,one_mul,pureT,mul_one] at recon
  have root : (2 ^ a + 1).gcd (∏ t ∈ T, t) * y = 2 ^ a + 1 := by
    rw [←recon]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact pure_support (by omega) ts base shapeT rest notp nb root

end MersenneDivisors

namespace MersenneDivisors
open Finset
open scoped Classical

private theorem gcd_cross {A F B R g : ℕ} (cop : A.Coprime R)
    (d1 : g ∣ A * F) (d2 : g ∣ B * R) : g ∣ F * B := by
  have h1 : g ∣ (F * B) * A := by
    rw [show (F*B)*A=(A*F)*B by ring]
    exact dvd_mul_of_dvd_left d1 B
  have h2 : g ∣ (F * B) * R := by
    rw [show (F*B)*R=F*(B*R) by ring]
    exact dvd_mul_of_dvd_right d2 F
  have both := Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_left, cop.gcd_eq_one, mul_one] at both

private theorem strip_product (U : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ t ∈ U, f t) = ∏ t ∈ U, ordCompl[2] (f t) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert t U ht ih => simp only [prod_insert ht, Nat.ordCompl_mul, ih]

theorem complementary_bounds {a c p y : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (pr : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2 ^ a * c)
    (pS : p ∈ S) (yS : y ∈ S) (py : p < y) (pdy : p ∣ 1 + y)
    (bal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * (∏ r ∈ S, r)) :
    let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
    let T := S \ (M ∪ {p, y})
    let J := T.filter (fun t => ordCompl[2] (1 + t) ≠ 1)
    let C := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
    let X := C * ∏ t ∈ T, (1 + t)
    let F := ordCompl[2] (C * ∏ t ∈ J, (1 + t))
    let B₀ := c * ∏ t ∈ J, t
    let G := 3 * F * B₀
    ordCompl[2] X = F ∧ ((2 ^ a + 1) * F).gcd (c * ∏ t ∈ T, t) ∣ G ∧
      ∀ t ∈ T, ordCompl[2] (1 + t) = 1 → t ≤ (2 * F + G) ^ 2 := by
  intro M T J C X F B₀ G
  let R := T.filter (fun t => ordCompl[2] (1+t)=1)
  let U := ∏ t ∈ R.erase 3, t
  let B := c * ∏ t ∈ T, t
  let g := ((2^a+1)*F).gcd B
  have tS : T ⊆ S := sdiff_subset
  have rT : R ⊆ T := filter_subset _ _
  have jT : J ⊆ T := filter_subset _ _
  have cp : 0<C := Finset.prod_pos (fun _ _ => by positivity)
  have fp : 0<F := Nat.ordCompl_pos 2 (Nat.mul_pos cp (Finset.prod_pos (fun _ _ => by positivity))).ne'
  have bp : 0<B₀ := Nat.mul_pos hc.pos (Finset.prod_pos (fun t ht => (pr t (tS (jT ht))).1.pos))
  have gp : 0<G := Nat.mul_pos (Nat.mul_pos (by decide) fp) bp
  have part (f : ℕ → ℕ) : (∏ t ∈ R, f t) * (∏ t ∈ J, f t) = ∏ t ∈ T, f t :=
    Finset.prod_filter_mul_prod_filter_not T (fun t => ordCompl[2] (1+t)=1) f
  have rpure : ordCompl[2] (∏ t ∈ R, (1+t)) = 1 := by
    rw [strip_product]
    exact Finset.prod_eq_one (fun t ht => (mem_filter.mp ht).2)
  have fe : ordCompl[2] X = F := by
    have xx : X = (C * ∏ t ∈ J, (1+t)) * ∏ t ∈ R, (1+t) := by
      dsimp [X]
      rw [←part (fun t => 1+t)]
      ring
    rw [xx, Nat.ordCompl_mul, rpure, mul_one]
  have be : B = B₀ * ∏ t ∈ R, t := by
    dsimp [B, B₀]
    rw [←part (fun t => t)]
    change c * ((∏t∈R,t) * (∏t∈J,t)) = (c * (∏t∈J,t)) * (∏t∈R,t)
    ring
  have base (t : ℕ) (ht : t ∈ S) : t.Prime ∧ 3 ≤ t := by
    obtain ⟨pp, nd⟩ := pr t ht
    refine ⟨pp, ?_⟩
    have ne : t ≠ 2 := by rintro rfl; exact nd (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have := pp.two_le
    omega
  have cop : (2^a+1).Coprime U := by
    apply Nat.Coprime.prod_right
    intro t ht
    obtain ⟨ne, mem⟩ := mem_erase.mp ht
    obtain ⟨pp, lo⟩ := base t (tS (rT mem))
    obtain ⟨k, shape⟩ := pure_factor (mem_filter.mp mem).2 (dvd_refl _)
    exact (pp.coprime_iff_not_dvd.mpr (no_binary_dvd pp (by omega) shape)).symm
  have ru : (∏ t ∈ R, t) ∣ 3*U := by
    by_cases has : 3∈R
    · have h := Finset.mul_prod_erase R id has
      change 3*U=∏t∈R,t at h
      rw [h]
    · dsimp [U]
      rw [erase_eq_of_notMem has]
      exact dvd_mul_left _ _
  have db : g ∣ (3*B₀)*U := by
    have one : B ∣ B₀*(3*U) := be ▸ (Nat.mul_dvd_mul_left B₀ ru)
    have d := (Nat.gcd_dvd_right ((2^a+1)*F) B).trans one
    change g ∣ B₀*(3*U) at d
    convert d using 1 <;> ring
  have gd : g ∣ G := by
    have d := gcd_cross cop (Nat.gcd_dvd_left ((2^a+1)*F) B) db
    change g ∣ F*(3*B₀) at d
    dsimp [G]
    convert d using 1 <;> ring
  have root : g * y = (2^a+1)*F := by
    have h := (Reconstruction.reconstruct ha hc pr pS yS py pdy bal).1
    change ((2^a+1)*ordCompl[2] X)/(((2^a+1)*ordCompl[2] X).gcd B)=y at h
    rw [fe] at h
    change ((2^a+1)*F)/g=y at h
    rw [←h]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  refine ⟨fe, gd, ?_⟩
  intro t ht th
  obtain ⟨pp, t3⟩ := base t (tS ht)
  have gl := Nat.le_of_dvd gp gd
  have low : 2*F+G ≤ (2*F+G)^2 := by
    nlinarith [Nat.mul_le_mul_left (2*F+G) (show 1≤2*F+G by omega)]
  by_cases three : t ≤ 3
  · omega
  have h3 : 3<t := by omega
  obtain ⟨k, shape⟩ := pure_factor th (dvd_refl _)
  have nd (j : ℕ) : ¬ t ∣ 2^j :=
    fun h => (by omega : ¬t≤2) (Nat.le_of_dvd (by decide) (pp.dvd_of_dvd_pow h))
  have sigma := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ha hc
  have noP : ¬ t∣1+p := fun d => (mem_sdiff.mp ht).2
    (mem_union_left _ (mem_filter.mpr ⟨tS ht,h3,th,d⟩))
  have fac : t∣X ∨ t∣1+y := by
    have d : t∣ ((2^a+1)*C) * (∏z∈S,(1+z)) := by
      change (∏r∈(2^a*c).primeFactors, (1+r^(2^a*c).factorization r)) = (2^a+1)*C at sigma
      rw [←sigma,bal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (tS ht)) _
    rcases pp.dvd_mul.mp d with core | donor
    · have dc := (pp.dvd_mul.mp core).resolve_left (no_binary_dvd pp h3 shape)
      exact .inl (dvd_mul_of_dvd_left dc _)
    obtain ⟨z, hz, zd⟩ := pp.prime.exists_mem_finset_dvd donor
    by_cases zT : z∈T
    · exact .inl (dvd_mul_of_dvd_right (zd.trans (Finset.dvd_prod_of_mem (fun r=>1+r) zT)) _)
    have rem : z∈M∪{p,y} := by
      by_contra no
      exact zT (mem_sdiff.mpr ⟨hz,no⟩)
    rcases mem_union.mp rem with zM | zPy
    · obtain ⟨j, eq⟩ := pure_factor (mem_filter.mp zM).2.2.1 (dvd_refl _)
      exact (nd j (eq ▸ zd)).elim
    rcases mem_insert.mp zPy with rfl | zY
    · exact (noP zd).elim
    · exact .inr (mem_singleton.mp zY ▸ zd)
  rcases fac with fx | fy
  · have d : t ∣ (2^X.factorization 2)*ordCompl[2] X := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact fx
    have tf : t∣F := fe ▸ (pp.dvd_mul.mp d).resolve_left (nd _)
    have bound := Nat.le_of_dvd fp tf
    omega
  · have de : t ∣ F*2^a+(F+g) := by
      have eq : g*(1+y)=F*2^a+(F+g) := by
        calc
          _ = g*y+g := by ring
          _ = _ := by rw [root]; ring
      rw [←eq]
      exact dvd_mul_of_dvd_right fy _
    have cap := mersenne_linear_bound fp (by omega : 0<F+g) shape.symm de
    exact cap.trans (Nat.pow_le_pow_left (by omega : F+(F+g)≤2*F+G) 2)

end MersenneDivisors

namespace BoundedComplement
open Finset

theorem bounded (c : ℕ) (radius height : Finset ℕ → ℕ) :
    ∃ L : ℕ, ∀ (T : Finset ℕ) (a m : ℕ),
      (∀t∈T, ordCompl[2](1+t)=1 → t≤radius (T.filter (fun t => ordCompl[2](1+t)≠1))) →
      (∀t∈T, ordCompl[2](1+t)≠1 → t≤c+1) →
      a≤height T → m≤a+1 → m≤L := by
  classical
  let E := (range (c+2)).powerset
  let K := max (c+1) (E.sup radius)
  let A := (range (K+1)).powerset
  refine ⟨A.sup height+1,?_⟩
  intro T a m dyadic other ah mm
  let J := T.filter (fun t => ordCompl[2](1+t)≠1)
  have jE : J∈E := by
    apply mem_powerset.mpr
    intro t ht
    obtain ⟨inT,non⟩ := mem_filter.mp ht
    exact mem_range.mpr (by have h := other t inT non; omega)
  have tA : T∈A := by
    apply mem_powerset.mpr
    intro t ht
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    by_cases h : ordCompl[2](1+t)=1
    · exact ((dyadic t ht h).trans (Finset.le_sup (f:=radius) jE)).trans (le_max_right _ _)
    · exact (other t ht h).trans (le_max_left _ _)
  have hh : height T≤A.sup height := Finset.le_sup (f:=height) tA
  omega

end BoundedComplement

namespace DyadicComplement
open Finset
open scoped Classical

theorem tiny_product {T : Finset ℕ} (small : T⊆{3}) : (∏t∈T,t)=1 ∨ (∏t∈T,t)=3 := by
  by_cases has : 3∈T
  · have eq : T={3} := Subset.antisymm small (singleton_subset_iff.mpr has)
    right
    simp [eq]
  · have eq : T=∅ := eq_empty_iff_forall_notMem.mpr (fun t ht => has ((mem_singleton.mp (small ht)) ▸ ht))
    left
    simp [eq]

private theorem val_odd {n : ℕ} (o : Odd n) : n.factorization 2=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  obtain ⟨k,h⟩ := o
  omega

theorem shift_val {a j g p V : ℕ} (jlt : j<a) (og : Odd g) (op : Odd p) (vp : 0<V)
    (h : (g*V)*p=2^a+2^j) : V=2^j*ordCompl[2] V := by
  have k : 0<a-j := by omega
  have pw : 2^a+2^j=2^j*(2^(a-j)+1) := by
    rw [mul_add,mul_one,←pow_add,Nat.add_sub_of_le jlt.le]
  have odd : Odd (2^(a-j)+1) :=
    (show Even (2^(a-j):ℕ) from even_iff_two_dvd.mpr (dvd_pow_self 2 k.ne')).add_one
  have e := congrArg (fun n : ℕ => n.factorization 2) (h.trans pw)
  have extract {m n : ℕ} (m0 : m≠0) (n0 : n≠0) :
      (m*n).factorization 2=m.factorization 2+n.factorization 2 := by
    rw [Nat.factorization_mul m0 n0,Finsupp.add_apply]
  rw [extract (Nat.mul_pos og.pos vp).ne' op.pos.ne', extract og.pos.ne' vp.ne',
    extract (Nat.two_pow_pos _).ne' odd.pos.ne', val_odd og,val_odd op,val_odd odd,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,zero_add,add_zero,add_zero] at e
  have ep := Nat.ordProj_mul_ordCompl_eq_self V 2
  change 2^V.factorization 2*ordCompl[2] V=V at ep
  calc
    V = 2^V.factorization 2*ordCompl[2] V := ep.symm
    _ = 2^j*ordCompl[2] V := congrArg (fun t : ℕ => 2^t*ordCompl[2] V) e

theorem excluded {a g B p y V q e : ℕ} (ha : 5≤a) (b13 : B=1 ∨ B=3) (gd : g∣B)
    (seed : g*y=2^a+1) (edge : 1+y=V*p) (vp : 0<V) (po : Odd p)
    (od : ordCompl[2] V∣B/g) (qp : q.Prime) (qbig : 3<q)
    (shape : 2^e=1+q) (dvd : q∣1+p) : False := by
  have g13 : g=1 ∨ g=3 := by
    rcases b13 with b | b
    · left; exact Nat.dvd_one.mp (b ▸ gd)
    · exact (Nat.dvd_prime Nat.prime_three).mp (b ▸ gd)
  have gv : g*V*p=2^a+(1+g) := by
    calc
      g*V*p = g*(1+y) := by rw [edge];ring
      _ = (g*y)+g := by ring
      _ = _ := by rw [seed];ring
  have threeD : ∃ j : ℕ, j≤4 ∧ 1+g+g*V=2^j := by
    rcases g13 with gg | gg
    · subst g
      have vh := shift_val (j:=1) (by omega : 1<a) (by decide : Odd 1) po vp gv
      have oc : ordCompl[2] V=1 ∨ ordCompl[2] V=3 := by
        rcases b13 with rfl | rfl
        · left; exact Nat.dvd_one.mp (by simpa using od)
        · apply (Nat.dvd_prime Nat.prime_three).mp
          simpa using od
      rcases oc with hh | hh <;> rw [hh] at vh
      · exact ⟨2,by decide,by omega⟩
      · exact ⟨3,by decide,by omega⟩
    · subst g
      have B3 : B=3 := by rcases b13 with rfl | rfl <;> norm_num at *
      have oc : ordCompl[2] V=1 := Nat.dvd_one.mp (by simpa [B3] using od)
      have vh := shift_val (j:=2) (by omega : 2<a) (by decide : Odd 3) po vp gv
      rw [oc] at vh
      exact ⟨4,by decide,by omega⟩
  obtain ⟨j,j4,jg⟩ := threeD
  have both : q∣2^a+2^j := by
    rw [←jg,show 2^a+(1+g+g*V)=g*V*(1+p) by
      rw [mul_add,mul_one,gv];ring]
    exact dvd_mul_of_dvd_right dvd _
  have w : 2^a+2^j = 2^j*(2^(a-j)+1) := by
    rw [mul_add,mul_one,←pow_add,Nat.add_sub_of_le (by omega : j≤a)]
  rw [w] at both
  rcases qp.dvd_mul.mp both with empty | pos
  · have le : q≤2 := Nat.le_of_dvd (by decide) (qp.dvd_of_dvd_pow empty)
    omega
  · have sharp := MersenneDivisors.mersenne_linear_bound_sharp (A:=1) (B:=1) (a:=a-j)
      (by decide) (by decide) shape (by simpa using pos)
    omega

end DyadicComplement

namespace PreliminaryFacts
open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1

theorem all_three : H1 ∧ H2 ∧ H3 := by
  refine ⟨fun p e => Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _), ?_, ?_⟩
  · intro n hn
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  · intro n hn bal
    let S := n.primeFactors.erase 2
    have div : (∏ _ ∈ S, (2:ℕ)) ∣ ∏ p ∈ S, (1+p^n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨p2, pP⟩ := Finset.mem_erase.mp hp
      have odd := (Nat.prime_of_mem_primeFactors pP).odd_of_ne_two p2
      exact even_iff_two_dvd.mp ((show Odd (p^n.factorization p) from odd.pow).one_add)
    have total : 2^S.card ∣ 2*n := by
      rw [←bal, ←Finset.prod_const]
      exact div.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
    have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2*n ≠ 0)).mp total
    simpa [S,Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne',Nat.prime_two.factorization_self,
      Nat.add_comm] using bound

end PreliminaryFacts

open Finset
open scoped Classical

/-- The reduced complementary numerator is one. The larger donor is a binary-source prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) → ∃ L : ℕ, ∀ T : Finset ℕ,
  let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  let X := C*(∏ t ∈ T,(1+t))
  let F := ordCompl[2] X
  let B := c*(∏ t ∈ T,t)
  let ν := X.factorization 2
  let R := ν+Nat.log 2 c
  (∃t∈T, c+1<t ∧ ordCompl[2](1+t)≠1) →
  1<F → F∣B → ∀ a∈Icc 5 (ν+R^2+9*R+16),
  let A := (2^a+1)*F
  let g := A.gcd B
  let Y := A/g
  let J := B/g
  let O := ordCompl[2](1+Y)
  let v := O.gcd J
  let P := O/v
  let D := ordCompl[2](1+P)/(J/v)
  Y∣2^a+1 → D.primeFactors.card≤R+2 →
  (∀ q∈D.primeFactors, (1+q).factorization 2 ≤ F.bitIndices.length+(F+g+g*((1+Y)/P)).bitIndices.length) →
  let S := T ∪ D.primeFactors ∪ {P,Y}
  4≤S.card → S ⊆ Icc 3 ((2^a+1)*C) → (∀ r∈S,r.Prime ∧ ¬r∣2^a*c) →
  ((2^a+1)*C)*(∏ r∈S,(1+r)) = (2*(2^a*c))*(∏ r∈S,r) →
  c+1<P → P<Y → P∣1+Y →
  (∀ q∈D.primeFactors, 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+P) → D.primeFactors.card≤L

/-- The complementary numerator supplies the larger donor; the denominator absorbs the binary source. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) → ∃ L : ℕ, ∀ T : Finset ℕ,
  let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  let X := C*(∏ t ∈ T,(1+t))
  let F := ordCompl[2] X
  let B := c*(∏ t ∈ T,t)
  let ν := X.factorization 2
  let R := ν+Nat.log 2 c
  (∃t∈T, c+1<t ∧ ordCompl[2](1+t)≠1) →
  ¬F∣B → ∀ a∈Icc 5 (min (Nat.log 2 (B/F.gcd B)) (ν+R^2+9*R+16)), 2^a+1∣ B/F.gcd B →
  let A := (2^a+1)*F
  let g := A.gcd B
  let Y := A/g
  let J := B/g
  let O := ordCompl[2](1+Y)
  let v := O.gcd J
  let P := O/v
  let D := ordCompl[2](1+P)/(J/v)
  Y=F/F.gcd B → D.primeFactors.card≤R+2 →
  (∀ q∈D.primeFactors, (1+q).factorization 2 ≤ F.bitIndices.length+(F+g+g*((1+Y)/P)).bitIndices.length) →
  let S := T ∪ D.primeFactors ∪ {P,Y}
  4≤S.card → S ⊆ Icc 3 ((2^a+1)*C) → (∀ r∈S,r.Prime ∧ ¬r∣2^a*c) →
  ((2^a+1)*C)*(∏ r∈S,(1+r)) = (2*(2^a*c))*(∏ r∈S,r) →
  c+1<P → P<Y → P∣1+Y →
  (∀ q∈D.primeFactors, 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+P) → D.primeFactors.card≤L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H4 := by
  intro h1 h2 _ _ _ c hc powerful
  obtain ⟨L₁,first⟩ := h1 c hc powerful
  obtain ⟨L₂,second⟩ := h2 c hc powerful
  let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  let radius (J : Finset ℕ) :=
    let f := ordCompl[2](C*(∏t∈J,(1+t)))
    let b := c*(∏t∈J,t)
    (2*f+3*f*b)^2
  let height (U : Finset ℕ) :=
    let ν := (C*(∏t∈U,(1+t))).factorization 2
    let R := ν+Nat.log 2 c
    ν+R^2+9*R+16
  obtain ⟨L₀,bounded⟩ := BoundedComplement.bounded c radius height
  refine ⟨max L₀ (max L₁ L₂),?_⟩
  intro a S b u ha size interval primes bal p pS big fed M _ budget
  obtain ⟨y,yS,py,pdy⟩ := fed
  let T := S \ (M ∪ {p,y})
  let X := C*(∏ t ∈ T,(1+t))
  let F := ordCompl[2] X
  let B := c*(∏ t ∈ T,t)
  let ν := X.factorization 2
  let R := ν+Nat.log 2 c
  let A := (2^a+1)*F
  let g := A.gcd B
  let Y := A/g
  let J := B/g
  let O := ordCompl[2](1+Y)
  let v := O.gcd J
  let P := O/v
  let D := ordCompl[2](1+P)/(J/v)
  have decoded := Reconstruction.reconstruct (by omega : 0<a) hc primes pS yS py pdy bal
  change Y=y ∧ P=p ∧ D.primeFactors=M ∧ T∪D.primeFactors∪{P,Y}=S ∧
    ((F∣B ∧ y∣2^a+1) ∨ (¬F∣B ∧ F/F.gcd B=y ∧ 2^a+1∣B/F.gcd B)) ∧
    (c+1<p → M.card≤R+2 ∧ a≤ν+R^2+9*R+16) ∧
    g*y=A ∧ ∃ V : ℕ, 0<V ∧ 1+y=V*p ∧ ordCompl[2] V∣J at decoded
  obtain ⟨ye,pe,df,ss,regime,bounds,source,V,Vpos,edge,oddDiv⟩ := decoded
  obtain ⟨charged,cap⟩ := bounds big
  have digits : ∀q∈D.primeFactors, (1+q).factorization 2 ≤
      F.bitIndices.length+(F+g+g*((1+Y)/P)).bitIndices.length := by
    rw [df,pe,ye]
    have quotient : (1+y)/p=V := by rw [edge,Nat.mul_div_cancel _ (primes p pS).1.pos]
    rw [quotient]
    have xp : 0<X := Nat.mul_pos (prod_pos (fun r _ => by omega)) (prod_pos (fun t _ => by omega))
    have fp : 0<F := Nat.ordCompl_pos 2 xp.ne'
    intro q hq
    obtain ⟨qS,above,form,div⟩ := mem_filter.mp hq
    obtain ⟨lo,_,shape⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.mersenne_exponent_odd_ge_three
        (primes q qS).1 above form
    exact Reconstruction.digit_budget fp source edge shape (by omega) div
  let test (L : ℕ) : Prop :=
    let S := T ∪ D.primeFactors ∪ {P,Y}
    4≤S.card → S ⊆ Icc 3 ((2^a+1)*C) → (∀ r∈S,r.Prime ∧ ¬r∣2^a*c) →
    ((2^a+1)*C)*(∏ r∈S,(1+r)) = (2*(2^a*c))*(∏ r∈S,r) →
    c+1<P → P<Y → P∣1+Y →
    (∀ q∈D.primeFactors, 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+P) → D.primeFactors.card≤L
  have convertBound (L : ℕ) (trial : test L) : M.card≤L := by
    dsimp only [test] at trial
    rw [ss,pe,ye,df] at trial
    have sigma := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times
      (by omega : 0<a) hc
    change u=(2^a+1)*C at sigma
    exact trial size (sigma ▸ interval) primes (sigma ▸ bal) big py pdy
      (fun q hq => (mem_filter.mp hq).2)
  have nonpure : 1<F := by
    have xp : 0<X := Nat.mul_pos (prod_pos (fun r _ => by omega)) (prod_pos (fun t _ => by omega))
    have fp : 0<F := Nat.ordCompl_pos 2 xp.ne'
    by_contra! h
    have pure : F=1 := by omega
    obtain ⟨ce,small⟩ := MersenneDivisors.pure_core_support ha hc powerful primes pS yS py pdy bal pure
    have b13 : B=1 ∨ B=3 := by
      change c*(∏t∈T,t)=1 ∨ c*(∏t∈T,t)=3
      rw [ce,one_mul]
      exact DyadicComplement.tiny_product small
    have seed : g*y=2^a+1 := by simpa only [A,pure,mul_one] using source
    have po : Odd p := (primes p pS).1.odd_of_ne_two (by
      rintro rfl
      exact (primes 2 pS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c))
    have empty : M=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨qS,above,mer,dv⟩ := mem_filter.mp hq
      have exponent := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.mersenne_exponent_odd_ge_three
        (primes q qS).1 above mer
      exact DyadicComplement.excluded ha b13 (Nat.gcd_dvd_right A B) seed edge Vpos po oddDiv
        (primes q qS).1 above exponent.2.2 dv
    have cover : T∪{p,y}=S := by simpa only [df,empty,union_empty,pe,ye] using ss
    have tc : T.card≤1 := (card_le_card small).trans (by simp)
    have pair : ({p,y}:Finset ℕ).card≤2 := by
      have b := card_insert_le p ({y}:Finset ℕ)
      simpa using b
    have count := card_union_le T ({p,y}:Finset ℕ)
    rw [cover] at count
    omega
  by_cases newPrime : ∃t∈T, c+1<t ∧ ordCompl[2](1+t)≠1
  swap
  · have flat (t : ℕ) (ht : t∈T) (h : ordCompl[2](1+t)≠1) : t≤c+1 := by
      by_contra! gt
      exact newPrime ⟨t,ht,gt,h⟩
    have rem := (MersenneDivisors.complementary_bounds (by omega : 0<a) hc primes pS yS py pdy bal).2.2
    have count : M.card≤a+1 := by omega
    exact (bounded T a M.card rem flat cap count).trans (le_max_left _ _)
  rcases regime with ⟨div,seed⟩ | ⟨no,prime,div⟩
  · have sY : Y∣2^a+1 := by rw [ye]; exact seed
    have got : test L₁ := first T newPrime nonpure div a (mem_Icc.mpr ⟨ha,cap⟩) sY (df.symm ▸ charged) digits
    exact ((convertBound L₁ got).trans (le_max_left _ _)).trans (le_max_right _ _)
  · have dbp : 0<B/F.gcd B := by
      have bp : 0<B := Nat.mul_pos hc.pos (prod_pos (fun t ht => (primes t (mem_sdiff.mp ht).1).1.pos))
      exact Nat.div_pos (Nat.le_of_dvd bp (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ bp)
    have ds := Nat.le_of_dvd dbp div
    have lg : a≤Nat.log 2 (B/F.gcd B) :=
      (Nat.le_log_iff_pow_le (by decide) dbp.ne').mpr (by omega)
    have got : test L₂ := second T newPrime no a (mem_Icc.mpr ⟨ha,le_min lg cap⟩) div (ye.trans prime.symm) (df.symm ▸ charged) digits
    exact ((convertBound L₂ got).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Every arithmetically admissible reconstructed support witnesses an instance of the parent. -/
theorem admissible (original : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H4) :
    ∀ c : ℕ, Odd c → (∀r∈c.primeFactors,2≤c.factorization r) → ∃L : ℕ,
      ∀ (T : Finset ℕ) (a Y P D : ℕ), 5≤a →
      let C := ∏ r∈c.primeFactors,(1+r^c.factorization r)
      let S := T ∪ D.primeFactors ∪ {P,Y}
      4≤S.card → S ⊆ Icc 3 ((2^a+1)*C) → (∀ r∈S,r.Prime ∧ ¬r∣2^a*c) →
      ((2^a+1)*C)*(∏ r∈S,(1+r)) = (2*(2^a*c))*(∏ r∈S,r) →
      c+1<P → P<Y → P∣1+Y →
      (∀ q∈D.primeFactors, 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+P) → D.primeFactors.card≤L := by
  obtain ⟨adj,fact,card⟩ := PreliminaryFacts.all_three
  intro c hc powerful
  obtain ⟨L,bound⟩ := original adj fact card c hc powerful
  refine ⟨L,?_⟩
  intro T a Y P D ha C S sz ib ps balance big py dv marked
  have pe : P∈S := by simp [S]
  have ye : Y∈S := by simp [S]
  have sigma := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times (by omega : 0<a) hc
  change (∏ q ∈ (2^a*c).primeFactors,(1+q^(2^a*c).factorization q))=(2^a+1)*C at sigma
  rw [←sigma] at ib balance
  let M := S.filter (fun q => 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+P)
  have msub : M⊆S := filter_subset _ _
  have cap := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.mersenne_quad_budget (by omega : 0<a) hc msub ps balance
    (fun q hq => ⟨(mem_filter.mp hq).2.1,(mem_filter.mp hq).2.2.1⟩)
  have md : (∏q∈M,q)∣1+P := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.prod_primes_dvd
    (fun q hq => (ps q (msub hq)).1) (fun q hq => (mem_filter.mp hq).2.2.2)
  have m := bound a S ha sz ib ps balance P pe big ⟨Y,ye,py,dv⟩ md cap
  apply le_trans _ m
  exact card_le_card (fun q hq => mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hq),marked q hq⟩)

theorem necessary (original : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H4) : H1 ∧ H2 := by
  constructor <;> intro c hc powerful
  all_goals
    obtain ⟨L,hL⟩ := admissible original c hc powerful
    refine ⟨L,?_⟩
  · intro T C X F B ν R _ _ _ a ha A g Y J O v P D _ _ _
    exact hL T a Y P D (mem_Icc.mp ha).1
  · intro T C X F B ν R _ _ a ha _ A g Y J O v P D _ _ _
    exact hL T a Y P D (mem_Icc.mp ha).1


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1_H4_R1
