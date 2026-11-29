import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1
import Mathlib

/-!
For the number of Mersenne fork children below one binary root, it suffices
to control two families: roots accompanied by a second large binary prime,
and descendants below an earlier fork with two large children. Each cutoff
may depend only on the fixed odd core. The implications also reverse.

The exact off-path denominator multiplies by odd off-path factors only.
Each step preserves D*p=2^e+u with 0<u≤D. Powers of two at arbitrarily
many preceding vertices cost nothing in this estimate. The final shift
can supply a Mersenne prime only up to 2D+1. Squarefreeness in the unitary
balance confines D to c times distinct simple off-path primes. This
extends the direct-child estimate of Masselorc (desk note 254486), whose
path estimate also retained the discarded powers of two. The bounded-offset
calculation for a single odd child is related to R2.H2.R2, next_exponent.
The parent reduction supplies the interpretation of large prime paths.
-/

/-
A binary source has the form d*t = 2^a+1. Descend from t along any
odd-prime successor path. Multiply d by each odd off-path cofactor, but
discard all powers of two. If the new denominator is D and the current
vertex is p, then D*p is a power of two plus a positive offset at most D.
In particular every Mersenne divisor of p+1 is at most 2*D+1, irrespective
of the length of the path or the magnitudes of its dyadic multipliers.
-/

namespace ForkCofactor

/-- A representation with a small offset survives a descent, including at a fork. -/
theorem step_offset {d D p r E u : ℕ} (hd : 0 < d) (hu : 0 < u) (small : u ≤ d)
    (eqn : d*p=2^E+u) (edge : (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) (d,p) (D,r)) :
    0<D ∧ ∃ e z : ℕ, 0<z ∧ z≤D ∧ D*r=2^e+z := by
  obtain ⟨j,m,hj,hm,hr,shift,den⟩ := edge
  change 2 ≤ r at hr
  change p+1=2^j*(m*r) at shift
  change D=d*m at den
  subst D
  have Dpos := Nat.mul_pos hd hm
  have dD : d ≤ d*m := Nat.le_mul_of_pos_right d hm
  have mass : 2^j*((d*m)*r) = 2^E+(u+d) := calc
    _ = d*(2^j*(m*r)) := by ring
    _ = d*(p+1) := by rw [shift]
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, eqn]; omega
  have enough : j ≤ E := by
    by_contra! h
    have hjump : 2*2^E ≤ 2^j := by
      simpa [pow_succ,Nat.mul_comm] using
        (Nat.pow_le_pow_right (by decide : 0<2) (show E+1 ≤ j by omega))
    have use := Nat.mul_le_mul hjump (show 2*d ≤ d*m*r by
      calc 2*d = d*2 := Nat.mul_comm _ _
           _ ≤ (d*m)*r := Nat.mul_le_mul dD hr)
    have ep := Nat.two_pow_pos E
    nlinarith [Nat.mul_le_mul_right (2^E) (show 1≤d by omega),
      Nat.mul_le_mul_left d (show 1≤2^E by omega)]
  have power : (2:ℕ)^E = 2^j*2^(E-j) := by rw [← pow_add]; congr 1; omega
  have dvd : 2^j ∣ u+d := (Nat.dvd_add_iff_right (Nat.pow_dvd_pow 2 enough)).mpr
    (mass ▸ dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := dvd
  have zp : 0<z := by by_contra! H; simp [show z=0 by omega] at hz; omega
  have jtwo : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj
  have dbl := Nat.mul_le_mul_right z jtwo
  have val : (d*m)*r=2^(E-j)+z := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
    rw [mass, power, hz, Nat.mul_add]
  exact ⟨Dpos, E-j, z, zp, by omega, val⟩

theorem path_offset {d t a : ℕ} (hd : 0<d) (seed : d*t=2^a+1)
    {v : ℕ × ℕ} (path : Relation.ReflTransGen (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) (d,t) v) :
    0<v.1 ∧ ∃ e z : ℕ, 0<z ∧ z≤v.1 ∧ v.1*v.2=2^e+z := by
  induction path with
  | refl => exact ⟨hd,a,1,by decide,hd,seed⟩
  | tail _ edge ih =>
    obtain ⟨pos,e,z,zpos,small,eqn⟩ := ih
    exact step_offset pos zpos small eqn edge

private theorem rotate {k : ℕ} (n : ℕ) :
    (2:ℕ)^(n%k) ≡ 2^n [MOD 2^k-1] := by
  have h : 1 ≡ (2:ℕ)^k [MOD 2^k-1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using
    ((h.pow (n/k)).mul_left (2^(n%k)))

theorem mersenne_shift_bound {D p E z k : ℕ} (hD : 0<D) (hz : 0<z) (small : z≤D)
    (oddD : Odd D) (oddZ : Odd z) (eqn : D*p=2^E+z) (hk : 0<k)
    (child : 2^k-1 ∣ p+1) : 2^k-1 ≤ 2*D+1 := by
  let M := 2^k-1
  have dv : M ∣ 2^E+(z+D) := by
    have h := dvd_mul_of_dvd_right child D
    simpa [M, Nat.mul_add,eqn,Nat.add_assoc] using h
  have reduced : M ∣ 2^(E%k)+(z+D) :=
    (((rotate (k:=k) E).add_right (z+D)).dvd_iff (dvd_refl M)).mpr dv
  by_cases zero : E%k=0
  · have bd := Nat.le_of_dvd (by positivity : 0 < 2^(E%k)+(z+D)) reduced
    simp [zero,M] at bd
    omega
  · have hpos : 0<E%k := Nat.pos_of_ne_zero zero
    have evenSum : Even (2^(E%k)+(z+D)) :=
      (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) zero).add (oddZ.add_odd oddD)
    have oddM : Odd M := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact ⟨2^i-1, by dsimp [M]; rw [pow_succ]; have := Nat.two_pow_pos i; omega⟩
    obtain ⟨v,hv⟩ := reduced
    have ve : Even v := by
      rw [hv] at evenSum
      exact (Nat.even_mul.mp evenSum).resolve_left (fun ev => by obtain ⟨i,hi⟩ := ev; obtain ⟨j,hj⟩ := oddM; omega)
    have vp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
    have vv : 2≤v := by obtain ⟨i,hi⟩ := ve; omega
    have two := Nat.mul_le_mul_left M vv
    have le : 2^(E%k) ≤ M := by
      have lt := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.mod_lt E hk)
      dsimp [M]; omega
    change M ≤ _
    omega

/-- Allow all positive powers of two in a path, and any number of intervening forks. -/
theorem mersenne_below_path {d t a D p k : ℕ} (hd : 0<d) (seed : d*t=2^a+1)
    (path : Relation.ReflTransGen (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) (d,t) (D,p)) (oddD : Odd D)
    (oddP : Odd p) (hk : 0<k) (child : 2^k-1 ∣ p+1) :
    2^k-1 ≤ 2*D+1 := by
  obtain ⟨pos,e,z,zpos,small,eqn⟩ := path_offset hd seed path
  change 0<D at pos
  change z≤D at small
  change D*p=2^e+z at eqn
  by_cases e0 : e=0
  · rw [e0,pow_zero] at eqn
    have lower := Nat.le_of_dvd (Nat.succ_pos p) child
    have hp : p ≤ D*p := by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right p pos
    omega
  · have even := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) e0
    have odd := oddD.mul oddP
    rw [eqn] at odd
    have oz : Odd z := by obtain ⟨i,hi⟩ := even; obtain ⟨j,hj⟩ := odd; exact ⟨j-i,by omega⟩
    exact mersenne_shift_bound pos zpos small oddD oz eqn hk child

end ForkCofactor

namespace ForkCofactor
open Finset

/-- Retaining the path vertices prevents counting them as possible outside resources. -/
theorem path_ledger {S : Finset ℕ} {a d t : ℕ} (seed : d*t=2^a+1) (start : t∈S)
    {v : ℕ × ℕ}
    (path : Relation.ReflTransGen (fun x y => (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) x y ∧ y.2∈S) (d,t) v) :
    v.2∈S ∧ ∃ P : Finset ℕ, P⊆S ∧ (∀ x∈P, v.2<x) ∧
      (v.1*v.2*(∏ q ∈ P,q)) ∣ (2^a+1)*(∏ q ∈ P,(q+1)) ∧
      (∀ q : ℕ, q.Prime → q∣v.1 → q∣2^a+1 ∨ ∃ x∈P,q∣x+1) := by
  induction path with
  | refl =>
    refine ⟨start,∅,by simp,by simp,by simp [seed],?_⟩
    intro q _ h
    exact Or.inl (seed ▸ dvd_mul_of_dvd_left h t)
  | @tail v w _ edge ih =>
    obtain ⟨mem,P,sub,larger,⟨b,fac⟩,src⟩ := ih
    obtain ⟨⟨j,m,hj,hm,hr,shift,den⟩,last⟩ := edge
    have two : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj
    have lt : w.2<v.2 := by
      have l := Nat.mul_le_mul two (show w.2 ≤ m*w.2 by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right w.2 hm)
      omega
    have fresh : v.2∉P := fun h => (larger _ h).false
    refine ⟨last,insert v.2 P,Finset.insert_subset mem sub,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact lt
      · exact lt.trans (larger x hx)
    · refine ⟨2^j*b,?_⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      calc (2^a+1)*((v.2+1)*∏ q∈P,(q+1)) = ((2^a+1)*∏ q∈P,(q+1))*(v.2+1) := by ring
           _ = _ := by rw [fac,shift,den]; ring
    · intro q prime dv
      rw [den] at dv
      rcases prime.dvd_mul.mp dv with old | new
      · rcases src q prime old with sd | ⟨x,hx,hq⟩
        · exact Or.inl sd
        · exact Or.inr ⟨x,mem_insert_of_mem hx,hq⟩
      · exact Or.inr ⟨_,mem_insert_self ..,shift ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left new _) _⟩

/-- All of the denominator outside c consists of distinct simple primes
off the path. A prime newly counted at the final shift cannot occur in it. -/
theorem outside_resources {a c C d t D p : ℕ} {S : Finset ℕ}
    (prime : ∀ q∈S,q.Prime) (start : t∈S) (seed : d*t=2^a+1)
    (oddD : Odd D) (bal : (2^a+1)*C*(∏ q∈S,(q+1))=2^(a+1)*c*(∏ q∈S,q))
    (path : Relation.ReflTransGen (fun x y => (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) x y ∧ y.2∈S) (d,t) (D,p)) :
    ∃ P T : Finset ℕ, P⊆S ∧ (∀ x∈P,p<x) ∧ T⊆S \ insert p P ∧
      D ∣ c*∏ q∈T,q ∧
      (∀ q∈T, q∣D ∧ (q∣2^a+1 ∨ ∃ x∈P,q∣x+1)) := by
  classical
  obtain ⟨endMem,P,sub,bigger,ledger,source⟩ := path_ledger seed start path
  change p∈S at endMem
  change ∀ x∈P,p<x at bigger
  change D*p*(∏q∈P,q) ∣ _ at ledger
  have fresh : p∉P := fun h => (bigger _ h).false
  let V := insert p P
  have vsub : V⊆S := Finset.insert_subset endMem sub
  have vpos : 0<∏ q∈V,q := Finset.prod_pos fun q h => (prime q (vsub h)).pos
  let R := S \ V
  have Pdvd : (∏ q∈P,(q+1)) ∣ ∏ q∈S,(q+1) :=
    Finset.prod_dvd_prod_of_subset P S (fun q => q+1) sub
  have mdiv : ((2^a+1)*(∏ q∈P,(q+1))) ∣ (2^a+1)*C*(∏ q∈S,(q+1)) := by
    rw [show (2^a+1)*C*(∏ q∈S,(q+1))=((2^a+1)*(∏ q∈S,(q+1)))*C by ring]
    exact (Nat.mul_dvd_mul_left _ Pdvd).trans (dvd_mul_right ..)
  have total := ledger.trans mdiv
  rw [bal] at total
  have partition : (∏ q∈R,q)*(∏ q∈V,q)=∏ q∈S,q :=
    Finset.prod_sdiff vsub
  have vd : D ∣ (2^(a+1)*c*(∏ q∈R,q)) := by
    apply (Nat.dvd_of_mul_dvd_mul_right vpos)
    rw [show (∏ q∈V,q)=p*∏q∈P,q by simp [V,fresh], ← Nat.mul_assoc D p]
    rw [←partition,show (∏ q∈V,q)=p*∏q∈P,q by simp [V,fresh]] at total
    simpa only [Nat.mul_assoc] using total
  have oddDv : D ∣ c*(∏q∈R,q) := by
    rw [Nat.mul_assoc] at vd
    exact ((Nat.coprime_two_left.mpr oddD).symm.pow_right _).dvd_of_dvd_mul_left vd
  let T := R.filter (fun q => q∣D)
  let N := R.filter (fun q => ¬q∣D)
  have split : (∏q∈T,q)*(∏q∈N,q)=∏q∈R,q := Finset.prod_filter_mul_prod_filter_not R _ _
  have cop : D.Coprime (∏q∈N,q) := Nat.Coprime.prod_right fun q hq =>
    let h := Finset.mem_filter.mp hq
    ((prime q ((Finset.mem_sdiff.mp h.1).1)).coprime_iff_not_dvd.mpr h.2).symm
  rw [←split, ←Nat.mul_assoc] at oddDv
  refine ⟨P,T,sub,bigger,Finset.filter_subset ..,cop.dvd_of_dvd_mul_right oddDv,?_⟩
  intro q hq
  obtain ⟨mem,dv⟩ := Finset.mem_filter.mp hq
  exact ⟨dv,source q (prime q (Finset.mem_sdiff.mp mem).1) dv⟩

end ForkCofactor

namespace ForkCofactor
open Finset

private theorem step_under {v w : ℕ × ℕ} (edge : (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) v w) :
    w.2 < v.2 ∧ w.2 ∣ 1+v.2 := by
  obtain ⟨j,m,hj,hm,hr,shift,_⟩ := edge
  have two : 2≤2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj
  have l := Nat.mul_le_mul two (show w.2 ≤ m * w.2 by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right w.2 hm)
  exact ⟨by omega,by rw [Nat.add_comm 1,shift]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _⟩

/-- Along supported paths an off-path prime in the denominator either comes
from the initial cofactor, or from a multiplier discarded at a strict ancestor. -/
theorem path_sources {S : Finset ℕ} (pr : ∀ x∈S,x.Prime) {d t : ℕ} (start : t∈S)
    {v : ℕ × ℕ} (path : Relation.ReflTransGen (fun x y => (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) x y ∧ y.2∈S) (d,t) v) :
    let reach := Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x<y ∧ x∣1+y)
    v.2∈S ∧ reach v.2 t ∧ ∀ q : ℕ, q.Prime → q∣v.1 → q∣d ∨
      ∃ x z : ℕ, x∈S ∧ z∈S ∧ reach v.2 x ∧ reach z t ∧ x<z ∧ x∣1+z ∧ q*x∣1+z := by
  dsimp only
  induction path with
  | refl => exact ⟨start,.refl,fun _ _ h => Or.inl h⟩
  | @tail v w _ edge ih =>
    rcases ih with ⟨mem,route,src⟩
    have under := step_under edge.1
    have next := And.intro (pr _ edge.2) under
    refine ⟨edge.2, route.head next, ?_⟩
    intro q prime dv
    obtain ⟨⟨j,m,_,_,_,shift,den⟩,hwm⟩ := edge
    rw [den] at dv
    rcases prime.dvd_mul.mp dv with prev | new
    · rcases src q prime prev with base | ⟨x,z,hs,hz,up,high,lt,dx,dz⟩
      · exact Or.inl base
      · exact Or.inr ⟨x,z,hs,hz,up.head next,high,lt,dx,dz⟩
    · refine Or.inr ⟨_,_,hwm,mem,.refl,route,under.1,under.2,?_⟩
      rw [Nat.add_comm 1,shift]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_right new w.2) _

/-- Lift any descending prime path above the fixed-core cutoff to its exact
odd denominators. -/
theorem lift_path {S : Finset ℕ} (odd : ∀ p∈S,Odd p)
    {L t p : ℕ} (lp : L<p) (large : 2≤L) (start : t∈S)
    (child : ∀ {x z : ℕ}, x.Prime → L<x → z∈S → x∣1+z → x∈S)
    (up : Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x<y ∧ x∣1+y) p t)
    {d : ℕ} (od : Odd d) :
    ∃ D : ℕ, Odd D ∧ Relation.ReflTransGen (fun x y => (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) x y ∧ y.2∈S) (d,t) (D,p) := by
  induction up generalizing d with
  | refl => exact ⟨d,od,.refl⟩
  | @tail v w old edge ih =>
    have lv := lp.trans_le (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.path_le old)
    have vm := child edge.1 lv start edge.2.2
    let j := (1+w).factorization 2
    let n := ordCompl[2] (1+w)
    have split : 2^j*n=1+w := Nat.ordProj_mul_ordCompl_eq_self (1+w) 2
    have no : Odd n := Nat.odd_iff.mpr (by
      have h := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+w≠0)
      omega)
    have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd (by omega)
      (by obtain ⟨i, hi⟩ := odd w start; exact ⟨i+1,by omega⟩)
    have dvd : v∣n := Nat.dvd_ordCompl_of_dvd_not_dvd edge.2.2 (odd v vm).not_two_dvd_nat
    obtain ⟨m,me⟩ := dvd
    have om : Odd m := (Nat.odd_mul.mp (me ▸ no : Odd (v*m))).2
    have one : (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) (d,w) (d*m,v) := by
      refine ⟨j,m,jp,om.pos,by dsimp only; omega,?_,rfl⟩
      change w+1=2^j*(m*v)
      rw [Nat.add_comm w,←split,me,Nat.mul_comm m v]
    obtain ⟨D,oD,route⟩ := ih vm (od.mul om)
    exact ⟨D,oD,route.head ⟨one,vm⟩⟩

/-- A simple support prime cannot be used twice in the entire left side of
the unitary divisor identity. -/
theorem no_square {S : Finset ℕ} {a c q : ℕ} (mem : q∈S)
    (pr : ∀ x∈S, x.Prime ∧ ¬x∣2^a*c) (odd : Odd q) :
    ¬q*q ∣ 2^(a+1)*c*(∏ x∈S,x) := by
  have split := Finset.prod_erase_mul (s:=S) (fun x : ℕ => x) mem
  rw [←split, ←Nat.mul_assoc, Nat.mul_dvd_mul_iff_right (pr _ mem).1.pos]
  intro bad
  rcases (pr _ mem).1.dvd_mul.mp bad with base | rest
  · have h : q∣2*(2^a*c) := by simpa [pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using base
    rcases (pr _ mem).1.dvd_mul.mp h with ht | hh
    · have eq := (Nat.prime_dvd_prime_iff_eq (pr _ mem).1 Nat.prime_two).mp ht
      exact odd.not_two_dvd_nat (eq ▸ dvd_rfl)
    · exact (pr _ mem).2 hh
  · obtain ⟨x,hx,dv⟩ := ((pr _ mem).1.prime.dvd_finsetProd_iff _).mp rest
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact ne ((Nat.prime_dvd_prime_iff_eq (pr _ mem).1 (pr _ hx).1).mp dv).symm

end ForkCofactor

namespace ForkCofactor
open Finset

/-- A Mersenne child above a core-controlled cutoff forces either a second
large seed prime, or a strictly earlier branch with another large child. -/
theorem earlier_source {a c r p t k L : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ x∈S,x.Prime ∧ ¬x∣2^a*c)
    (support : S ⊆ Finset.Icc 3 (∏ q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q)))
    (bal : (∏ q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q)) *
      (∏ q∈S,(1+q))=(2*(2^a*c))*∏ q∈S,q)
    (primeT : t.Prime) (seedT : t∣2^a+1) (core : max 2 c<p)
    (route : Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x<y ∧ x∣1+y) p t)
    (rm : r+1=2^k) (rd : r∣1+p)
    (high : 2*(c*∏ q∈Finset.Icc 1 L,q)+1 < r) :
    (∃ q : ℕ, L<q ∧ q.Prime ∧ q≠t ∧ q∣2^a+1) ∨
    (∃ q x z : ℕ, L<q ∧ q.Prime ∧ x.Prime ∧ z.Prime ∧ q≠x ∧ x<z ∧
      x∣1+z ∧ q∣1+z ∧
      Relation.ReflTransGen (fun i j : ℕ => i.Prime ∧ i<j ∧ i∣1+j) p x ∧
      Relation.ReflTransGen (fun i j : ℕ => i.Prime ∧ i<j ∧ i∣1+j) z t) := by
  classical
  let C := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  have full : (2^a+1)*C*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
    simpa only [C,Nat.add_comm 1,pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bal
  have raw : (2^a+1)*(∏q∈S,(q+1)) ∣ 2^(a+1)*c*(∏q∈S,q) := by
    rw [←full]; exact ⟨C,by ring⟩
  have seedDiv : 2^a+1 ∣ 2^(a+1)*c*(∏q∈S,q) := (dvd_mul_right ..).trans raw
  have shiftDiv {z : ℕ} (mem : z∈S) : 1+z ∣ 2^(a+1)*c*(∏q∈S,q) := by
    rw [Nat.add_comm 1]
    exact ((Finset.dvd_prod_of_mem (fun n : ℕ => n+1) mem).trans (dvd_mul_left ..)).trans raw
  have pin {q : ℕ} (pq : q.Prime) (large : max 2 c < q)
      (feed : q ∣ 2^(a+1)*c*(∏q∈S,q)) : q∈S := by
    apply OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.prime_in_balance (a:=a) hc.pos
      (fun i hi => (pr i hi).1) pq (lt_of_le_of_lt (le_max_left ..) large)
      (lt_of_le_of_lt (le_max_right ..) large)
    simpa only [pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using feed
  have odd {q : ℕ} (mem : q∈S) : Odd q :=
    (pr _ mem).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (support mem)).1; omega)
  have start := pin primeT
    (core.trans_le (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.path_le route)) (seedT.trans seedDiv)
  obtain ⟨d,eqn⟩ := seedT
  have seed : d*t=2^a+1 := (Nat.mul_comm _ _).trans eqn.symm
  have ods : Odd (2^a+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2^j,by rw [pow_succ]; omega⟩
  have od : Odd d := (Nat.odd_mul.mp (seed ▸ ods : Odd (d*t))).1
  obtain ⟨D,oD,walk⟩ := lift_path (fun _ => odd) core (le_max_left ..) start
    (fun pq lg mem dv => pin pq lg (dv.trans (shiftDiv mem))) route od
  have simplePath : Relation.ReflTransGen (fun (v w : ℕ × ℕ) => ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ 2 ≤ w.2 ∧
    v.2+1 = 2^j*(m*w.2) ∧ w.1=v.1*m) (d,t) (D,p) :=
    Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ walk
  obtain ⟨pm,_,src⟩ := path_sources (fun i hi => (pr i hi).1) start walk
  have hk : 0<k := by by_contra! h; simp [show k=0 by omega] at rm; omega
  have re : r=2^k-1 := by omega
  have rD := mersenne_below_path od.pos seed simplePath oD (odd pm) hk
    (show 2^k-1∣p+1 by simpa [←re,Nat.add_comm] using rd)
  obtain ⟨P,T,_,_,outside,den,info⟩ := outside_resources (fun i hi => (pr i hi).1) start seed oD full walk
  have big : ∃ q∈T,L<q := by
    by_contra! small
    have inc : T ⊆ Finset.Icc 1 L := fun q hq => Finset.mem_Icc.mpr
      ⟨(pr q (Finset.mem_sdiff.mp (outside hq)).1).1.pos,small q hq⟩
    have div := den.trans (Nat.mul_dvd_mul_left c (Finset.prod_dvd_prod_of_subset T _ id inc))
    have pos := Nat.mul_pos hc.pos (Finset.prod_pos (s:=Finset.Icc 1 L) (f:=id) fun i hi =>
      (Finset.mem_Icc.mp hi).1)
    have low := Nat.le_of_dvd pos div
    rw [←re] at rD
    change D ≤ c*(∏ q∈Finset.Icc 1 L,q) at low
    omega
  obtain ⟨q,qt,ql⟩ := big
  have qm := (Finset.mem_sdiff.mp (outside qt)).1
  have pq := (pr q qm).1
  have no := no_square qm pr (odd qm)
  rcases src q pq (info q qt).1 with sd | ⟨x,z,xS,zS,lower,upper,xz,dx,dqx⟩
  · refine Or.inl ⟨q,ql,pq,?_,seed ▸ dvd_mul_of_dvd_left sd _⟩
    rintro rfl
    exact no ((seed ▸ (mul_dvd_mul_right sd q) : q*q ∣ 2^a+1).trans seedDiv)
  · refine Or.inr ⟨q,x,z,ql,pq,(pr x xS).1,(pr z zS).1,?_,xz,dx,
      (dvd_mul_right q x).trans dqx,lower,upper⟩
    rintro rfl
    exact no (dqx.trans (shiftDiv zS))

end ForkCofactor

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H2_R1
open scoped Classical
open Finset

/-- Count the marked children for a root accompanied by a different large binary root. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ L K : ℕ, ∀ a : ℕ, 5 ≤ a →
      (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
    let D := max 2 (max c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)))
    let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
    ∀ t ∈ (2^a+1).primeFactors, ((B t).filter (fun (_ : ℕ) => ∃ q : ℕ, L<q ∧ q.Prime ∧ q≠t ∧ q∣2^a+1)).card ≤ K

/-- Count the marked children below a strictly earlier split with a second large child. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ L K : ℕ, ∀ a : ℕ, 5 ≤ a →
      (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
    let D := max 2 (max c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)))
    let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
    ∀ t ∈ (2^a+1).primeFactors, ((B t).filter (fun r => ∃ p q x z : ℕ, p.Prime ∧ r∣1+p ∧ L<q ∧ L<x ∧ q.Prime ∧ x.Prime ∧ z.Prime ∧ q≠x ∧ x<z ∧ x∣1+z ∧ q∣1+z ∧
        Relation.ReflTransGen (fun i j : ℕ => i.Prime ∧ i<j ∧ i∣1+j) p x ∧
        Relation.ReflTransGen (fun i j : ℕ => i.Prime ∧ i<j ∧ i∣1+j) z t)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.H2 := by
  intro roots branches c hc powerful
  obtain ⟨L₁,K₁,one⟩ := roots c hc powerful
  obtain ⟨L₂,K₂,two⟩ := branches c hc powerful
  let L := max L₁ L₂
  let cut := max L (2*(c*∏ q∈Finset.Icc 1 L,q)+1)
  refine ⟨cut+1+K₁+K₂,?_⟩
  intro a ha full D B t ht
  let first (L : ℕ) := ∃ q : ℕ, L<q ∧ q.Prime ∧ q≠t ∧ q∣2^a+1
  let second (L r : ℕ) := ∃ p q x z : ℕ, p.Prime ∧ r∣1+p ∧ L<q ∧ L<x ∧ q.Prime ∧ x.Prime ∧ z.Prime ∧ q≠x ∧ x<z ∧ x∣1+z ∧ q∣1+z ∧
        Relation.ReflTransGen (fun i j : ℕ => i.Prime ∧ i<j ∧ i∣1+j) p x ∧
        Relation.ReflTransGen (fun i j : ℕ => i.Prime ∧ i<j ∧ i∣1+j) z t
  let U := (B t).filter (fun _ => first L₁)
  let V := (B t).filter (second L₂)
  have firstBound : U.card≤K₁ := one a ha full t ht
  have secondBound : V.card≤K₂ := two a ha full t ht
  obtain ⟨S,_,support,pr,bal⟩ := full
  have cover : B t ⊆ (Finset.range (cut+1) ∪ U) ∪ V := by
    intro r hr
    by_cases low : r≤cut
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    obtain ⟨inrange,rp,unit,p,s,pp,sp,rs,sl,rd,sd,route⟩ := Finset.mem_filter.mp hr
    have small : max 2 c < p := by
      have left : 2≤D := le_max_left .. 
      have right : c≤D := (le_max_left ..).trans (le_max_right ..)
      have v := (Finset.mem_Ioc.mp inrange).1
      omega
    have rm : r+1=2^(1+r).factorization 2 := by
      have split := Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
      rw [unit,mul_one] at split
      exact (Nat.add_comm _ _).trans split.symm
    obtain alt := ForkCofactor.earlier_source (a:=a) (c:=c) (L:=L) (by omega) hc pr support bal
      (Nat.prime_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors ht) small route rm rd
      (lt_of_le_of_lt (le_max_right L _) (show cut<r by omega))
    rcases alt with ⟨q,large,pq,ne,dv⟩ | ⟨q,x,z,large,pq,px,pz,ne,xz,dx,dq,lower,upper⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hr,q,(le_max_left ..).trans_lt large,pq,ne,dv⟩))
    · have hx : L₂<x := calc
        L₂ ≤ L := le_max_right .. 
        _ ≤ cut := le_max_left ..
        _ < r := by omega
        _ < p := rs.trans sl
        _ ≤ x := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.path_le lower
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,p,q,x,z,pp,rd,
        (le_max_right ..).trans_lt large,hx,pq,px,pz,ne,xz,dx,dq,lower,upper⟩)
  change (B t).card ≤ _
  have h := Finset.card_le_card cover
  have h1 := Finset.card_union_le (Finset.range (cut+1)) U
  have h2 := Finset.card_union_le (Finset.range (cut+1) ∪ U) V
  rw [Finset.card_range] at h1
  omega

theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro c hc powerful <;> obtain ⟨K,bound⟩ := h c hc powerful <;>
    refine ⟨0,K,?_⟩ <;> intro a ha full D B t ht <;>
    exact (Finset.card_filter_le ..).trans (bound a ha full t ht)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H2_R1
