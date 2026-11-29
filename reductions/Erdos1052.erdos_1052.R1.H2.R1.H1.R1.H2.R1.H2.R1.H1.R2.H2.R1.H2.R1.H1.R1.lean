import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Restricted orders in the tower of powers of four

The 129 prime exponents congruent to 19 modulo 24 in (1200, 10000] are
certified by modular squaring. For larger primes we prove two necessary and
jointly sufficient reductions. Each asks about the bounded one-variable
integer-square test for an Eisenstein norm along the even heights of the tower.

A pigeonhole argument gives primitive norm coordinates at every positive odd
modulus supporting a root of the third cyclotomic polynomial. If a factor repeats,
its valuation is already fixed at its first height. At the first non-squarefree
height its square divides the new quotient. Such a prime is Wieferich to base two.

The parent is due to Mani Sundararajan, and an ancestor's prime-divisor
extraction to Adam Carter. The integer factorization is the classical one
of Aurifeuille and Lucas. The quartic argument uses Euler's criterion and
the quadratic reciprocity law of Gauss and Jacobi. The lattice construction,
the explicit lifting argument, and the finite certificates are provided here.
-/

/- From certified divisors to primitive prime orders in the binary seed. -/

namespace OrderFourTower.PrimeOrders

/-- Of the ten exponent residues only five itself produces minus one
modulo twenty-five, so an odd exponent prime to five contributes one five. -/
theorem no_twenty_five {d : ℕ} (nd : ¬ 5∣d) : ¬25∣4^d+1 := by
  intro bad
  have dz := (ZMod.natCast_eq_zero_iff _ 25).mpr bad
  push_cast at dz
  have period : (4:ZMod 25)^10=1 := by decide
  have cut : (4:ZMod 25)^d=(4:ZMod 25)^(d%10) := by
    conv_lhs => rw [←Nat.mod_add_div d 10,pow_add,pow_mul,period,one_pow,mul_one]
  rw [cut] at dz
  have cover : ∀ i : Fin 10, (4:ZMod 25)^i.val+1=0 → i.val=5 := by decide
  have idx := cover ⟨d%10,Nat.mod_lt _ (by decide)⟩ dz
  change d%10=5 at idx
  omega

/-- Every prime other than five dividing the full binary seed has order
four times a positive power of its prime index. -/
theorem prime_order {q r k : ℕ} (qp : q.Prime) (pr : r.Prime) (r5 : r≠5)
    (seed : r∣2^(2*q^k)+1) : ∃ j : ℕ, 0<j ∧ j≤k ∧ orderOf (2:ZMod r)=4*q^j := by
  have rep : 2^(2*q^k)+1=4^(q^k)+1 := by rw [pow_mul]; rfl
  have full : r∣4^(q^k)+1 := rep ▸ seed
  have r3 : r≠3 := by
    rintro rfl
    have eq : 4^(q^k) ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (q^k)
    change 4^(q^k)%3=1 at eq
    omega
  have r15 : r≠15 := by
    rintro rfl
    exact (by decide : ¬Nat.Prime 15) pr
  have r2 : r≠2 := by
    rintro rfl
    have db : 2∣4^(q^k) := (by decide : 2∣4).trans (dvd_pow_self 4 (pow_ne_zero _ qp.ne_zero))
    omega
  let : Fact r.Prime := ⟨pr⟩
  have order_pow : (2:ZMod r)^(2*q^k) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr (rep ▸ full : r∣2^(2*q^k)+1)
    push_cast at z
    linear_combination z
  have d4 : orderOf (2:ZMod r)∣4*q^k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*q^k=2*q^k*2 by ring,pow_mul,order_pow,neg_one_sq]
  have d2 : ¬orderOf (2:ZMod r)∣2*q^k := by
    intro h
    have neg : (-1:ZMod r)=1 := order_pow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)
    have zr : ((2:ℕ):ZMod r)=0 := by push_cast; linear_combination -neg
    have divides := (ZMod.natCast_eq_zero_iff _ r).mp zr
    exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp divides)
  obtain ⟨u,v,dv4,dvq,uv⟩ := exists_dvd_and_dvd_of_dvd_mul d4
  obtain ⟨j,hj,vj⟩ := (Nat.dvd_prime_pow qp).mp dvq
  have u4 : u=4 := by
    by_contra ne
    have divs : u∈(4:ℕ).divisors := Nat.mem_divisors.mpr ⟨dv4,by decide⟩
    have small : (4:ℕ).divisors={1,2,4} := by decide
    rw [small] at divs
    have u2 : u∣2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at divs
      rcases divs with rfl|rfl|rfl <;> simp_all
    exact d2 (uv ▸ Nat.mul_dvd_mul u2 dvq)
  have exactOrder : orderOf (2:ZMod r)=4*q^j := by rw [uv,u4,vj]
  have posj : 0<j := by
    by_contra! z
    have four : orderOf (2:ZMod r)=4 := by simpa [show j=0 by omega] using exactOrder
    have eq : (2:ZMod r)^4=1 := four ▸ pow_orderOf_eq_one _
    have zz : ((15:ℕ):ZMod r)=0 := by push_cast; linear_combination eq
    have div := (ZMod.natCast_eq_zero_iff _ r).mp zz
    have all : (15:ℕ).divisors={1,3,5,15} := by decide
    have mem : r∈(15:ℕ).divisors := Nat.mem_divisors.mpr ⟨div,by decide⟩
    rw [all] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    have := pr.two_le
    omega
  exact ⟨j,posj,hj,exactOrder⟩

/-- A divisor in the inert residue class supplies an odd prime with exact
order at one of the positive levels through k. The divisor may be composite. -/
theorem divisor_order {q k x : ℕ} (qp : q.Prime) (large : 5<q)
    (rem : x%3=2) (hit : x∣(2^(2*q^k)+1)/5) :
    ∃ j r : ℕ, 0<j ∧ j≤k ∧ r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^j := by
  have op := (qp.odd_of_ne_two (by omega)).pow (n:=k)
  have five : 5∣4^(q^k)+1 := by
    simpa using op.nat_add_dvd_pow_add_pow 4 1
  have rep : 2^(2*q^k)+1=4^(q^k)+1 := by rw [pow_mul]; rfl
  rw [rep] at hit
  obtain ⟨r,pr,rx,rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 x rem
  have rd : r∣(4^(q^k)+1)/5 := rx.trans hit
  have full := rd.trans (Nat.div_dvd_of_dvd five)
  have r5 : r≠5 := by
    rintro rfl
    apply no_twenty_five (d:=q^k) (fun h=>by
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp
        ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)
      omega)
    simpa using (Nat.dvd_div_iff_mul_dvd five).mp rd
  obtain ⟨j,jpos,le,ord⟩ := prime_order qp pr r5 (rep ▸ full)
  exact ⟨j,r,jpos,le,pr,r5,rm,ord⟩

end OrderFourTower.PrimeOrders

namespace OrderFourTower.Cofactors

theorem seed_divides {q : ℕ} (hq : q.Prime) (large : 5<q) (j : ℕ) :
    5 ∣ 2^(2*q^j)+1 := by
  have od := (hq.odd_of_ne_two (by omega : q≠2)).pow (n:=j)
  rw [pow_mul,show 2^2=4 by decide]
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 4 1

theorem cofactor_pos {q : ℕ} (hq : q.Prime) (large : 5<q) (j : ℕ) :
    0<((2^(2*q^j)+1)/5 : ℕ) := by
  exact Nat.div_pos (Nat.le_of_dvd (by positivity) (seed_divides hq large j)) (by decide)

theorem cofactor_odd {q : ℕ} (hq : q.Prime) (large : 5<q) (j : ℕ) :
    ((2^(2*q^j)+1)/5 : ℕ) % 2 = 1 := by
  have h := Nat.div_mul_cancel (seed_divides hq large j)
  have d : 2 ∣ 2^(2*q^j) := dvd_pow_self 2 (by positivity)
  change (2^(2*q^j)+1)/5 % 2=1
  omega

theorem no_three {q : ℕ} (hq : q.Prime) (large : 5<q) (j : ℕ) :
    ¬ 3 ∣ ((2^(2*q^j)+1)/5 : ℕ) := by
  intro d
  have h := d.trans (Nat.div_dvd_of_dvd (seed_divides hq large j))
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at z
  rw [pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow] at z
  exact (by decide : (1:ZMod 3)+1≠0) z

/-- A repeated ordinary factor of a cofactor gives a base-two Wieferich prime.
The exponent modulo the prime square is simultaneously coprime to the prime
and a divisor of the Euler totient of its square. -/
theorem repeated_prime {q r : ℕ} (hq : q.Prime) (large : 5<q) (hr : r.Prime)
    {j : ℕ} (rd : r^2 ∣ ((2^(2*q^j)+1)/5 : ℕ)) :
    r≠2 ∧ r≠q ∧ (2:ZMod (r^2))^(r-1)=1 := by
  let : NeZero (r^2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have whole := rd.trans (Nat.div_dvd_of_dvd (seed_divides hq large j))
  have once : r ∣ 2^(2*q^j)+1 := (dvd_pow_self r (by decide : 2≠0)).trans whole
  have pair : r≠2 := by
    intro h
    rw [h] at once
    have pw : 2 ∣ 2^(2*q^j) := dvd_pow_self _ (by positivity)
    omega
  have other : r≠q := by
    rintro rfl
    let : Fact r.Prime := ⟨hr⟩
    have zero:= (ZMod.natCast_eq_zero_iff _ _).mpr once
    push_cast at zero
    rw [pow_mul,ZMod.pow_card_pow] at zero
    have five : (5:ZMod r)=0 := by convert zero using 1; ring
    have d : r∣5 := (ZMod.natCast_eq_zero_iff 5 r).mp five
    have := Nat.le_of_dvd (by decide : 0<5) d
    omega
  have rtwo : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr pair
  have rq : Nat.Coprime r q := (Nat.coprime_primes hr hq).mpr other
  let b : ZMod (r^2) := 2
  have pw : b^(2*q^j)=-1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr whole
    push_cast at h
    change b^(2*q^j)+1=0 at h
    linear_combination h
  have unitpow : b^(4*q^j)=1 := by
    rw [show 4*q^j=(2*q^j)*2 by ring,pow_mul,pw]; norm_num
  have d1:= orderOf_dvd_of_pow_eq_one unitpow
  have cop : (orderOf b).Coprime r := Nat.Coprime.of_dvd_left d1 (by
    have c := (rtwo.pow_right 2).mul_right (rq.pow_right j)
    simpa using c.symm)
  let u := ZMod.unitOfCoprime 2 (rtwo.symm.pow_right 2)
  have d2 : orderOf b ∣ r*(r-1) := by
    have d := orderOf_dvd_natCard u
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ hr 1,pow_one] at d
    simpa only [←orderOf_units,ZMod.coe_unitOfCoprime,Nat.cast_ofNat,b,u] using d
  exact ⟨pair,other,orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_left d2)⟩

end OrderFourTower.Cofactors

/- Prime valuations are constant from the first occupied height of the normalized tower. -/
namespace OrderFourTower.FirstRepeat
open OrderFourTower.Cofactors

private theorem power_chain {q k h : ℕ} (kh : k≤h) :
    (2^(2*q^k))^(q^(h-k)) = (2:ℕ)^(2*q^h) := by
  rw [←pow_mul,Nat.mul_assoc,←pow_add,Nat.add_sub_of_le kh]

/-- The normalized positive cofactors form a divisibility sequence. -/
theorem cofactor_chain {q k h : ℕ} (qp : q.Prime) (large : 5<q) (kh : k≤h) :
    ((2^(2*q^k)+1)/5 : ℕ) ∣ ((2^(2*q^h)+1)/5 : ℕ) := by
  have odd := (qp.odd_of_ne_two (by omega)).pow (n:=h-k)
  have dvd := odd.nat_add_dvd_pow_add_pow (2^(2*q^k)) 1
  rw [one_pow,power_chain kh] at dvd
  change (2^(2*q^k)+1)/5 ∣ (2^(2*q^h)+1)/5
  rw [Nat.dvd_div_iff_mul_dvd (seed_divides qp large h),Nat.mul_div_cancel' (seed_divides qp large k)]
  exact dvd

/-- Once an ordinary prime occurs in the tower, its full valuation is unchanged at all later heights. -/
theorem frozen {q r k h : ℕ} (qp : q.Prime) (large : 5<q) (rp : r.Prime)
    (r2 : r≠2) (rq : r≠q) (kh : k≤h) (hit : r∣((2^(2*q^k)+1)/5 : ℕ)) :
    padicValNat r (((2^(2*q^h)+1)/5 : ℕ))=padicValNat r (((2^(2*q^k)+1)/5 : ℕ)) := by
  let : Fact r.Prime := ⟨rp⟩
  let x := 2^(2*q^k)
  have basic : r∣x+1 := hit.trans (Nat.div_dvd_of_dvd (seed_divides qp large k))
  have free : ¬r∣x := by
    intro d
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have exponent : ¬r∣q^(h-k) := by
    intro d
    exact rq ((Nat.prime_dvd_prime_iff_eq rp qp).mp (rp.dvd_of_dvd_pow d))
  have lift := padicValNat.pow_add_pow (rp.odd_of_ne_two r2) basic free
    ((qp.odd_of_ne_two (by omega)).pow (n:=h-k))
  rw [one_pow,padicValNat.eq_zero_of_not_dvd exponent,add_zero] at lift
  change padicValNat r ((2^(2*q^k))^(q^(h-k))+1)=padicValNat r (2^(2*q^k)+1) at lift
  rw [power_chain kh] at lift
  change padicValNat r ((2^(2*q^h)+1)/5)=padicValNat r ((2^(2*q^k)+1)/5)
  rw [padicValNat.div_of_dvd (seed_divides qp large h),padicValNat.div_of_dvd (seed_divides qp large k),lift]

private theorem hits_order {q r k : ℕ} (qp : q.Prime) (large : 5<q)
    (rp : r.Prime) (r5 : r≠5) (ord : orderOf (2:ZMod r)=4*q^k) : r∣((2^(2*q^k)+1)/5 : ℕ) := by
  let : Fact r.Prime := ⟨rp⟩
  let x := (2:ZMod r)^(2*q^k)
  have sq : x^2=1 := by
    dsimp only [x]
    rw [←pow_mul,show 2*q^k*2=4*q^k by ring,←ord,pow_orderOf_eq_one]
  have nontrivial : x≠1 := by
    intro v
    have d := orderOf_dvd_of_pow_eq_one v
    change orderOf (2:ZMod r)∣2*q^k at d
    rw [ord] at d
    have p : 0<q^k := pow_pos qp.pos _
    have le := Nat.le_of_dvd (by omega : 0<2*q^k) d
    omega
  have neg := (sq_eq_one_iff.mp sq).resolve_left nontrivial
  have dvd : r∣2^(2*q^k)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change x+1=0
    rw [neg,neg_add_cancel]
  have cop := (Nat.coprime_primes rp (by decide : Nat.Prime 5)).mpr r5
  have product := Nat.div_mul_cancel (seed_divides qp large k)
  exact cop.dvd_of_dvd_mul_right (by rw [product]; exact dvd)

/-- A square occurrence descends to the tower height which gives the exact order. -/
theorem square_at_order {q r k h : ℕ} (qp : q.Prime) (large : 5<q) (rp : r.Prime)
    (r5 : r≠5) (kh : k≤h) (ord : orderOf (2:ZMod r)=4*q^k) (double : r^2∣((2^(2*q^h)+1)/5 : ℕ)) :
    r^2∣((2^(2*q^k)+1)/5 : ℕ) := by
  obtain ⟨r2,rq,_⟩ := repeated_prime qp large rp double
  have eqn := frozen qp large rp r2 rq kh (hits_order qp large rp r5 ord)
  rw [Nat.pow_dvd_iff_le_padicValNat rp.ne_one (cofactor_pos qp large k).ne',←eqn]
  exact (Nat.pow_dvd_iff_le_padicValNat rp.ne_one (cofactor_pos qp large h).ne').mp double

/-- At the first nonsquarefree height the repeated prime is primitive, and its entire
square divides the new quotient. Every earlier normalized cofactor is squarefree. -/
theorem first_repeated {q : ℕ} (qp : q.Prime) (large : 5<q)
    (repeated : ¬∀j : ℕ,Squarefree (((2^(2*q^j)+1)/5 : ℕ))) :
    ∃ h r : ℕ, 0<h ∧ r.Prime ∧ r≠5 ∧ r^2∣((2^(2*q^h)+1)/5 : ℕ) ∧
      orderOf (2:ZMod r)=4*q^h ∧ (∀j<h,Squarefree (((2^(2*q^j)+1)/5 : ℕ))) ∧
      r^2∣(((2^(2*q^h)+1)/5 : ℕ))/(((2^(2*q^(h-1))+1)/5 : ℕ)) := by
  classical
  obtain ex : ∃j, ¬Squarefree (((2^(2*q^j)+1)/5 : ℕ)) := Classical.not_forall.mp repeated
  let h := Nat.find ex
  have previous (i : ℕ) (lt : i<h) : Squarefree (((2^(2*q^i)+1)/5 : ℕ)) := Classical.not_not.mp (Nat.find_min ex lt)
  have hit : ¬Squarefree (((2^(2*q^h)+1)/5 : ℕ)) := Nat.find_spec ex
  rw [Nat.squarefree_iff_prime_squarefree] at hit
  push Not at hit
  obtain ⟨r,rp,dvd⟩ := hit
  have double : r^2∣((2^(2*q^h)+1)/5 : ℕ) := by simpa only [pow_two] using dvd
  have single : r∣((2^(2*q^h)+1)/5 : ℕ) := (dvd_mul_right r r).trans dvd
  obtain ⟨r2,rq,wie⟩ := repeated_prime qp large rp double
  have r5 : r≠5 := by
    rintro rfl
    exact (by decide : ¬(2:ZMod (5^2))^(5-1:ℕ)=1) wie
  have full := single.trans (Nat.div_dvd_of_dvd (seed_divides qp large h))
  obtain ⟨k,kpos,kh,ord⟩ := OrderFourTower.PrimeOrders.prime_order qp rp r5 full
  have zero (i : ℕ) (small : i<h) : ¬ r^2∣((2^(2*q^i)+1)/5 : ℕ) := by
    simpa only [pow_two] using Nat.squarefree_iff_prime_squarefree.mp (previous i small) r rp
  have eq : k=h := by
    by_contra nd
    exact zero k (by omega) (square_at_order qp large rp r5 kh ord double)
  have hp : 0<h := eq ▸ kpos
  have before : ¬r∣((2^(2*q^(h-1))+1)/5 : ℕ) := by
    intro yes
    have val := frozen qp large rp r2 rq (by omega : h-1≤h) yes
    apply zero (h-1) (by omega)
    rw [Nat.pow_dvd_iff_le_padicValNat rp.ne_one (cofactor_pos qp large _).ne',←val]
    exact (Nat.pow_dvd_iff_le_padicValNat rp.ne_one (cofactor_pos qp large _).ne').mp double
  have cop := (rp.coprime_iff_not_dvd.mpr before).pow_left 2
  have chain := cofactor_chain qp large (by omega : h-1≤h)
  have quotient := Nat.div_mul_cancel chain
  have rest : r^2 ∣ ((2^(2*q^h)+1)/5 : ℕ) / ((2^(2*q^(h-1))+1)/5 : ℕ) * ((2^(2*q^(h-1))+1)/5 : ℕ) := by
    rw [quotient]
    exact double
  exact ⟨h,r,hp,rp,r5,double,eq ▸ ord,previous,cop.dvd_of_dvd_mul_right rest⟩

end OrderFourTower.FirstRepeat

/- The primitive prime of odd valuation in the smaller Gaussian factor. -/
namespace OrderFourTower.AurifeuilleanFactors
open Finset

private theorem no_square_five {q : ℕ} (qp : q.Prime) (large : 5<q) : ¬25∣4^q+1 := by
  intro divides
  have fifth : ¬5∣q := by
    intro h
    exact large.ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp h)
  have z : (4:ZMod 25)^q+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (4^q+1) 25).mpr divides
  have reduced : (4:ZMod 25)^q=(4:ZMod 25)^(q%10) := by
    calc (4:ZMod 25)^q = 4^(q%10+10*(q/10)) := by rw [Nat.mod_add_div]
         _ = _ := by rw [pow_add,pow_mul,show (4:ZMod 25)^10=1 by decide,one_pow,mul_one]
  rw [reduced] at z
  have table : ∀i : Fin 10,(4:ZMod 25)^i.val+1=0 → i.val=5 := by decide +kernel
  have := table ⟨q%10,Nat.mod_lt _ (by decide)⟩ z
  change q%10=5 at this
  omega

/-- For a prime exponent q, all prime factors greater than five of the first
cyclotomic layer have exact order 4q. -/
theorem first_order {q r : ℕ} (qp : q.Prime) (rp : r.Prime) (big : 5<r)
    (divides : r∣4^q+1) : orderOf (2:ZMod r)=4*q := by
  let : Fact r.Prime := ⟨rp⟩
  let : Fact (2<r) := ⟨by omega⟩
  have z : (4:ZMod r)^q+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (4^q+1) r).mpr divides
  have minus : (2:ZMod r)^(2*q) = -1 := by
    rw [pow_mul,show (2:ZMod r)^2=4 by ring]
    exact eq_neg_of_add_eq_zero_left z
  have one : (2:ZMod r)^(4*q)=1 := by
    rw [show 4*q=(2*q)*2 by ring,pow_mul,minus]
    norm_num
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := qp.pos; omega) one
  intro t pt dv
  rcases pt.dvd_mul.mp dv with d4|dq
  · have dtwo : t∣2 := pt.dvd_of_dvd_pow (n:=2) (by simpa using d4)
    have eq := (Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp dtwo
    rw [eq,show 4*q/2=2*q by omega,minus]
    exact ZMod.neg_one_ne_one
  · have eq := (Nat.prime_dvd_prime_iff_eq pt qp).mp dq
    rw [eq,Nat.mul_div_cancel _ qp.pos]
    intro h
    have bad : (15:ZMod r)=0 := by linear_combination h
    have dd := (ZMod.natCast_eq_zero_iff 15 r).mp bad
    rw [show (15:ℕ)=3*5 by decide] at dd
    rcases rp.dvd_mul.mp dd with v|v <;> have := Nat.le_of_dvd (by decide) v <;> omega

/-- A product of primes all congruent to one modulo four cannot be five
modulo eight unless a prime congruent to five occurs to an odd exponent. -/
theorem odd_prime_five {N : ℕ} (res : N%8=5)
    (classes : ∀r∈N.primeFactors,r%8=1 ∨ r%8=5) :
    ∃ r∈N.primeFactors,r%8=5 ∧ Odd (N.factorization r) := by
  classical
  by_contra! bad
  have pows (r : ℕ) (hr : r∈N.primeFactors) : r^(N.factorization r) ≡ 1 [MOD 8] := by
    rcases classes r hr with one|five
    · have v : r≡1 [MOD 8] := one
      simpa using v.pow (N.factorization r)
    · have even := Nat.not_odd_iff_even.mp (bad r hr five)
      obtain ⟨a,ea⟩:=even
      have v : r≡5 [MOD 8] := five
      have sq : r^2≡1 [MOD 8] := (v.pow 2).trans (by decide)
      rw [show N.factorization r=2*a by omega,pow_mul]
      simpa using sq.pow a
  have total := Nat.ModEq.prod_one pows
  rw [←Nat.prod_primeFactors_pow_factorization (by omega : N≠0)] at total
  change N%8=1 at total
  omega

/-- The quotient after removing five from the smaller Gaussian factor is
thirteen modulo twenty-four. The other factor is one modulo twenty-four. -/
theorem first_parts {q : ℕ} (qp : q.Prime) (large : 11≤q) (phase : q%8=3) :
    let U:=(2^q+1-2^(q/2+1))/5
    let V:=2^q+1+2^(q/2+1)
    5*U*V=4^q+1 ∧ U%24=13 ∧ V%24=1 ∧ U.Coprime V ∧ ¬5∣U := by
  let t := (q-11)/8
  have eq : q=8*t+11 := by dsimp only [t]; omega
  let h := 4*t+5
  let z := 2^h
  have power : 2^q=2*z^2 := by
    change 2^q=2*(2^h)^2
    rw [←pow_mul,show q=h*2+1 by dsimp only [h];omega,pow_succ,mul_comm]
  have shift : 2^(q/2+1)=2*z := by
    change 2^(q/2+1)=2*2^h
    rw [show q/2=h by dsimp only [h];omega,pow_succ,mul_comm]
  let A:=2^q+1-2^(q/2+1)
  let V:=2^q+1+2^(q/2+1)
  have zp : 0<z := pow_pos (by decide) _
  have le : 2*z≤2*z^2+1 := by nlinarith [Nat.mul_le_mul_left z (show 1≤z by omega)]
  have ae : A+2*z=2*z^2+1 := by
    dsimp only [A];rw [power,shift,Nat.sub_add_cancel le]
  have ve : V=2*z^2+1+2*z := by dsimp only [V];rw [power,shift]
  have factors : A*V=4^q+1 := by
    have pp : 4^q=(2^q)^2 := by rw [←pow_mul,show 4=2^2 by decide,←pow_mul];congr 1;ring
    rw [pp,power,ve]
    nlinarith only [congrArg (fun u:ℕ=>u*(2*z^2+1+2*z)) ae]
  have modpow (k : ℕ) : 2^(4*k+5) ≡ 32 [MOD 120] := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4*(k+1)+5=(4*k+5)+4 by omega,pow_add]
      exact (ih.mul_right (2^4)).trans (by decide)
  have modz : z≡32 [MOD 120] := modpow t
  have modv : V≡73 [MOD 120] := by
    rw [ve]
    exact (((((modz.pow 2).mul_left 2).add_right 1).add (modz.mul_left 2))).trans (by decide)
  have moda : A%120=65 := by
    have v := congrArg (·%120) ae
    rw [Nat.add_mod] at v
    have left : 2*z≡64 [MOD 120] := modz.mul_left 2
    have right : 2*z^2+1 ≡ 9 [MOD 120] := (((modz.pow 2).mul_left 2).add_right 1).trans (by decide)
    change (2*z)%120=64 at left
    change (2*z^2+1)%120=9 at right
    omega
  change V%120=73 at modv
  let U := A/5
  have au : 5*U=A := by dsimp only [U];omega
  have f : 5*U*V=4^q+1 := au ▸ factors
  have no5 : ¬5∣U := by
    intro dvd
    apply no_square_five qp (by omega)
    rw [←f,show (25:ℕ)=5*5 by decide]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 5 dvd) _
  have cop : U.Coprime V := by
    apply Nat.coprime_of_dvd
    intro r rp ru rv
    have ra : r∣A := au ▸ dvd_mul_of_dvd_right ru 5
    have delta : A+4*z=V := by omega
    have dr : r∣4*z := (Nat.dvd_add_iff_right ra).mpr (delta ▸ rv)
    have pow : 4*z=2^(h+2) := by
      calc 4*z = (2:ℕ)^h * 2^2 := Nat.mul_comm _ _
           _ = _ := (pow_add _ _ _).symm
    have dtwo := rp.dvd_of_dvd_pow (pow ▸ dr)
    have eq2 := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dtwo
    have even : 2∣V := eq2 ▸ rv
    omega
  have ures : U%24=13 := by omega
  exact ⟨f,ures,by omega,cop,no5⟩

/-- The smaller constituent has a primitive prime of residue five modulo
eight and odd valuation. If it fails the target, it equals 12q times an odd
integer, plus one. -/
theorem first_five {q : ℕ} (qp : q.Prime) (large : 11≤q) (phase : q%8=3) (q3 : q%3=1) :
    let U:=(2^q+1-2^(q/2+1))/5
    ∃r∈U.primeFactors, r.Prime ∧ r≠5 ∧ r%8=5 ∧ Odd (U.factorization r) ∧
      orderOf (2:ZMod r)=4*q ∧ (r%3=2 ∨ ∃ t : ℕ, Odd t ∧ r=12*q*t+1) := by
  classical
  let U:=(2^q+1-2^(q/2+1))/5
  let V:=2^q+1+2^(q/2+1)
  obtain ⟨prodEq,u24,_,_,no5⟩ := first_parts qp large phase
  change 5*U*V=4^q+1 at prodEq
  change U%24=13 at u24
  change ¬5∣U at no5
  have divides (r : ℕ) (rr : r∣U) : r∣4^q+1 := prodEq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right rr _) _
  have classes (r : ℕ) (hr : r∈U.primeFactors) : r%8=1 ∨ r%8=5 := by
    obtain ⟨rp,du,_⟩ := Nat.mem_primeFactors.mp hr
    have odd : r≠2 := by rintro rfl;omega
    let : Fact r.Prime := ⟨rp⟩
    have zero : (4:ZMod r)^q+1=0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (4^q+1) r).mpr (divides r du)
    have sq : ((2:ZMod r)^q)^2 = -1 := by
      rw [←pow_mul,Nat.mul_comm q 2,pow_mul,show (2:ZMod r)^2=4 by ring]
      exact eq_neg_of_add_eq_zero_left zero
    have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
    have eo := Nat.odd_iff.mp (rp.odd_of_ne_two odd)
    omega
  obtain ⟨r,ru,r8,ex⟩ := odd_prime_five (N:=U) (by omega) classes
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp ru
  have r5 : r≠5 := fun e=>no5 (e ▸ rd)
  have greater : 5<r := by omega
  have ord := first_order qp rp greater (divides r rd)
  refine ⟨r,ru,rp,r5,r8,ex,ord,?_⟩
  by_cases yes : r%3=2
  · exact Or.inl yes
  right
  have rn : (2:ZMod r)≠0 := by
    intro zero
    have dvd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using zero)
    exact greater.not_ge ((Nat.le_of_dvd (by decide) dvd).trans (by decide))
  let : Fact r.Prime := ⟨rp⟩
  have od := ZMod.orderOf_dvd_card_sub_one rn
  rw [ord] at od
  obtain ⟨v,hv⟩ := od
  have not3 : ¬3∣r := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp d
    omega
  have eq : r=4*q*v+1 := by omega
  have vmod : v%6=3 := by
    have f3 : r≡4*1*v+1 [MOD 3] := eq ▸ ((((show q≡1 [MOD 3] from q3).mul_left 4).mul_right v).add_right 1)
    have f8 : r≡4*3*v+1 [MOD 8] := eq ▸ ((((show q≡3 [MOD 8] from phase).mul_left 4).mul_right v).add_right 1)
    change r%3=(4*1*v+1)%3 at f3
    change r%8=(4*3*v+1)%8 at f8
    omega
  refine ⟨v/3,Nat.odd_iff.mpr (by omega),?_⟩
  have vd : v=3*(v/3) := by omega
  calc r=4*q*v+1 := eq
       _=12*q*(v/3)+1 := by
         conv_lhs => rw [vd]
         ring

end OrderFourTower.AurifeuilleanFactors

/- A quartic obstruction to primitive orders for shifted squares. -/

namespace OrderFourTower.QuarticCharacter

/-- At a prime of the form 16s²+1 with s odd, two has quartic character −1. -/
theorem quartic_square {r s : ℕ} (hr : r.Prime) (hs : Odd s) (form : r=16*s^2+1) :
    (2:ZMod r)^(4*s^2)=-1 := by
  let : Fact r.Prime := ⟨hr⟩
  let b := 4*s+1
  have hr4 : r%4=1 := by omega
  have hb8 : b%8=5 := by obtain ⟨t,ht⟩ := hs; dsimp [b]; omega
  have bo : Odd b := Nat.odd_iff.mpr (by omega)
  have congr : (r:ℤ) ≡ 2 [ZMOD (b:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1-4*(s:ℤ),?_⟩
    dsimp [b]; rw [form]; push_cast; ring
  have minus : legendreSym r (b:ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.quadratic_reciprocity_one_mod_four' bo hr4,
      jacobiSym.mod_left' congr,jacobiSym.at_two bo,ZMod.χ₈_nat_mod_eight,hb8]
    decide
  have euler := legendreSym.eq_pow r (b:ℤ)
  rw [minus,show r/2=8*s^2 by omega] at euler
  have power : (b:ZMod r)^(8*s^2)=-1 := by simpa using euler.symm
  let i : ZMod r := 4*(s:ZMod r)
  have imod : i^2+1=0 := by
    calc i^2+1 = ((16*s^2+1:ℕ):ZMod r) := by dsimp [i]; push_cast; ring
         _ = 0 := by rw [←form,ZMod.natCast_self]
  have fourth : i^4=1 := by
    have sq : i^2=-1 := by linear_combination imod
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]; norm_num
  have bi : (b:ZMod r)^2=2*i := by
    have rep : (b:ZMod r)=i+1 := by dsimp [b,i]; push_cast; rfl
    rw [rep]; linear_combination imod
  calc
    (2:ZMod r)^(4*s^2) = (2:ZMod r)^(4*s^2)*i^(4*s^2) := by rw [pow_mul i,fourth,one_pow,mul_one]
    _ = (2*i)^(4*s^2) := (mul_pow ..).symm
    _ = (b:ZMod r)^(8*s^2) := by rw [←bi,←pow_mul,show 2*(4*s^2)=8*s^2 by ring]
    _ = -1 := power

/-- In particular no such prime supports an order with 2-part four. -/
theorem order_exclusion {r s u : ℕ} (hr : r.Prime) (hs : Odd s) (hu : Odd u)
    (form : r=16*s^2+1) : orderOf (2:ZMod r) ≠ 4*u := by
  intro order
  have neg := quartic_square hr hs form
  have huge : 2<r := by
    obtain ⟨k,hk⟩ := hs
    have spos : 0<s := by omega
    have sp : 0<s^2 := pow_pos spos 2
    omega
  let : Fact (2<r) := ⟨huge⟩
  have power : (2:ZMod r)^(8*s^2)=1 := by
    rw [show 8*s^2=4*s^2*2 by ring,pow_mul,neg]; norm_num
  have d := orderOf_dvd_of_pow_eq_one power
  rw [order,show 8*s^2=4*(2*s^2) by ring] at d
  have du := (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp d
  have ds : u∣s^2 := (Nat.coprime_two_right.mpr hu).dvd_of_dvd_mul_left du
  have short : orderOf (2:ZMod r)∣4*s^2 := order ▸ Nat.mul_dvd_mul_left _ ds
  exact (ZMod.neg_one_ne_one (n:=r)) (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp short))

/-- At an even height j=2k a multiplier 4u² with u odd is excluded. -/
theorem even_height {r q u k : ℕ} (hr : r.Prime) (hu : Odd u) (hq : Odd q)
    (form : r=4*(4*u^2)*q^(2*k)+1) : orderOf (2:ZMod r) ≠ 4*q^(2*k) := by
  apply order_exclusion hr (hu.mul (hq.pow (n:=k))) (hq.pow (n:=2*k))
  rw [form,show 2*k=k*2 by omega,pow_mul]
  ring

end OrderFourTower.QuarticCharacter

namespace OrderFourTower.CubicRoots

private theorem prime_root {p : ℕ} (hp : p.Prime) (h : p%3=1) :
    ∃ x : ℤ, (p:ℤ) ∣ x^2+x+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have di : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 di
  have cubic : (v:ZMod p)^3=1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val (orderOf_eq_prime_iff.mp hv).1
  have ne : (v:ZMod p)≠1 := by
    intro e
    exact (orderOf_eq_prime_iff.mp hv).2 (Units.ext e)
  have product : ((v:ZMod p)-1)*((v:ZMod p)^2+v+1)=0 := by linear_combination cubic
  have poly := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr ne)
  refine ⟨((v:ZMod p).val:ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  simpa only [ZMod.natCast_zmod_val] using poly

/-- An explicit cubic-root lift in which the derivative inverse is computed symbolically. -/
private theorem lift_prime {p : ℕ} (hp : p.Prime) (h : p%3=1) (e : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(e+1) ∣ x^2+x+1 := by
  induction e with
  | zero => simpa using prime_root hp h
  | succ e ih =>
    obtain ⟨x,c,xc⟩ := ih
    let z : ℤ := x^2+x+1
    let t : ℤ := -(p/3:ℕ)
    have co : 1-3*t=(p:ℤ) := by dsimp [t]; omega
    let y := x+(2*x+1)*z*t
    have factor : y^2+y+1 = z*((1-3*t)+z*(4*t+(2*x+1)^2*t^2)) := by dsimp [y,z]; ring
    refine ⟨y,c*(1+(p:ℤ)^e*c*(4*t+(2*x+1)^2*t^2)),?_⟩
    change z=(p:ℤ)^(e+1)*c at xc
    rw [factor,co,xc]
    ring

theorem split_modulus {n : ℕ} (hn : n≠0) (all : ∀ p : ℕ, p.Prime → p∣n → p%3=1) :
    (∃ z : ZMod n, z^2+z+1=0) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,Subsingleton.elim _ _⟩
  | prime_pow p e hp he =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨x,hx⟩ := lift_prime hp (all p hp (dvd_pow_self p (by omega))) j
    refine ⟨(x:ZMod (p^(j+1))),?_⟩
    have ev := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+x+1) (p^(j+1))).mpr (by exact_mod_cast hx)
    push_cast at ev
    exact ev
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u,hu⟩ := ia (by omega) (fun p pp pd => all p pp (pd.trans (dvd_mul_right a b)))
    obtain ⟨v,hv⟩ := ib (by omega) (fun p pp pd => all p pp (pd.trans (dvd_mul_left b a)))
    let E := ZMod.chineseRemainder cop
    refine ⟨E.symm (u,v),E.injective ?_⟩
    simp only [map_add,map_one,map_pow,map_zero,RingEquiv.apply_symm_apply]
    exact Prod.ext hu hv

theorem nat_root_of_split {n : ℕ} (hn : n≠0) (all : ∀ p : ℕ, p.Prime → p∣n → p%3=1) :
    ∃ a : ℕ, n∣a^2+a+1 := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨a,ha⟩ := split_modulus hn all
  refine ⟨a.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  simpa only [ZMod.natCast_zmod_val] using ha

end OrderFourTower.CubicRoots

/- A root of the cubic cyclotomic polynomial gives a primitive Eisenstein norm.
The rectangle is chosen to have more points than residue classes while keeping
all nonzero norm differences below three times the modulus. -/

namespace OrderFourTower.EisensteinLattice

private theorem rectangle (n : ℕ) (hn : 0<n) :
    let s := n.sqrt
    let t := n/(s+1)
    n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n := by
  dsimp
  let s := n.sqrt
  let t := n/(s+1)
  change n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n
  have hpos : 0<s+1 := by omega
  have division := Nat.mod_add_div n (s+1)
  have rem := Nat.mod_lt n hpos
  have dub : (s+1)*t≤n := Nat.mul_div_le _ _
  have upper : n<(s+1)^2 := Nat.lt_succ_sqrt' n
  have ts : t ≤ s := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (s+1) h
    nlinarith
  have lower : s^2 ≤ n := Nat.sqrt_le' n
  have cross : s*t<n := by
    by_cases tz : t=0
    · simp [tz,hn]
    · nlinarith
  have tsq : t^2 ≤ s^2 := Nat.pow_le_pow_left ts 2
  constructor
  · change n < (s+1)*(n/(s+1)+1)
    nlinarith
  · omega

private theorem short_vector {n a : ℕ} (hn : 0<n) :
    ∃ u v k : ℤ, (u≠0 ∨ v≠0) ∧ u=(a:ℤ)*v+(n:ℤ)*k ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) < 3*(n:ℤ) := by
  let s := n.sqrt
  let t := n/(s+1)
  let : NeZero n := ⟨hn.ne'⟩
  let f (b : Fin (s+1) × Fin (t+1)) : ZMod n := (b.1.val:ZMod n)-(a:ZMod n)*b.2.val
  have sizes := rectangle n hn
  change n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n at sizes
  obtain ⟨b,c,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using sizes.1)
  let u : ℤ := (b.1.val:ℤ)-c.1.val
  let v : ℤ := (b.2.val:ℤ)-c.2.val
  have notzero : u≠0 ∨ v≠0 := by
    by_contra! both
    apply ne
    apply Prod.ext
    · apply Fin.ext
      dsimp [u] at both
      omega
    · apply Fin.ext
      dsimp [v] at both
      omega
  have dd : (n:ℤ) ∣ u-(a:ℤ)*v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [u,v]
    push_cast
    change (b.1.val:ZMod n)-a*b.2.val=c.1.val-a*c.2.val at same
    linear_combination same
  obtain ⟨k,hk⟩ := dd
  refine ⟨u,v,k,notzero,by linarith,?_⟩
  have b1 := b.1.isLt
  have c1 := c.1.isLt
  have b2 := b.2.isLt
  have c2 := c.2.isLt
  have hu : |u|≤(s:ℤ) := by rw [abs_le]; dsimp [u]; omega
  have hv : |v|≤(t:ℤ) := by rw [abs_le]; dsimp [v]; omega
  have hsq1 := mul_self_le_mul_self (abs_nonneg u) hu
  have hsq2 := mul_self_le_mul_self (abs_nonneg v) hv
  have hmix := mul_le_mul hu hv (abs_nonneg v) (Nat.cast_nonneg s)
  rw [←abs_mul,abs_mul_self] at hsq1 hsq2
  rw [←abs_mul] at hmix
  have uv := (le_abs_self (u*v)).trans hmix
  have lim : (s:ℤ)^2+(s:ℤ)*t+(t:ℤ)^2<3*(n:ℤ) := by exact_mod_cast sizes.2
  try dsimp only
  nlinarith

private theorem cannot_twice_odd {n : ℕ} (hn : n%2=1) (u v : ℤ) :
    ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) ≠ 2*(n:ℤ) := by
  intro he
  have hm := congrArg (fun z : ℤ => (z:ZMod 4)) he
  try dsimp only at hm
  push_cast at hm
  have nmod : (2:ZMod 4)*(n:ZMod 4)=2 := by
    have nn : n = 2*(n/2)+1 := by omega
    nth_rw 1 [nn]
    push_cast
    ring_nf
    rw [show (4:ZMod 4)=0 by decide,mul_zero,add_zero]
  rw [nmod] at hm
  have impossible : ∀ x y : ZMod 4, x^2+x*y+y^2≠2 := by decide
  exact impossible _ _ hm

/-- Every cubic root modulo a positive odd modulus produces a primitive
representation of that modulus by the Eisenstein norm, including prime powers. -/
theorem primitive_norm {n a : ℕ} (hn : 0<n) (odd : n%2=1) (root : n ∣ a^2+a+1) :
    ∃ u v : ℤ, IsCoprime u v ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by
  obtain ⟨u,v,k,nz,uv,upper⟩ := short_vector (a:=a) hn
  obtain ⟨c,hc⟩ := root
  have ac : (a:ℤ)^2+a+1=(n:ℤ)*c := by exact_mod_cast hc
  let b : ℤ := (c:ℤ)*v^2+(2*(a:ℤ)+1)*k*v+(n:ℤ)*k^2
  have eqn : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)*b := by
    rw [uv]
    dsimp [b]
    linear_combination v^2*ac
  have positive : 0<((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) := by
    try dsimp only
    rcases nz with h | h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+v),sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+v),sq_nonneg u]
  have npositive : (0:ℤ)<n := by exact_mod_cast hn
  have bp : 0<b := pos_of_mul_pos_right (eqn ▸ positive) npositive.le
  have bs : b<3 := by
    rw [eqn,mul_comm (3:ℤ)] at upper
    exact (mul_lt_mul_iff_right₀ npositive).mp upper
  have bt : b≠2 := by
    intro h
    exact cannot_twice_odd odd u v (by rw [eqn,h,mul_comm])
  have b1 : b=1 := by omega
  have val : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by rw [eqn,b1,mul_one]
  refine ⟨u,v,?_,val⟩
  refine ⟨u*k^2, (c:ℤ)*v+(2*(a:ℤ)+1)*k+(u+v)*k^2,?_⟩
  dsimp [b] at b1
  rw [←val] at b1
  try dsimp only at b1
  linear_combination b1

end OrderFourTower.EisensteinLattice

/- Inert prime divisors obstruct primitive and squarefree Eisenstein norms. -/

namespace OrderFourTower.InertDivisors

theorem divides_coordinates {p : ℕ} (prime : p.Prime) (inert : p%3=2) {u v : ℤ}
    (dvd : (p:ℤ) ∣ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)) : (p:ℤ)∣u ∧ (p:ℤ)∣v := by
  let : Fact p.Prime := ⟨prime⟩
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dvd
  try dsimp only at zero
  push_cast at zero
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases vz : (v:ZMod p)=0
  · exact ⟨by simpa [vz] using zero,vz⟩
  exfalso
  have cubes : (u:ZMod p)^3=(v:ZMod p)^3 := by
    linear_combination ((u:ZMod p)-(v:ZMod p))*zero
  let w : ZMod p := (u:ZMod p)/(v:ZMod p)
  have cube : w^3=1 := by dsimp [w]; rw [div_pow,cubes,div_self (pow_ne_zero _ vz)]
  have wn : w ≠ 0 := by intro h; simp [h] at cube
  have fermat := ZMod.pow_card_sub_one_eq_one wn
  rw [show p-1=3*(p/3)+1 by omega,pow_succ,pow_mul,cube,one_pow,one_mul] at fermat
  have same : (u:ZMod p)=(v:ZMod p) := (div_eq_one_iff_eq vz).mp fermat
  rw [same] at zero
  have mult : (3:ZMod p)*(v:ZMod p)^2=0 := by linear_combination zero
  have nz3 : (3:ZMod p)≠0 := by
    intro h
    have d : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp d
    omega
  exact (mul_ne_zero nz3 (pow_ne_zero _ vz)) mult

theorem no_primitive {n p : ℕ} (prime : p.Prime) (inert : p%3=2) (dvd : p∣n) :
    ¬ ∃u v : ℤ, IsCoprime u v ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by
  rintro ⟨u,v,co,eqn⟩
  have hit : (p:ℤ)∣((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) := eqn ▸ (Int.natCast_dvd_natCast.mpr dvd)
  obtain ⟨a,b⟩ := divides_coordinates prime inert hit
  obtain ⟨x,y,bez⟩ := co
  have one : (p:ℤ)∣1 := bez ▸ dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  have dp : p∣1 := Int.natCast_dvd_natCast.mp (by simpa using one)
  exact prime.not_dvd_one dp

theorem square_divides {n p : ℕ} (prime : p.Prime) (inert : p%3=2) (dvd : p∣n)
    {u v : ℤ} (repr : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) : p^2∣n := by
  have hit : (p:ℤ)∣((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) := repr ▸ Int.natCast_dvd_natCast.mpr dvd
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := divides_coordinates prime inert hit
  apply Int.natCast_dvd_natCast.mp
  refine ⟨((a:ℤ)^2+(a:ℤ)*(b:ℤ)+(b:ℤ)^2),?_⟩
  rw [←repr,ha,hb]; push_cast; ring

theorem no_squarefree_norm {n p : ℕ} (prime : p.Prime) (inert : p%3=2)
    (dvd : p∣n) (sq : Squarefree n) : ¬ ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by
  rintro ⟨u,v,rep⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp sq p prime)
    (by simpa only [pow_two] using square_divides prime inert dvd rep)

end OrderFourTower.InertDivisors

/- The complete local characterization of ordinary Eisenstein norm representations. -/

namespace OrderFourTower.NormValuations

theorem even_multiplicity {n p : ℕ} (prime : p.Prime) (inert : p%3=2)
    (repr : ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) : Even (n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases nz : n=0
    · simp [nz]
    by_cases dvd : p∣n
    · obtain ⟨u,v,eqn⟩ := repr
      have hit : (p:ℤ)∣((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) := eqn ▸ Int.natCast_dvd_natCast.mpr dvd
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := OrderFourTower.InertDivisors.divides_coordinates prime inert hit
      let m := n/(p^2)
      have nm : p^2*m=n := Nat.mul_div_cancel' (OrderFourTower.InertDivisors.square_divides prime inert dvd eqn)
      have positive : (0:ℤ)<p := by exact_mod_cast prime.pos
      have reduced : ((a:ℤ)^2+(a:ℤ)*(b:ℤ)+(b:ℤ)^2)=(m:ℤ) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 positive.ne')
        have eqn' : (p:ℤ)^2*m=n := by exact_mod_cast nm
        rw [eqn',←eqn,ha,hb]
        ring
      have lower : m<n := Nat.div_lt_self (Nat.pos_of_ne_zero nz) (one_lt_pow' prime.one_lt (by decide))
      have sm := ih m lower ⟨a,b,reduced⟩
      have mn : m≠0 := by rintro zero; simp [zero] at nm; omega
      have sum : n.factorization p = 2 + m.factorization p := by
        nth_rw 1 [←nm]
        rw [Nat.factorization_mul (pow_ne_zero 2 prime.ne_zero) mn,Finsupp.add_apply,
          Nat.factorization_pow_self prime]
      rw [sum]
      exact (by decide : Even 2).add sm
    · simp [Nat.factorization_eq_zero_of_not_dvd dvd]

private theorem multiply {n m : ℕ} (a : ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ))
    (b : ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(m:ℤ)) :
    ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=((n*m:ℕ):ℤ) := by
  obtain ⟨x,y,h⟩ := a
  obtain ⟨u,v,k⟩ := b
  refine ⟨x*u-y*v,x*v+y*u+y*v,?_⟩
  rw [Nat.cast_mul,←h,←k]; ring

private theorem power {n : ℕ} (h : ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) (e : ℕ) :
    ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=((n^e:ℕ):ℤ) := by
  induction e with
  | zero => exact ⟨1,0,by norm_num⟩
  | succ e ih => simpa only [pow_succ] using multiply ih h

/-- A natural number is an ordinary Eisenstein norm precisely when every inert
prime occurs to even order. The statement also includes zero and the prime three. -/
theorem norm_iff_even (n : ℕ) :
    (∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) ↔ ∀p : ℕ,p.Prime → p%3=2 → Even (n.factorization p) := by
  constructor
  · exact fun rep p hp inert=>even_multiplicity hp inert rep
  intro all
  by_cases nz : n=0
  · exact ⟨0,0,by simp [nz]⟩
  have atPrime (p : ℕ) (mem : p∈n.primeFactors) :
      ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=((p^n.factorization p:ℕ):ℤ) := by
    have hp := Nat.prime_of_mem_primeFactors mem
    rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h3|h3|h3
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h3)
      apply power
      exact ⟨1,1,by rw [←eq];norm_num⟩
    · obtain ⟨a,root⟩ := OrderFourTower.CubicRoots.nat_root_of_split hp.ne_zero (fun q hq dvd=>by
        rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp dvd]; exact h3)
      have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      obtain ⟨u,v,_,h⟩ := OrderFourTower.EisensteinLattice.primitive_norm hp.pos odd root
      exact power ⟨u,v,h⟩ _
    · obtain ⟨e,eq⟩ := all p hp h3
      refine ⟨(p:ℤ)^e,0,?_⟩
      rw [eq,pow_add]; push_cast; ring
  have total (S : Finset ℕ) (sub : S⊆n.primeFactors) :
      ∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=((∏p∈S,p^n.factorization p:ℕ):ℤ) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,0,by norm_num⟩
    | @insert p S fresh ih =>
      rw [Finset.prod_insert fresh]
      exact multiply (atPrime p (sub (Finset.mem_insert_self _ _)))
        (ih (fun q hq=>sub (Finset.mem_insert_of_mem hq)))
  obtain ⟨u,v,val⟩ := total n.primeFactors (fun _ h=>h)
  exact ⟨u,v,val.trans (congrArg (fun z:ℕ=>(z:ℤ)) (Nat.prod_primeFactors_pow_factorization nz).symm)⟩

end OrderFourTower.NormValuations

/- A bounded one-coordinate square test for ordinary and primitive Eisenstein norms. -/

namespace OrderFourTower.Conic

private theorem arrange (u v : ℤ) :
    ∃ a b : ℕ, a≤b ∧ ((a:ℤ)^2+(a:ℤ)*(b:ℤ)+(b:ℤ)^2)=((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) ∧
      (IsCoprime u v → a.Coprime b) := by
  have finish (x y : ℤ) (hx : 0≤x) (hy : 0≤y)
      (value : ((x:ℤ)^2+(x:ℤ)*(y:ℤ)+(y:ℤ)^2)=((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2))
      (cop : IsCoprime u v → IsCoprime x y) :
      ∃a b : ℕ, a≤b ∧ ((a:ℤ)^2+(a:ℤ)*(b:ℤ)+(b:ℤ)^2)=((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) ∧ (IsCoprime u v → a.Coprime b) := by
    lift x to ℕ using hx
    lift y to ℕ using hy
    by_cases order : x≤y
    · exact ⟨x,y,order,value,fun h=>(cop h).natCoprime⟩
    · refine ⟨y,x,by omega,?_,fun h=>(cop h).symm.natCoprime⟩
      rw [←value]; ring
  have positive (x y : ℤ) (hx : 0≤x) (value : ((x:ℤ)^2+(x:ℤ)*(y:ℤ)+(y:ℤ)^2)=((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2))
      (cop : IsCoprime u v → IsCoprime x y) :
      ∃a b : ℕ, a≤b ∧ ((a:ℤ)^2+(a:ℤ)*(b:ℤ)+(b:ℤ)^2)=((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) ∧ (IsCoprime u v → a.Coprime b) := by
    by_cases hy : 0≤y
    · exact finish x y hx hy value cop
    by_cases sum : 0≤x+y
    · apply finish (-y) (x+y) (by omega) sum
      · rw [←value]; ring
      · intro h
        simpa only [mul_one] using ((cop h).symm.add_mul_left_right (1:ℤ)).neg_left
    · apply finish x (-(y+x)) hx (by omega)
      · rw [←value]; ring
      · intro h
        simpa only [mul_one] using ((cop h).add_mul_left_right (1:ℤ)).neg_right
  by_cases hu : 0≤u
  · exact positive u v hu rfl id
  · apply positive (-u) (-v) (by omega)
    · ring
    · exact fun h=>h.neg_left.neg_right

private theorem square_mod_two (x : ℕ) : (x^2)%2=x%2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]

theorem test (n : ℕ) (P : Prop) :
    (∃u v : ℤ, (P→IsCoprime u v) ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) ↔
      ∃a≤(n/3).sqrt, let y := (4*n-3*a^2).sqrt
                     y^2=4*n-3*a^2 ∧ (P→a.Coprime ((y-a)/2)) := by
  constructor
  · rintro ⟨u,v,co,e⟩
    obtain ⟨a,b,ab,value,cop⟩ := arrange u v
    have aeq := value.trans e
    try dsimp only at aeq
    have rep : a^2+a*b+b^2=n := by exact_mod_cast aeq
    have low : a≤(n/3).sqrt := by
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
      nlinarith [Nat.mul_le_mul_left a ab,Nat.pow_le_pow_left ab 2]
    have ident : (2*b+a)^2+3*a^2=4*n := by rw [←rep]; ring
    have disc : 4*n-3*a^2=(2*b+a)^2 := by omega
    have rt : (4*n-3*a^2).sqrt=2*b+a := by rw [disc];simp
    refine ⟨a,low,?_⟩
    dsimp only
    rw [rt,show (2*b+a-a)/2=b by omega]
    exact ⟨disc.symm,fun hp => cop (co hp)⟩
  · rintro ⟨a,lo,h⟩
    let y := (4*n-3*a^2).sqrt
    change y^2=4*n-3*a^2 ∧ (P → a.Coprime ((y-a)/2)) at h
    obtain ⟨sq,co⟩ := h
    have ab := (Nat.le_div_iff_mul_le (by decide : 0<3)).mp (Nat.le_sqrt.mp lo)
    have low : 3*a^2≤n := by nlinarith
    have all : y^2+3*a^2=4*n := by omega
    have ay : a≤y := by
      by_contra! lt
      have lt2 := Nat.pow_lt_pow_left lt (by decide : 2≠0)
      omega
    have parity : y%2=a%2 := by
      have ap := square_mod_two a
      have yp := square_mod_two y
      omega
    let b := (y-a)/2
    have sum : y=2*b+a := by dsimp [b];omega
    have value : a^2+a*b+b^2=n := by rw [sum] at all; nlinarith only [all]
    refine ⟨a,b,fun hp=>(co hp).isCoprime,?_⟩
    try dsimp only
    exact_mod_cast value

theorem norm_iff (n : ℕ) :
    (∃u v : ℤ, ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) ↔
      ∃a≤(n/3).sqrt, (4*n-3*a^2).sqrt^2=4*n-3*a^2 := by
  simpa only [IsEmpty.forall_iff,isEmpty_Prop,true_and,and_true] using test n False

theorem primitive_iff (n : ℕ) :
    (∃u v : ℤ, IsCoprime u v ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)) ↔
      ∃a≤(n/3).sqrt, let y := (4*n-3*a^2).sqrt
                     y^2=4*n-3*a^2 ∧ a.Coprime ((y-a)/2) := by
  simpa using test n True

end OrderFourTower.Conic

/- Primitive representations, exact order witnesses, and the two arithmetic cases. -/

namespace OrderFourTower.OrderWitness

open OrderFourTower.Cofactors

/-- At height one the smaller Aurifeuillean factor has, beyond its single five,
an odd-multiplicity prime of this restricted form whenever the target fails. -/
theorem from_integer_divisor {q j x : ℕ} (qp : q.Prime) (large : 5<q)
    (inert : x%3=2) (divides : x∣((2^(2*q^j)+1)/5 : ℕ)) : (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k) := by
  obtain ⟨k,r,_,_,rp,r5,rm,ord⟩ := OrderFourTower.PrimeOrders.divisor_order qp large inert divides
  exact ⟨k,r,rp,r5,rm,ord⟩

theorem first_from_failure {q : ℕ} (qp : q.Prime) (size : 11≤q) (q8 : q%8=3) (q3 : q%3=1)
    (absent : ¬(∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) : (let U := (2^q+1-2^(q/2+1))/5; ∃ r t : ℕ, r∈U.primeFactors ∧ r.Prime ∧ r%24=13 ∧ Odd (U.factorization r) ∧ Odd t ∧ r=12*q*t+1 ∧ orderOf (2:ZMod r)=4*q) := by
  obtain ⟨r,mem,rp,r5,r8,ex,ord,inert|⟨t,odd,shape⟩⟩ := OrderFourTower.AurifeuilleanFactors.first_five qp size q8 q3
  · exact (absent ⟨1,r,rp,r5,inert,by simpa using ord⟩).elim
  · refine ⟨r,t,mem,rp,?_,ex,odd,shape,ord⟩
    have r3 : r%3=1 := by
      rw [shape,show 12*q*t+1=3*(4*q*t)+1 by ring]; omega
    omega

theorem residue_under_failure {q : ℕ} (qp : q.Prime) (large : 5<q)
    (absent : ¬(∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) (j r : ℕ) (_rp : r.Prime) (rd : r∣((2^(2*q^j)+1)/5 : ℕ)) : r%3=1 := by
  have nz : r%3≠0 := fun h => no_three qp large j ((Nat.dvd_of_mod_eq_zero h).trans rd)
  have n2 : r%3≠2 := fun h => absent (from_integer_divisor qp large h rd)
  omega

theorem norm_under_failure {q : ℕ} (qp : q.Prime) (large : 5<q)
    (absent : ¬(∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) (j : ℕ) :
    ∃ u v : ℤ, IsCoprime u v ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(((2^(2*q^j)+1)/5 : ℕ):ℤ) := by
  have positive := cofactor_pos qp large j
  obtain ⟨a,ha⟩ := OrderFourTower.CubicRoots.nat_root_of_split positive.ne' (residue_under_failure qp large absent j)
  exact OrderFourTower.EisensteinLattice.primitive_norm positive (cofactor_odd qp large j) ha

/-- A witness at its exact order already divides that height's normalized cofactor. -/
theorem witness_in_height {q : ℕ} (qp : q.Prime) (large : 5<q) (hit : (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) :
    ∃ j r : ℕ, r.Prime ∧ r%3=2 ∧ r∣((2^(2*q^j)+1)/5 : ℕ) := by
  obtain ⟨j,r,rp,r5,rm,ord⟩ := hit
  let : Fact r.Prime := ⟨rp⟩
  let b : ZMod r := 2
  let n := 2*q^j
  have ord' : orderOf b=2*n := by dsimp [b,n]; rw [ord]; ring
  have np : 0<n := by dsimp [n]; positivity
  have pwr : (b^n)^2=1 := by
    rw [←pow_mul,mul_comm n 2,←ord',pow_orderOf_eq_one]
  have hn : b^n≠1 := by
    intro unit
    have d:=orderOf_dvd_of_pow_eq_one unit
    rw [ord'] at d
    have lim := Nat.le_of_dvd np d
    omega
  have neg := (sq_eq_one_iff.mp pwr).resolve_left hn
  have rd : r∣2^(2*q^j)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change b^n+1=0
    rw [neg]; simp
  have cop := (Nat.coprime_primes rp (by decide : Nat.Prime 5)).mpr r5
  have eqn := Nat.div_mul_cancel (seed_divides qp large j)
  change ((2^(2*q^j)+1)/5 : ℕ)*5=2^(2*q^j)+1 at eqn
  exact ⟨j,r,rp,rm,cop.dvd_of_dvd_mul_right (by rw [eqn]; exact rd)⟩

/-- An exceptional cofactor has a first repeated height. Its new squared prime
has a known prime-square order condition, an exact linear progression,
and a quartic exclusion. -/
theorem exceptional_from_repetition {q : ℕ} (qp : q.Prime) (size : 5<q) (q3 : q%3=1)
    (absent : ¬(∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) (repeated : ¬∀ j : ℕ, Squarefree (((2^(2*q^j)+1)/5 : ℕ))) : (let N (j : ℕ) := (2^(2*q^j)+1)/5; ∃ h r m : ℕ, 0<h ∧ r.Prime ∧ 0 < m ∧ r=12*q^h*m+1 ∧ (∀ i<h, Squarefree (N i)) ∧ r^2∣N h/N (h-1) ∧ (2:ZMod (r^2))^(r-1)=1 ∧ orderOf (2:ZMod r)=4*q^h ∧ ∀ s : ℕ, Odd s → r≠16*s^2+1) := by
  obtain ⟨h,r,hp,rp,_,square,ord,before,layer⟩ := OrderFourTower.FirstRepeat.first_repeated qp size repeated
  have single := (dvd_pow_self r (by decide : 2≠0)).trans square
  obtain ⟨r2,_,wie⟩ := repeated_prime qp size rp square
  have residue := residue_under_failure qp size absent h r rp single
  let : Fact r.Prime := ⟨rp⟩
  have ne : (2:ZMod r)≠0 := by
    intro v
    have d : r∣2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using v)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
  have o := ZMod.orderOf_dvd_card_sub_one ne
  rw [ord] at o
  have qn : ¬3∣q := by omega
  have c := (Nat.prime_three.coprime_iff_not_dvd.mpr qn).pow_right h
  have co3 : Nat.Coprime 3 (4*q^h) := (by decide : Nat.Coprime 3 4).mul_right c
  have d3 : 3∣r-1 := by omega
  obtain ⟨m,eqn⟩ := co3.mul_dvd_of_dvd_of_dvd d3 o
  have rpos := rp.two_le
  have shape : r=12*q^h*m+1 := by
    have cross : 3*(4*q^h)*m=12*q^h*m := by ring
    omega
  have mp : 0 < m := by
    by_contra! z
    have mz : m=0 := Nat.eq_zero_of_le_zero z
    rw [mz,mul_zero,zero_add] at shape
    omega
  refine ⟨h,r,m,hp,rp,mp,shape,before,layer,wie,ord,?_⟩
  exact fun s hs hform => OrderFourTower.QuarticCharacter.order_exclusion rp hs ((qp.odd_of_ne_two (by omega)).pow (n:=h)) hform ord

end OrderFourTower.OrderWitness

/- A bounded one-coordinate test at square exponents detects the two obstructions. -/

namespace OrderFourTower.SquareTests

open OrderFourTower.Cofactors OrderFourTower.OrderWitness

theorem ordinary_of_primitive {n : ℕ} (h : (let N : ℕ := n; ∃ a ≤ (N/3).sqrt, let y := (4*N-3*a^2).sqrt; y^2=4*N-3*a^2 ∧ a.Coprime ((y-a)/2))) : (let N : ℕ := n; ∃ a ≤ (N/3).sqrt, (4*N-3*a^2).sqrt^2=4*N-3*a^2) := by
  obtain ⟨a,low,h,_⟩ := h
  exact ⟨a,low,h⟩

/-- The unweighted square test reads exactly the parity of the inert prime valuations. -/
theorem squareTest_iff_parity (n : ℕ) :
    (let N : ℕ := n; ∃ a ≤ (N/3).sqrt, (4*N-3*a^2).sqrt^2=4*N-3*a^2) ↔ ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p) := by
  exact (OrderFourTower.Conic.norm_iff n).symm.trans (OrderFourTower.NormValuations.norm_iff_even n)

theorem test_under_failure {q : ℕ} (qp : q.Prime) (large : 5<q)
    (absent : ¬(∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) (j : ℕ) : (let N : ℕ := (((2^(2*q^j)+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, let y := (4*N-3*a^2).sqrt; y^2=4*N-3*a^2 ∧ a.Coprime ((y-a)/2)) := by
  exact (OrderFourTower.Conic.primitive_iff _).mp (norm_under_failure qp large absent j)

/-- Once a witness appears, the primitive test fails at every subsequent level. -/
theorem persistent {q : ℕ} (qp : q.Prime) (large : 5<q) (hit : (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)) :
    ∃ i p : ℕ, p.Prime ∧ p%3=2 ∧ ∀ j≥i,
      p∣((2^(2*q^j)+1)/5 : ℕ) ∧ ¬(let N : ℕ := (((2^(2*q^j)+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, let y := (4*N-3*a^2).sqrt; y^2=4*N-3*a^2 ∧ a.Coprime ((y-a)/2)) ∧
      (Squarefree (((2^(2*q^j)+1)/5 : ℕ)) → ¬(let N : ℕ := (((2^(2*q^j)+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, (4*N-3*a^2).sqrt^2=4*N-3*a^2)) := by
  obtain ⟨i,p,pp,pm,pd⟩ := witness_in_height qp large hit
  refine ⟨i,p,pp,pm,?_⟩
  intro j ij
  have div := pd.trans (OrderFourTower.FirstRepeat.cofactor_chain qp large ij)
  refine ⟨div,fun h => OrderFourTower.InertDivisors.no_primitive pp pm div ((OrderFourTower.Conic.primitive_iff _).mpr h),?_⟩
  intro sq h
  exact OrderFourTower.InertDivisors.no_squarefree_norm pp pm div sq ((OrderFourTower.Conic.norm_iff _).mpr h)

/-- If all even heights have ordinary norm representations, a witness
produces a different, inert Wieferich prime and a failed primitive scan.
The result holds at every sufficiently high even height. -/
theorem inert_wieferich {q : ℕ} (qp : q.Prime) (large : 5<q) (hit : (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k))
    (represented : ∀ j : ℕ, (let N : ℕ := (((2^(2*q^(2*j))+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, (4*N-3*a^2).sqrt^2=4*N-3*a^2)) :
    ∃ i p : ℕ, p.Prime ∧ p%3=2 ∧ (2:ZMod (p^2))^(p-1)=1 ∧
      ∀ j≥i, p^2∣((2^(2*q^(2*j))+1)/5 : ℕ) ∧ ¬(let N : ℕ := (((2^(2*q^(2*j))+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, let y := (4*N-3*a^2).sqrt; y^2=4*N-3*a^2 ∧ a.Coprime ((y-a)/2)) := by
  obtain ⟨i,p,pp,pm,all⟩ := persistent qp large hit
  have levels (j : ℕ) (lo : i≤j) : p^2∣((2^(2*q^(2*j))+1)/5 : ℕ) ∧ ¬(let N : ℕ := (((2^(2*q^(2*j))+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, let y := (4*N-3*a^2).sqrt; y^2=4*N-3*a^2 ∧ a.Coprime ((y-a)/2)) := by
    obtain ⟨pd,prim,_⟩ := all (2*j) (by omega)
    obtain ⟨u,v,repr⟩ := (OrderFourTower.Conic.norm_iff _).mpr (represented j)
    exact ⟨OrderFourTower.InertDivisors.square_divides pp pm pd repr,prim⟩
  have sq := (levels i le_rfl).1
  exact ⟨i,p,pp,pm,(repeated_prime qp large pp sq).2.2,levels⟩

end OrderFourTower.SquareTests

/- Binary certificates for the composite divisors used in the finite table. -/

namespace OrderFourTower.FiniteInterval

theorem power_spec (M w e b a : ℕ) (bound : e<2^w) :
    ((Nat.rec (motive:=fun _ => ℕ→ℕ→ℕ→ℕ) (fun _ _ t=>t)
      (fun _ rec i z t => if i=0 then t else
        rec (i/2) (z*z%M) (if i%2=0 then t else t*z%M)) w e b a : ℕ) : ZMod M) =
      (a:ZMod M)*(b:ZMod M)^e := by
  induction w generalizing e b a with
  | zero =>
    have eq : e=0 := by simpa using bound
    simp [eq]
  | succ w ih =>
    by_cases zero : e=0
    · simp [zero]
    · have smaller : e/2<2^w := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
        (by simpa [pow_succ] using bound)
      simp only [if_neg zero,ih _ _ _ smaller,ZMod.natCast_mod,Nat.cast_mul]
      have re := Nat.mod_add_div e 2
      by_cases par : e%2=0
      · rw [if_pos par,←pow_two,←pow_mul,show 2*(e/2)=e by omega]
      · rw [if_neg par,ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul, mul_assoc,←pow_succ']
        congr 2
        omega

theorem number_certificate {q k x w : ℕ}
    (rem : x%3=2) (size : q^k<2^w)
    (verified : (Nat.rec (motive:=fun _ => ℕ→ℕ→ℕ→ℕ) (fun _ _ t=>t)
      (fun _ rec i z a => if i=0 then a else rec (i/2) (z*z%(5*x))
        (if i%2=0 then a else a*z%(5*x)))) w (q^k) 4 1+1=5*x) :
    ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5 := by
  have e := power_spec (5*x) w (q^k) 4 1 size
  have cast := congrArg (Nat.cast : ℕ→ZMod (5*x)) verified
  rw [ZMod.natCast_self,Nat.cast_add,Nat.cast_one,e,Nat.cast_one,one_mul,Nat.cast_ofNat] at cast
  have divides : 5*x ∣ 4^(q^k)+1 :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact cast)
  refine ⟨k,x,rem,?_⟩
  rw [pow_mul]
  exact (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right 5 x).trans divides)).mpr divides

end OrderFourTower.FiniteInterval

/- All 129 prime indices congruent to 19 modulo 24 in (1200, 10000].
The numerical residues use bounded modular squaring, without primality
assumptions on the divisors in the table. -/

namespace OrderFourTower.FiniteInterval

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
theorem divisor_table {q : ℕ} (qp : q.Prime) (large : 1200<q) (low : q≤10000)
    (res : q%24=19) : ∃ j x : ℕ, x%3=2 ∧ x∣(2^(2*q^j)+1)/5 := by

  let rows : List (ℕ×ℕ×ℕ) := [(1219,0,23), (1243,0,11), (1267,0,7), (1291,5,12), (1315,0,5), (1339,0,13), (1363,0,29), (1387,0,19), (1411,0,17), (1435,0,5), (1459,15,0), (1483,2,3), (1507,0,11), (1531,1,5931), (1555,0,5), (1579,1,0), (1603,0,7), (1627,1,2), (1651,0,13), (1675,0,5), (1699,1,3), (1723,2,0), (1747,1,1), (1771,0,7), (1795,0,5), (1819,0,17), (1843,0,19), (1867,2,0), (1891,0,31), (1915,0,5), (1939,0,7), (1963,0,13), (1987,1,0), (2011,2,5298), (2035,0,5), (2059,0,29), (2083,1,203), (2107,0,7), (2131,1,1313), (2155,0,5), (2179,2,36), (2203,2,27), (2227,0,17), (2251,39,252), (2275,0,5), (2299,0,11), (2323,0,23), (2347,1,22), (2371,1,17), (2395,0,5), (2419,0,41), (2443,0,7), (2467,1,36832), (2491,0,47), (2515,0,5), (2539,1,3), (2563,0,11), (2587,0,13), (2611,0,7), (2635,0,5), (2659,2,19), (2683,1,0), (2707,2,42), (2731,1,9), (2755,0,5), (2779,0,7), (2803,1,0), (2827,0,11), (2851,1,7), (2875,0,5), (2899,0,13), (2923,0,37), (2947,0,7), (2971,2,21113), (2995,0,5), (3019,5,0), (3043,0,17), (3067,1,0), (3091,0,11), (3115,0,5), (3139,0,43), (3163,1,0), (3187,1,1), (3211,0,13), (3235,0,5), (3259,1,0), (3283,0,7), (3307,1,0), (3331,1,31), (3355,0,5), (3379,0,31), (3403,0,41), (3427,0,23), (3451,0,7), (3475,0,5), (3499,1,0), (3523,0,13), (3547,1,445), (3571,1,12922), (3595,0,5), (3619,0,7), (3643,2,0), (3667,0,19), (3691,1,2), (3715,0,5), (3739,1,0), (3763,0,53), (3787,0,7), (3811,0,37), (3835,0,5), (3859,0,17), (3883,0,11), (3907,1,0), (3931,1,6), (3955,0,5), (3979,0,23), (4003,9,134883), (4027,1,1), (4051,1,239), (4075,0,5), (4099,2,44344), (4123,0,7), (4147,0,11), (4171,0,43), (4195,0,5), (4219,1,3), (4243,3,553), (4267,0,17), (4291,0,7), (4315,0,5), (4339,2,1117), (4363,1,855), (4387,0,41), (4411,0,11), (4435,0,5), (4459,0,7), (4483,1,4), (4507,1,102), (4531,0,23), (4555,0,5), (4579,0,19), (4603,1,0), (4627,0,7), (4651,2,1637), (4675,0,5), (4699,0,37), (4723,1,96), (4747,0,47), (4771,0,13), (4795,0,5), (4819,0,61), (4843,0,29), (4867,0,31), (4891,0,67), (4915,0,5), (4939,0,11), (4963,0,7), (4987,1,0), (5011,3,1443697), (5035,0,5), (5059,1,3), (5083,0,13), (5107,1,125), (5131,0,7), (5155,0,5), (5179,1,0), (5203,0,11), (5227,5,275), (5251,0,59), (5275,0,5), (5299,0,7), (5323,2,93), (5347,1,2), (5371,0,41), (5395,0,5), (5419,2,8), (5443,1,0), (5467,0,7), (5491,0,17), (5515,0,5), (5539,0,29), (5563,1,1), (5587,0,37), (5611,0,31), (5635,0,5), (5659,1,0), (5683,5,0), (5707,0,13), (5731,0,11), (5755,0,5), (5779,1,0), (5803,0,7), (5827,2,37), (5851,2,4), (5875,0,5), (5899,0,17), (5923,1,5), (5947,0,19), (5971,0,7), (5995,0,5), (6019,0,13), (6043,3,1108), (6067,3,0), (6091,3,926), (6115,0,5), (6139,0,7), (6163,2,479), (6187,0,23), (6211,1,4591), (6235,0,5), (6259,0,11), (6283,0,61), (6307,0,7), (6331,0,13), (6355,0,5), (6379,1,2), (6403,0,19), (6427,1,81), (6451,1,6), (6475,0,5), (6499,0,67), (6523,0,11), (6547,1,0), (6571,1,436), (6595,0,5), (6619,3,677), (6643,0,7), (6667,0,59), (6691,2,217), (6715,0,5), (6739,0,23), (6763,1,63), (6787,0,11), (6811,0,7), (6835,0,5), (6859,0,19), (6883,1,1), (6907,2,414), (6931,0,29), (6955,0,5), (6979,0,7), (7003,0,47), (7027,1,0), (7051,0,11), (7075,0,5), (7099,0,31), (7123,0,17), (7147,0,7), (7171,0,71), (7195,0,5), (7219,2,8542), (7243,2,0), (7267,0,13), (7291,0,23), (7315,0,5), (7339,0,41), (7363,0,37), (7387,0,83), (7411,1,32), (7435,0,5), (7459,1,0), (7483,0,7), (7507,1,0), (7531,0,17), (7555,0,5), (7579,0,11), (7603,2,18), (7627,0,29), (7651,0,7), (7675,0,5), (7699,20,43), (7723,1,0), (7747,0,61), (7771,0,19), (7795,0,5), (7819,0,7), (7843,0,11), (7867,1,0), (7891,0,13), (7915,0,5), (7939,0,17), (7963,1,544), (7987,0,7), (8011,1,21), (8035,0,5), (8059,1,0), (8083,0,59), (8107,0,11), (8131,0,47), (8155,0,5), (8179,1,0), (8203,0,13), (8227,0,19), (8251,0,37), (8275,0,5), (8299,0,43), (8323,0,7), (8347,0,17), (8371,0,11), (8395,0,5), (8419,1,43), (8443,1,0), (8467,1,5), (8491,0,7), (8515,0,5), (8539,1,0), (8563,1,0), (8587,0,31), (8611,0,79), (8635,0,5), (8659,0,7), (8683,0,19), (8707,7,33489), (8731,1,1), (8755,0,5), (8779,1,0), (8803,2,1099), (8827,0,7), (8851,0,53), (8875,0,5), (8899,0,11), (8923,3,380), (8947,0,23), (8971,3,10927), (8995,0,5), (9019,0,29), (9043,1,155), (9067,1,0), (9091,1,1429), (9115,0,5), (9139,0,13), (9163,0,7), (9187,1,0), (9211,0,61), (9235,0,5), (9259,0,47), (9283,1,4), (9307,0,41), (9331,0,7), (9355,0,5), (9379,0,83), (9403,12,17), (9427,0,11), (9451,0,13), (9475,0,5), (9499,0,7), (9523,0,89), (9547,1,0), (9571,0,17), (9595,0,5), (9619,3,2), (9643,1,18), (9667,0,7), (9691,0,11), (9715,0,5), (9739,2,130454), (9763,0,13), (9787,7,30), (9811,1,2), (9835,0,5), (9859,4,16006), (9883,1,34), (9907,2,4012), (9931,1,71994), (9955,0,5), (9979,0,17)]
  let xval (q k t:ℕ) := 4*(3*t+1)*q^k+1
  let fuel (k:ℕ) := if k≤3 then 42 else if k≤12 then 170 else 440
  let fast (M w e:ℕ) := (Nat.rec (motive:=fun _ => ℕ→ℕ→ℕ→ℕ) (fun _ _ t=>t)
      (fun _ rec i z a => if i=0 then a else rec (i/2) (z*z%M)
        (if i%2=0 then a else a*z%M))) w e 4 1
  have tested : rows.all (fun row =>
      let q:=row.1
      let k:=row.2.1
      let t:=row.2.2
      if k=0 then decide (1<t ∧ t<q ∧ t∣q) else
        let e:=q^k
        let x:=xval q k t
        decide (x%3=2 ∧ e<2^(fuel k) ∧ fast (5*x) (fuel k) e+1=5*x))=true := by
    dsimp only [rows,xval,fast,fuel]
    decide +kernel
  have allq : rows.map Prod.fst=(List.range 366).map (fun i=>1219+24*i) := by
    dsimp only [rows]
    decide +kernel
  let i := (q-1219)/24
  have hi : i<366 := by dsimp [i]; omega
  have eq : 1219+24*i=q := by dsimp [i]; omega
  have present : q∈rows.map Prod.fst := by
    rw [allq]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eq⟩
  obtain ⟨⟨p,k,t⟩,mem,same⟩ := List.mem_map.mp present
  change p=q at same
  subst p
  have row := List.all_eq_true.mp tested (q,k,t) mem
  by_cases zero : k=0
  · simp only [zero,if_true,decide_eq_true_eq] at row
    have fp := (Nat.dvd_prime qp).mp row.2.2
    omega
  · simp only [if_neg zero,decide_eq_true_eq] at row
    exact number_certificate (q:=q) (k:=k) (x:=xval q k t) (w:=fuel k) row.1 row.2.1 row.2.2

theorem through_ten_thousand {q : ℕ} (qp : q.Prime) (large : 1200<q) (low : q≤10000)
    (q8 : q%8=3) (q3 : q%3=1) :
    ∃ j r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^j := by
  obtain ⟨k,x,rem,hit⟩ := divisor_table qp large low (by omega)
  obtain ⟨j,r,_,_,pr,ne,rm,ord⟩ := OrderFourTower.PrimeOrders.divisor_order qp (by omega) rem hit
  exact ⟨j,r,pr,ne,rm,ord⟩

end OrderFourTower.FiniteInterval

/- The two unresolved forms of the order problem after the finite interval.
A failed ordinary scan gives a level without any Eisenstein representation.
Where every ordinary scan succeeds, the primitive scan detects a common divisor
of the coordinates in every representation. Both scans use a single bounded
natural variable and only even heights, where the exponent is a square. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
open OrderFourTower.OrderWitness OrderFourTower.Cofactors OrderFourTower.SquareTests

/-- For squarefree cofactors, produce a square exponent at which the
one-variable ordinary square test fails. The first two heights have already
been screened and a specific odd-multiplicity Gaussian factor is present. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 10000<q → q%24=19 → (∀ k : ℕ, 0<k → ¬(4*q^k+1).Prime) →
    let N (j : ℕ) := (2^(2*q^j)+1)/5
    let U := (2^q+1-2^(q/2+1))/5
    let ordinary (n : ℕ) := ∃ a ≤ (n/3).sqrt, (4*n-3*a^2).sqrt^2=4*n-3*a^2
    let primitive (n : ℕ) := ∃ a ≤ (n/3).sqrt,
      let y := (4*n-3*a^2).sqrt
      y^2=4*n-3*a^2 ∧ a.Coprime ((y-a)/2)
    (∃ r t : ℕ, r∈U.primeFactors ∧ r.Prime ∧ r%24=13 ∧ Odd (U.factorization r) ∧
      Odd t ∧ r=12*q*t+1 ∧ orderOf (2:ZMod r)=4*q) → primitive (N 2) →
    (∀ i : ℕ, Squarefree (N (2*i))) → ∃ i≥2, ¬ordinary (N (2*i))

/-- At the first repeated height a split Wieferich prime square divides the new quotient.
If ordinary representations persist, find an even height with only imprimitive ones. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 10000<q → q%24=19 → (∀ k : ℕ, 0<k → ¬(4*q^k+1).Prime) →
    let N (j : ℕ) := (2^(2*q^j)+1)/5
    let U := (2^q+1-2^(q/2+1))/5
    let ordinary (n : ℕ) := ∃ a ≤ (n/3).sqrt, (4*n-3*a^2).sqrt^2=4*n-3*a^2
    let primitive (n : ℕ) := ∃ a ≤ (n/3).sqrt,
      let y := (4*n-3*a^2).sqrt
      y^2=4*n-3*a^2 ∧ a.Coprime ((y-a)/2)
    (∃ r t : ℕ, r∈U.primeFactors ∧ r.Prime ∧ r%24=13 ∧ Odd (U.factorization r) ∧
      Odd t ∧ r=12*q*t+1 ∧ orderOf (2:ZMod r)=4*q) → primitive (N 2) →
    (∃ h r m : ℕ, 0<h ∧ r.Prime ∧ 0 < m ∧ r=12*q^h*m+1 ∧ (∀ i<h, Squarefree (N i)) ∧
      r^2∣N h/N (h-1) ∧ (2:ZMod (r^2))^(r-1)=1 ∧ orderOf (2:ZMod r)=4*q^h ∧
      ∀ s : ℕ, Odd s → r≠16*s^2+1) →
    (∀ i : ℕ, ordinary (N (2*i))) → ∃ i≥2, ¬primitive (N (2*i))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro squarefreeCase exceptionalCase q qp lo q8 q3 eliminated
  by_cases low : q≤10000
  · exact OrderFourTower.FiniteInterval.through_ten_thousand qp lo low q8 q3
  change (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k)
  by_contra absent
  have qpow (k : ℕ) : q^k%3=1 := by
    change q^k≡1 [MOD 3]
    simpa only [one_pow] using (show q≡1 [MOD 3] from q3).pow k
  have skipped (k : ℕ) (hk : 0<k) := eliminated k hk (qpow k)
  have shape := first_from_failure qp (by omega) q8 q3 absent
  have all := test_under_failure qp (by omega) absent
  have residue : q%24=19 := by omega
  by_cases sq : ∀ j : ℕ, Squarefree (((2^(2*q^j)+1)/5 : ℕ))
  · obtain ⟨i,_,failed⟩ := squarefreeCase q qp (by omega) residue skipped shape
      (all 2) (fun i => sq (2*i))
    exact failed (ordinary_of_primitive (all (2*i)))
  · obtain ⟨i,_,failed⟩ := exceptionalCase q qp (by omega) residue skipped shape (all 2)
      (exceptional_from_repetition qp (by omega) q3 absent sq) (fun i => ordinary_of_primitive (all (2*i)))
    exact failed (all (2*i))

/-- Conversely, any witness permanently obstructs the primitive test and, at
a squarefree cofactor, also obstructs the ordinary test. Thus the children
are necessary as well as jointly sufficient. -/
theorem target_to_cases (goal : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  have win {q : ℕ} (qp : q.Prime) (large : 10000<q) (res : q%24=19)
      (hard : ∀k : ℕ,0<k→¬(4*q^k+1).Prime) : (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k) := by
    exact goal q qp (by omega) (by omega) (by omega) (fun k hi _ => hard k hi)
  constructor
  · intro q qp large res hard N U ordinary primitive _ _ sq
    obtain ⟨i,p,_,_,all⟩ := persistent qp (by omega) (win qp large res hard)
    exact ⟨i+2,by omega,(all (2*(i+2)) (by omega)).2.2 (sq (i+2))⟩
  · intro q qp large res hard N U ordinary primitive _ _ _ represented
    obtain ⟨i,p,_,_,_,all⟩ := inert_wieferich qp (by omega) (win qp large res hard) represented
    exact ⟨i+2,by omega,(all (i+2) (by omega)).2⟩

/-- In the exceptional case an alternative search is for a second Wieferich
prime, now two modulo three. This is equivalent to loss of primitivity at a
square exponent and needs no prior factorization of the entire cofactor. -/
theorem exceptional_search_iff {q : ℕ} (qp : q.Prime) (size : 5<q)
    (represented : ∀ i : ℕ, (let N : ℕ := (((2^(2*q^(2*i))+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, (4*N-3*a^2).sqrt^2=4*N-3*a^2)) :
    (∃ i≥2, ¬(let N : ℕ := (((2^(2*q^(2*i))+1)/5 : ℕ)); ∃ a ≤ (N/3).sqrt, let y := (4*N-3*a^2).sqrt; y^2=4*N-3*a^2 ∧ a.Coprime ((y-a)/2))) ↔
    ∃ i≥2, ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p^2∣((2^(2*q^(2*i))+1)/5 : ℕ) ∧ (2:ZMod (p^2))^(p-1)=1 := by
  constructor
  · rintro ⟨k,_,failed⟩
    have hit : (∃ k r : ℕ, r.Prime ∧ r≠5 ∧ r%3=2 ∧ orderOf (2:ZMod r)=4*q^k) := by
      by_contra absent
      exact failed (test_under_failure qp size absent (2*k))
    obtain ⟨i,p,pp,pm,wie,all⟩ := inert_wieferich qp size hit represented
    exact ⟨i+2,by omega,p,pp,pm,(all (i+2) (by omega)).1,wie⟩
  · rintro ⟨i,lo,p,pp,pm,sq,_⟩
    have one := (dvd_pow_self p (by decide : 2≠0)).trans sq
    exact ⟨i,lo,fun h => OrderFourTower.InertDivisors.no_primitive pp pm one ((OrderFourTower.Conic.primitive_iff _).mpr h)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
