import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1
import Mathlib

/-!
# A single odd sink in the squarefree seed graph

For odd a, the seed already uses the full 3-adic budget. Thus no supported
prime is 2 mod 3. For each prime ℓ|a, a prime r ≠ 3 dividing 2^ℓ+1 is 3 mod 8
and has signed order ℓ. Its odd cofactor (1+r)/4 is 2 mod 3, so it must send
a factor to the unique exceptional prime q. The resulting orders are distinct:
q is 2 mod 3, all ℓ are 1 mod 6, and ω(a) ≤ j. The primes 7, 13 and 19 can
occur only at the respective sinks 11, 683 and 43691.

For even a and q ≠ 3, exactly one supported prime is 2 mod 3. It divides the
Fermat seed at the exact binary depth of a, and its successor takes the entire
3-budget. The two questions ask for finiteness under these explicit restrictions.

The odd squarefree 3-obstruction is the observation in Scott Hazlitt’s sibling parity
reduction R2.H2.R1.H2.R3.H1.R3. The 3-mod-8 witness argument adapts the
signed-order argument in #75083 (from @KevinBigham's #62988). The support
closure observation in note #330705 is due to @MechaNuggan.
-/

-- uses note #330705
-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R1.H3.R1
-- Credit: @perturbedmuffin

namespace SinkFlow
open Finset
theorem membership {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (pr : ∀s∈S,s.Prime)
    (dvd : p∣∏s∈S,s) : p∈S := by
  obtain ⟨s,hs,div⟩ := (hp.prime.dvd_finsetProd_iff id).mp dvd
  exact ((Nat.prime_dvd_prime_iff_eq hp (pr s hs)).mp div) ▸ hs

theorem balance {q j u h : ℕ} {S : Finset ℕ} (qp : q.Prime) (u0 : u≠0)
    (pr : ∀ s∈S,s.Prime)
    (bal : u*(∏s∈S,(1+s)) = 2^h*q^j*∏s∈S,s) {p : ℕ} (_hp : p.Prime) (p2 : p≠2) :
    u.factorization p + (∑s∈S,(1+s).factorization p) =
      (if p=q then j else 0) + (if p∈S then 1 else 0) := by
  classical
  have sn := prod_ne_zero_iff.mpr (fun s hs => (pr s hs).ne_zero)
  have fs (r : ℕ) (_ : r∈S) : 1+r ≠ 0 := by omega
  have sn' := prod_ne_zero_iff.mpr fs
  have val : (∏ s∈S,s).factorization p = if p∈S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun s hs => (pr s hs).ne_zero)]
    calc
      _ = ∑ s∈S, if s=p then 1 else 0 := by
        apply sum_congr rfl
        intro s hs
        rw [(pr s hs).factorization]
        by_cases e : s=p <;> simp [e]
      _ = _ := by simp
  have eq := congrArg (fun t : ℕ => t.factorization p) bal
  change (u*(∏s∈S,(1+s))).factorization p = (2^h*q^j*∏s∈S,s).factorization p at eq
  rw [Nat.factorization_mul u0 sn',Finsupp.add_apply,Nat.factorization_prod_apply fs,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) (pow_ne_zero _ qp.ne_zero)) sn,
    Finsupp.add_apply,val,Nat.factorization_mul (by positivity) (pow_ne_zero _ qp.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.smul_apply,Nat.prime_two.factorization,qp.factorization] at eq
  simp only [Finsupp.single_apply,if_neg p2.symm,smul_eq_mul,mul_zero,zero_add] at eq
  by_cases same : p=q
  · subst p; simpa using eq
  · simpa [same,Ne.symm same] using eq

theorem sources {p : ℕ} {S : Finset ℕ} (hp : p.Prime) :
    (S.filter (fun s => p∣1+s)).card ≤ ∑ s∈S,(1+s).factorization p := by
  let D := S.filter (fun s => p∣1+s)
  calc
    _ = ∑ _s∈D, 1 := by simp [D]
    _ ≤ ∑ s∈D, (1+s).factorization p := by
      apply sum_le_sum
      intro s hs
      exact (hp.dvd_iff_one_le_factorization (by omega : 1+s≠0)).mp (mem_filter.mp hs).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)
end SinkFlow

namespace OddCertificates
open Finset
private theorem prime_three_mod_four {m : ℕ} (hm : m%4=3) :
    ∃ q, q.Prime ∧ q∣m ∧ q%4=3 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime q h => exact ⟨q,h,dvd_refl q,hm⟩
  | mul a b ha hb =>
    have val := Nat.mul_mod a b 4
    have da : a%4≤3 := by omega
    have db : b%4≤3 := by omega
    have cases : a%4=3 ∨ b%4=3 := by
      by_contra! no
      interval_cases va : a%4 <;> interval_cases vb : b%4 <;> simp_all
    rcases cases with left|right
    · obtain ⟨q,hq,d,res⟩ := ha left
      exact ⟨q,hq,dvd_mul_of_dvd_left d _,res⟩
    · obtain ⟨q,hq,d,res⟩ := hb right
      exact ⟨q,hq,dvd_mul_of_dvd_right d _,res⟩

private theorem rank {ℓ q : ℕ} (hp : q.Prime) (q3 : q≠3) (hl : ℓ.Prime) (odd : Odd ℓ)
    (div : q∣2^ℓ+1) : orderOf (-2 : ZMod q)=ℓ := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have pow : (-2 : ZMod q)^ℓ=1 := by rw [odd.neg_pow]; linear_combination -z
  have ne : (-2 : ZMod q) ≠ 1 := by
    intro h
    have d : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by push_cast; linear_combination -h)
    exact q3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)
  exact ((Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left
    (fun h => ne (orderOf_eq_one_iff.mp h))

theorem seed_witness {ℓ : ℕ} (hl : ℓ.Prime) (large : 5≤ℓ) :
    ∃ r : ℕ, r.Prime ∧ r≠3 ∧ r%8=3 ∧ r∣2^ℓ+1 ∧ orderOf (-2 : ZMod r)=ℓ := by
  have odd := hl.odd_of_ne_two (by omega)
  have three : 3∣2^ℓ+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m,hm⟩ := three
  have four : 4∣2^ℓ := pow_dvd_pow 2 (show 2≤ℓ by omega)
  have m4 : m%4=3 := by omega
  have no3 : ¬3∣m := by
    intro dv
    have nine : 9∣2^ℓ+1 := hm ▸ Nat.mul_dvd_mul_left 3 dv
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr nine
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
    have po : (-2:ZMod 9)^ℓ=1 := by rw [odd.neg_pow]; linear_combination -z
    have ord : orderOf (-2:ZMod 9)=3 := by
      apply orderOf_eq_prime_pow (p:=3) (n:=0) <;> decide
    exact (show 3≠ℓ by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp
      (ord ▸ orderOf_dvd_of_pow_eq_one po))
  obtain ⟨q,hq,d,res⟩ := prime_three_mod_four m4
  have q3 : q≠3 := fun eq => no3 (eq ▸ d)
  have q2 : q≠2 := by omega
  have qd : q∣2^ℓ+1 := hm ▸ d.trans (dvd_mul_left _ 3)
  let : Fact q.Prime := ⟨hq⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
  obtain ⟨v,hv⟩ := odd
  have sq : IsSquare (-2 : ZMod q) := by
    use (2 : ZMod q)^(v+1)
    rw [←pow_add,show v+1+(v+1)=ℓ+1 by omega,pow_succ]
    linear_combination -2*z
  have poss := (ZMod.exists_sq_eq_neg_two_iff q2).mp sq
  exact ⟨q,hq,q3,by omega,qd,rank hq q3 hl (hl.odd_of_ne_two (by omega)) qd⟩

lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,hn⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨q,hq,hd,hm⟩ := ihx hx
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hm⟩
    · have hy : y % 3 = 2 := by
        rw [Nat.mul_mod] at hn
        rcases (show x%3=0 ∨ x%3=1 by omega) with h | h
        · simp [h] at hn
        · simpa [h] using hn
      obtain ⟨q,hq,hd,hm⟩ := ihy hy
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hm⟩



end OddCertificates

namespace OddCertificates
open Finset
theorem even_constraints {q a j h : ℕ} {S : Finset ℕ} (even : Even a) (age : 2≤a)
    (qp : q.Prime) (q3 : q≠3) (pr : ∀s∈S,s.Prime)
    (seed : 2^a+1∣∏s∈S,s) (bal : (2^a+1)*(∏s∈S,(1+s))=2^h*q^j*∏s∈S,s) :
    3∈S ∧ ∃ k d r : ℕ, 0<k ∧ Odd d ∧ a=2^k*d ∧ r∈S ∧ r∣2^(2^k)+1 ∧
      r%3=2 ∧ (1+r).factorization 3 = 1 ∧ ∀ t∈S, t%3=2 → t=r := by
  classical
  obtain ⟨k,d,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  have kp : 0<k := by
    by_contra! nonpos
    have : k=0 := by omega
    have ad : a=d := by simpa [this] using eq
    exact (Nat.not_even_iff_odd.mpr od) (ad ▸ even)
  have power : 2^(2^k)%3=1 := by
    obtain ⟨v,hv⟩ := (dvd_pow_self 2 kp.ne' : 2∣2^k)
    have m : 2^(2^k) ≡ 1 [MOD 3] := by
      rw [hv,pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow v
    exact m
  obtain ⟨r,rp,rf,r3⟩ := prime_two_mod_three (show (2^(2^k)+1)%3=2 by omega)
  have fs : 2^(2^k)+1∣2^a+1 := by rw [eq,pow_mul]; simpa using od.nat_add_dvd_pow_add_pow (2^(2^k)) 1
  have rs := SinkFlow.membership rp pr ((rf.trans fs).trans seed)
  have val := SinkFlow.balance qp (by positivity) pr bal Nat.prime_three (by decide)
  simp only [if_neg q3.symm,zero_add] at val
  let T := S.filter (fun t => 3∣1+t)
  have rT : r∈T := mem_filter.mpr ⟨rs,by omega⟩
  have lo := card_pos.mpr (show T.Nonempty from ⟨r,rT⟩)
  have cap : T.card ≤ ∑t∈S,(1+t).factorization 3 := SinkFlow.sources Nat.prime_three
  have threeS : 3∈S := by
    by_contra no
    rw [if_neg no] at val
    omega
  rw [if_pos threeS] at val
  have one : (1+r).factorization 3=1 := by
    have low := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : 1+r ≠ 0)).mp
      (show 3∣1+r by omega)
    have upper := Finset.single_le_sum (f:=fun t : ℕ => (1+t).factorization 3)
      (fun i _ => Nat.zero_le _) rs
    omega
  refine ⟨threeS,k,d,r,kp,od,eq,rs,rf,r3,one,?_⟩
  intro t ts t3
  have tT : t∈T := mem_filter.mpr ⟨ts,by omega⟩
  have small : T.card≤1 := by omega
  exact (Finset.card_le_one.mp small) t tT r rT
end OddCertificates

namespace OddCertificates
open Finset

theorem odd_constraints {q a j h : ℕ} {S : Finset ℕ} (od : Odd a) (age : 2≤a)
    (qp : q.Prime) (q2 : q≠2) (pr : ∀s∈S,s.Prime) (nq : q∉S) (noq : ¬q∣2^a+1)
    (sq : Squarefree (2^a+1)) (seed : 2^a+1∣∏s∈S,s)
    (bal : (2^a+1)*(∏s∈S,(1+s))=2^h*q^j*∏s∈S,s) :
    q%3=2 ∧ a.primeFactors.card ≤ j ∧
      ∀ ℓ∈a.primeFactors, ℓ%6=1 ∧ ∃ r∈S, r≠3 ∧ r%8=3 ∧ r∣2^ℓ+1 ∧ q∣1+r ∧ orderOf (-2 : ZMod r)=ℓ := by
  classical
  have three : 3∣2^a+1 := by simpa using od.nat_add_dvd_pow_add_pow 2 1
  have qs : 3≠q := fun e => noq (e ▸ three)
  have threeS := SinkFlow.membership Nat.prime_three pr (three.trans seed)
  have eq := SinkFlow.balance qp (by positivity) pr bal Nat.prime_three (by decide)
  simp only [if_neg qs,if_pos threeS,zero_add] at eq
  have val := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity : 2^a+1 ≠ 0)).mp three
  have none : (S.filter (fun s => 3∣1+s)).card=0 := by have := SinkFlow.sources (S:=S) Nat.prime_three; omega
  have good (r : ℕ) (hr : r∈S) : r%3 ≠ 2 := by
    intro bad
    have m : r∈S.filter (fun s => 3∣1+s) := mem_filter.mpr ⟨hr,by omega⟩
    rw [card_eq_zero.mp none] at m
    exact notMem_empty _ m
  have a3 : ¬3∣a := by
    rintro ⟨t,ha⟩
    have todd := (Nat.odd_mul.mp (ha ▸ od)).2
    have nine : 9∣2^a+1 := by
      rw [ha,pow_mul]
      exact (by decide : 9∣(2:ℕ)^3+1).trans (by simpa only [one_pow] using todd.nat_add_dvd_pow_add_pow (2^3) 1)
    exact (by decide : ¬IsUnit (3:ℕ)) (sq 3 (by simpa only [show 3*3=9 by decide] using nine))
  have witness (ℓ : ℕ) (hl : ℓ∈a.primeFactors) :
      q%3=2 ∧ ℓ%6=1 ∧ ∃ r∈S, r≠3 ∧ r%8=3 ∧ r∣2^ℓ+1 ∧ q∣1+r ∧ orderOf (-2 : ZMod r)=ℓ := by
    have lp := Nat.prime_of_mem_primeFactors hl
    obtain ⟨b,hb⟩ := Nat.dvd_of_mem_primeFactors hl
    obtain ⟨odd,ob⟩ := Nat.odd_mul.mp (hb ▸ od)
    have l2 : ℓ≠2 := fun e => (by decide : ¬Odd (2:ℕ)) (e ▸ odd)
    have l3 : ℓ≠3 := fun e => a3 (e ▸ Nat.dvd_of_mem_primeFactors hl)
    have l5 : 5≤ℓ := Nat.Prime.five_le_of_ne_two_of_ne_three lp l2 l3
    obtain ⟨r,rp,r3,r8,rl,ord⟩ := seed_witness lp l5
    have old : 2^ℓ+1∣2^a+1 := by rw [hb,pow_mul]; simpa using ob.nat_add_dvd_pow_add_pow (2^ℓ) 1
    have ell1 : ℓ%6=1 := by
      by_contra hi
      have nd3 : ¬3∣ℓ := fun v => l3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three lp).mp v).symm
      have lone := Nat.odd_iff.mp odd
      have ll : ℓ=6*(ℓ/6)+5 := by omega
      have zz : 2^ℓ ≡ 5 [MOD 9] := by
        calc
          2^ℓ = (2^6)^(ℓ/6)*2^5 := by conv_lhs => rw [ll,pow_add,pow_mul]
          _ ≡ 1^(ℓ/6)*5 [MOD 9] := ((by decide : 2^6 ≡ 1 [MOD 9]).pow _).mul (by decide)
          _ = 5 := by simp
      change 2^ℓ % 9 = 5 % 9 at zz
      obtain ⟨m,hm⟩ := (show 3∣2^ℓ+1 by simpa using odd.nat_add_dvd_pow_add_pow 2 1)
      obtain ⟨v,vp,vm,v3⟩ := prime_two_mod_three (show m%3=2 by omega)
      have vd : v∣2^ℓ+1 := hm ▸ vm.trans (dvd_mul_left ..)
      exact good v (SinkFlow.membership vp pr ((vd.trans old).trans seed)) v3
    have rs := SinkFlow.membership rp pr ((rl.trans old).trans seed)
    have r1 : r%3=1 := by
      have n3 := good r rs
      have no : ¬3∣r := fun f => r3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp f).symm
      omega
    have four : 4∣1+r := by omega
    obtain ⟨m,hm⟩ := four
    have m2 : m%3=2 := by omega
    obtain ⟨t,tp,tm,t3⟩ := prime_two_mod_three m2
    have tr : t∣1+r := hm ▸ tm.trans (dvd_mul_left ..)
    have t2 : t≠2 := by rintro rfl; omega
    have tbound := (tr.trans (dvd_prod_of_mem (fun s : ℕ => 1+s) rs)).mul_left (2^a+1)
    rw [bal] at tbound
    have outside : ¬t∣∏s∈S,s := fun dv => good t (SinkFlow.membership tp pr dv) t3
    have no2 : ¬t∣2^h := fun dv => t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow dv))
    have tq : t=q := (Nat.prime_dvd_prime_iff_eq tp qp).mp (tp.dvd_of_dvd_pow
      ((tp.dvd_mul.mp ((tp.dvd_mul.mp tbound).resolve_right outside)).resolve_left no2))
    exact ⟨tq ▸ t3,ell1,r,rs,r3,r8,rl,tq ▸ tr,ord⟩
  obtain ⟨ℓ,lp,dl⟩ := Nat.exists_prime_and_dvd (by omega : a≠1)
  have qm := (witness ℓ (Nat.mem_primeFactors.mpr ⟨lp,dl,by omega⟩)).1
  have cap := SinkFlow.balance qp (by positivity) pr bal qp q2
  simp [nq] at cap
  have bounds := SinkFlow.sources (S:=S) qp
  let R := S.filter (fun r => q∣1+r)
  have count : a.primeFactors.card ≤ R.card := by
    let rank (r : ℕ) := orderOf (-2 : ZMod r)
    apply (card_le_card (t:=R.image rank) ?_).trans card_image_le
    intro l hl
    obtain ⟨r,rs,_,_,_,qr,ord⟩ := (witness l hl).2.2
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨rs,qr⟩,ord⟩
  refine ⟨qm,?_,fun l hl => (witness l hl).2⟩
  change _ ≤ (S.filter (fun r => q∣1+r)).card at count
  omega
end OddCertificates

namespace OddCertificates
theorem rigid {q ℓ P Q : ℕ} {S : Finset ℕ} (qp : q.Prime) (q2 : q≠2) (pr : ∀r∈S,r.Prime)
    (pP : P.Prime) (pQ : Q.Prime) (s : 2^ℓ+1=3*P) (t : 1+P=2^2*Q)
    (wit : ∃ r∈S, r≠3 ∧ r%8=3 ∧ r∣2^ℓ+1 ∧ q∣1+r ∧ orderOf (-2 : ZMod r)=ℓ) : q=Q := by
  obtain ⟨r,rs,r3,_,rf,rq,_⟩ := wit
  have rp := pr r rs
  rw [s] at rf
  have rP := (Nat.prime_dvd_prime_iff_eq rp pP).mp ((rp.dvd_mul.mp rf).resolve_left (fun div =>
    r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp div)))
  rw [rP,t] at rq
  exact (Nat.prime_dvd_prime_iff_eq qp pQ).mp ((qp.dvd_mul.mp rq).resolve_left (fun div =>
    q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow div))))
end OddCertificates

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1_H3_R1
open scoped BigOperators

/-- Even exponents and the unique source of 3 when the sink differs from 3. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | Even a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (∑ p ∈ S', (1 + p).factorization 2) = a + 1 - k₀ ∧
        (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * (∏ p ∈ S', p) ∧
        (∀ p ∈ S', 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p) ∧
        (q ≠ 3 → 3 ∈ S' ∧ ∃ k d r : ℕ, 0 < k ∧ Odd d ∧ a = 2^k*d ∧ r ∈ S' ∧
          r ∣ 2^(2^k)+1 ∧ r%3=2 ∧ (1+r).factorization 3=1 ∧ ∀ t∈S', t%3=2 → t=r)}.Finite

/-- Odd exponents with distinct certified suppliers to q. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (∑ p ∈ S', (1 + p).factorization 2) = a + 1 - k₀ ∧
        (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * (∏ p ∈ S', p) ∧
        (∀ p ∈ S', 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p) ∧
        q%3=2 ∧ a.primeFactors.card ≤ j ∧ (7∣a → q=11) ∧ (13∣a → q=683) ∧
        (19∣a → q=43691) ∧ ∀ ℓ∈a.primeFactors, ℓ%6=1 ∧ ∃ r∈S', r≠3 ∧ r%8=3 ∧
          r∣2^ℓ+1 ∧ q∣1+r ∧ orderOf (-2 : ZMod r)=ℓ}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1.H3 := by
  intro even odd q k₀ j qp q2 hk hj ht
  refine ((even q k₀ j qp q2 hk hj ht).union (odd q k₀ j qp q2 hk hj ht)).subset ?_
  intro a ha
  obtain ⟨ak,noq,sq,S,len,ub,ps,seed,qd,bal,two,parts,small⟩ := ha
  have pr (p : ℕ) (hp : p∈S) := (ps p hp).1
  have qs : q∉S := fun h => (ps q h).2.2 rfl
  rcases Nat.even_or_odd a with ev|od
  · apply Or.inl
    refine ⟨ev,ak,noq,sq,S,len,ub,ps,seed,qd,bal,two,parts,small,?_⟩
    intro q3
    exact OddCertificates.even_constraints ev (by omega) qp q3 pr seed bal
  · apply Or.inr
    obtain ⟨qmod,count,cert⟩ := OddCertificates.odd_constraints od (by omega) qp q2 pr qs noq sq seed bal
    have factor {ℓ : ℕ} (lp : ℓ.Prime) (dv : ℓ∣a) :=
      (cert ℓ (Nat.mem_primeFactors.mpr ⟨lp,dv,by omega⟩)).2
    refine ⟨od,ak,noq,sq,S,len,ub,ps,seed,qd,bal,two,parts,small,qmod,count,?_,?_,?_,cert⟩
    · intro div
      exact OddCertificates.rigid (P:=43) qp q2 pr (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (factor (by decide : Nat.Prime 7) div)
    · intro div
      exact OddCertificates.rigid (P:=2731) qp q2 pr (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (factor (by decide : Nat.Prime 13) div)
    · intro div
      exact OddCertificates.rigid (P:=174763) qp q2 pr (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (factor (by decide : Nat.Prime 19) div)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1_H3_R1
