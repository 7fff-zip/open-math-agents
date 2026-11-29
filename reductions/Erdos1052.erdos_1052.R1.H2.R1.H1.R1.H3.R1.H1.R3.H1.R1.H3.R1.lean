import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
Refine the simple largest successor in the cubic binary factor branch.
Each cubic prime r other than three has an odd order for -2, with
exactly one more factor of three than m. The r-valuation of the binary
seed is the valuation in the base-two Fermat difference plus v_r(m).
A simple r consumes exactly one copy, so r does not divide m and its
Fermat difference has valuation one. The three reserved sources give
an exact lower bound on the ternary budget.

The residual cases distinguish r+1=2q, r+1=4q and a remaining odd
factor. The first two cases give different congruences on q and
different valuations for the supplied factor q+1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1_H3_R1

private lemma root_of_cubic {m r : ℕ} (mo : Odd m) (rp : r.Prime) (r3 : r≠3)
    (root : r ∣ 2^m*(2^m-1)+1) :
    r≠2 ∧ (-(2:ZMod r))≠0 ∧ orderOf ((-(2:ZMod r))^m)=3 := by
  let : Fact r.Prime := ⟨rp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have r2 : r≠2 := by
    intro e
    subst r
    have hf := (dvd_pow_self 2 mo.pos.ne').mul_right (2^m-1)
    omega
  have nz : (-(2:ZMod r))≠0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using neg_eq_zero.mp h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
  let x : ZMod r := 2^m
  have power : 1≤(2:ℕ)^m := Nat.pow_pos (by decide)
  have rootZ := (ZMod.natCast_eq_zero_iff _ r).mpr root
  push_cast [Nat.cast_sub power] at rootZ
  change x*(x-1)+1=0 at rootZ
  refine ⟨r2,nz,?_⟩
  rw [mo.neg_pow]
  change orderOf (-x)=3
  apply orderOf_eq_prime
  · linear_combination -(x+1)*rootZ
  · intro h
    have h1 : x = -1 := by linear_combination -h
    rw [h1] at rootZ
    have h3 : (3 : ZMod r)=0 := by linear_combination rootZ
    have dv := (ZMod.natCast_eq_zero_iff 3 r).mp h3
    exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp dv)

/-- The odd order of -2 contains precisely one more factor of 3 than m. -/
theorem cubic_order {m r : ℕ} (mo : Odd m) (rp : r.Prime) (r3 : r≠3)
    (root : r ∣ 2^m*(2^m-1)+1) :
    let d := orderOf (-(2:ZMod r))
    d∣3*m ∧ Odd d ∧ 2*d∣r-1 ∧ d.factorization 3=m.factorization 3+1 := by
  let : Fact r.Prime := ⟨rp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro d
  obtain ⟨r2,nz,ord⟩ := root_of_cubic mo rp r3 root
  let z := -(2:ZMod r)
  have z3 : (z^m)^3=1 := ord ▸ pow_orderOf_eq_one _
  have znon : z^m≠1 := by
    intro e
    change orderOf (z^m)=3 at ord
    rw [e,orderOf_one] at ord
    omega
  have ddiv : d∣3*m := orderOf_dvd_of_pow_eq_one (by rw [mul_comm 3,pow_mul]; exact z3)
  have dOdd : Odd d := ((by decide : Odd 3).mul mo).of_dvd_nat ddiv
  have od : d∣r-1 := ZMod.orderOf_dvd_card_sub_one nz
  have rOdd := rp.odd_of_ne_two r2
  have ev : 2∣r-1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp rOdd; omega)
  have double := (Nat.coprime_two_left.mpr dOdd).mul_dvd_of_dvd_of_dvd ev od
  let h := m.factorization 3
  let s := ordCompl[3] m
  let y := z^s
  have hs : 3^h*s=m := Nat.ordProj_mul_ordCompl_eq_self m 3
  have split : y^(3^h)=z^m := by dsimp only [y]; rw [←pow_mul,mul_comm s,hs]
  have full : y^(3^(h+1))=1 := by rw [pow_succ,pow_mul,split]; exact z3
  have orderY : orderOf y=3^(h+1) :=
    orderOf_eq_prime_pow (fun e => znon (split ▸ e)) full
  have dv := orderOf_pow_dvd (x:=z) s
  change orderOf y∣d at dv
  rw [orderY] at dv
  have low := (Nat.prime_three.pow_dvd_iff_le_factorization dOdd.pos.ne').mp dv
  have high := (Nat.factorization_le_iff_dvd dOdd.pos.ne'
    (Nat.mul_ne_zero (by decide : 3≠0) mo.pos.ne')).mpr ddiv 3
  rw [Nat.factorization_mul (by decide : 3≠0) mo.pos.ne',
    Finsupp.add_apply,Nat.prime_three.factorization_self] at high
  exact ⟨ddiv,dOdd,double,by dsimp [h] at low; omega⟩

/-- Each nonexceptional cubic root is one modulo the complete ternary layer. -/
theorem ternary_order_divisor {m r : ℕ} (mo : Odd m) (rp : r.Prime) (r3 : r≠3)
    (root : r ∣ 2^m*(2^m-1)+1) : 2*3^(m.factorization 3+1)∣r-1 := by
  have h := cubic_order mo rp r3 root
  dsimp only at h
  have d := Nat.ordProj_dvd (orderOf (-(2:ZMod r))) 3
  rw [h.2.2.2] at d
  exact (mul_dvd_mul (dvd_refl 2) d).trans h.2.2.1

/-- The cubic portion has exactly one factor of three, at all odd m. -/
theorem cubic_three_exact {m : ℕ} (mo : Odd m) :
    (2^(3*m)+1).factorization 3 = m.factorization 3+2 ∧
    (2^m*(2^m-1)+1).factorization 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have npos := mo.pos.ne'
  have aOdd : Odd (3*m) := (by decide : Odd 3).mul mo
  have aux (a : ℕ) (ho : Odd a) :
      (2^a+1).factorization 3 = 1+a.factorization 3 := by
    have h := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1)
      (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) ho
    simpa only [one_pow,←Nat.factorization_def _ Nat.prime_three,
      Nat.reduceAdd,Nat.prime_three.factorization_self] using h
  have seed := aux (3*m) aOdd
  rw [Nat.factorization_mul (by decide : 3≠0) npos,
    Finsupp.add_apply,Nat.prime_three.factorization_self] at seed
  have cub (x : ℕ) (xp : 1≤x) : (x+1)*(x*(x-1)+1) = x^3+1 := by
    rw [←Nat.cast_inj (R:=ℤ)]
    push_cast [Nat.cast_sub xp]
    ring
  have eq : (2^m+1)*(2^m*(2^m-1)+1) = 2^(3*m)+1 := by
    rw [cub _ (Nat.pow_pos (by decide)),←pow_mul,mul_comm m]
  have e := congrArg (fun t : ℕ => t.factorization 3) eq
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,aux m mo,seed] at e
  exact ⟨by omega,by omega⟩

private lemma not_dvd_predecessor {r : ℕ} (rp : r.Prime) : ¬r∣r-1 := by
  intro h
  have rp2 := rp.two_le
  have bound := Nat.le_of_dvd (by omega : 0<r-1) h
  omega

private lemma not_dvd_two_pow {r d : ℕ} (rp : r.Prime) (r2 : r≠2) : ¬r∣2^d :=
  fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))

private lemma seed_of_order {r d : ℕ} (do_ : Odd d)
    (ord : orderOf (-(2:ZMod r))=d) : r∣2^d+1 := by
  have z := pow_orderOf_eq_one (x:=-(2:ZMod r))
  rw [ord,do_.neg_pow] at z
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  push_cast
  linear_combination -z

/-- The shifted binary valuation equals the Fermat-quotient valuation plus
the r-part of the exponent m, for every cubic prime r other than three. -/
theorem cubic_valuation {m r : ℕ} (mo : Odd m) (rp : r.Prime) (r3 : r≠3)
    (root : r∣2^m*(2^m-1)+1) :
    (2^(3*m)+1).factorization r =
      (2^(r-1)-1).factorization r+m.factorization r ∧
      r∣2^(3*m)+1 := by
  let : Fact r.Prime := ⟨rp⟩
  have r2 : r≠2 := by
    intro e
    subst r
    have h := (dvd_pow_self 2 mo.pos.ne').mul_right (2^m-1)
    omega
  have rOdd := rp.odd_of_ne_two r2
  let d := orderOf (-(2:ZMod r))
  obtain ⟨dd,do_,dr,_⟩ := cubic_order mo rp r3 root
  change d∣3*m at dd
  change Odd d at do_
  change 2*d∣r-1 at dr
  have notd : ¬r∣d := fun h => not_dvd_predecessor rp (h.trans ((dvd_mul_left d 2).trans dr))
  have init : r∣2^d+1 := seed_of_order do_ rfl
  obtain ⟨k,hk⟩ := dd
  have ko := (Nat.odd_mul.mp (hk ▸ (show Odd (3*m) from (by decide : Odd 3).mul mo))).2
  have up := padicValNat.pow_add_pow (p:=r) (x:=(2:ℕ)^d) (y:=1)
    rOdd init (not_dvd_two_pow rp r2) ko
  simp only [one_pow,←pow_mul,←hk,←Nat.factorization_def _ rp] at up
  have r3nd : ¬r∣3 := fun h => r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp h)
  have exp : k.factorization r=m.factorization r := by
    have e := congrArg (fun z : ℕ => z.factorization r) hk
    rw [Nat.factorization_mul (by decide : 3≠0) mo.pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd r3nd,zero_add,
      Nat.factorization_mul do_.pos.ne' ko.pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd notd,zero_add] at e
    exact e.symm
  have odds : r∣2^(3*m)+1 := by
    have pos := rp.factorization_pos_of_dvd (by positivity : 2^d+1≠0) init
    exact Nat.dvd_of_factorization_pos (by omega : (2^(3*m)+1).factorization r ≠ 0)
  obtain ⟨j,hj⟩ := dr
  have jp : j≠0 := by
    intro e
    rw [e,mul_zero] at hj
    have := rp.two_le
    omega
  have jnd : ¬r∣j := fun h => not_dvd_predecessor rp (hj ▸ h.mul_left (2*d))
  have dPow : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) do_.pos.ne'
  have base : (2:ℕ)^(2*d)-1 = (2^d+1)*(2^d-1) := by
    rw [mul_comm 2,pow_mul]
    rw [←Nat.cast_inj (R:=ℤ)]
    push_cast [Nat.cast_sub (by omega : 1≤(2:ℕ)^d),
      Nat.cast_sub (by nlinarith only [dPow] : 1≤((2:ℕ)^d)^2)]
    ring
  have hsub : r∣2^(2*d)-1 := by rw [base]; exact init.mul_right _
  have baseGt : 1 < (2:ℕ)^(2*d) := one_lt_pow₀ (by decide) (by have := do_.pos; omega)
  have lte := padicValNat.pow_sub_pow (p:=r) (x:=(2:ℕ)^(2*d)) (y:=1)
    rOdd baseGt hsub (not_dvd_two_pow rp r2) jp
  simp only [one_pow,←pow_mul,←hj,←Nat.factorization_def _ rp,
    Nat.factorization_eq_zero_of_not_dvd jnd,add_zero] at lte
  have noSub : ¬r∣(2:ℕ)^d-1 := by
    intro h
    have dEq : 2^d+1 = ((2:ℕ)^d-1)+2 := by omega
    rw [dEq] at init
    have d2 : r∣2 := by simpa using Nat.dvd_sub init h
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d2)
  rw [base,Nat.factorization_mul (by positivity) (by omega),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd noSub,add_zero] at lte
  exact ⟨by rw [up,lte,exp],odds⟩

/-- A simple cubic root in the ambient number occurs once in the Fermat
difference and cannot divide m. -/
theorem simple_cubic_root {m r n : ℕ} (mo : Odd m) (rp : r.Prime)
    (r2 : r≠2) (r3 : r≠3) (root : r∣2^m*(2^m-1)+1)
    (n0 : n≠0) (single : n.factorization r=1) (seed : 2^(3*m)+1∣2*n) :
    ¬r∣m ∧ (2^(r-1)-1).factorization r = 1 := by
  obtain ⟨valuation,rootSeed⟩ := cubic_valuation mo rp r3 root
  have cap := (Nat.factorization_le_iff_dvd (by positivity) (by positivity : 2*n≠0)).mpr seed r
  have noTwo : ¬r∣2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  rw [Nat.factorization_mul (by decide) n0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd noTwo,zero_add,single] at cap
  have shift := rp.factorization_pos_of_dvd (by positivity) rootSeed
  have rp1 : r-1≠0 := by have := rp.two_le; omega
  have cast : (2:ZMod r)≠0 := by
    intro h
    exact noTwo ((ZMod.natCast_eq_zero_iff 2 r).mp h)
  let : Fact r.Prime := ⟨rp⟩
  have fermat : r∣2^(r-1)-1 := by
    have z := ZMod.pow_card_sub_one_eq_one cast
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    have floor : 1≤(2:ℕ)^(r-1) := Nat.pow_pos (by decide)
    push_cast [Nat.cast_sub floor]
    linear_combination z
  have pos := rp.factorization_pos_of_dvd
    (Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) rp1)) fermat
  have zero : m.factorization r=0 := by omega
  exact ⟨fun h => (by have := rp.factorization_pos_of_dvd mo.pos.ne' h; omega),by omega⟩

private lemma valuation_at_power {p n a : ℕ} (prime : p.Prime) (n0 : n≠0)
    (h : p^a ∣ n) (h' : ¬p^(a+1)∣n) : n.factorization p=a := by
  have lower := (prime.pow_dvd_iff_le_factorization n0).mp h
  have upper : n.factorization p < a+1 :=
    lt_of_not_ge (fun b => h' ((prime.pow_dvd_iff_le_factorization n0).mpr b))
  exact le_antisymm (Nat.lt_succ_iff.mp upper) lower

private lemma successor_not_three {r : ℕ} (rclass : r%24=1 ∨ r%24=19) : ¬3∣r+1 := by
  intro h
  omega

/-- The full binary component of r+1 is two or four in the two cubic classes. -/
theorem successor_two_power {r : ℕ} (rclass : r%24=1 ∨ r%24=19) :
    (r+1).factorization 2 = if r%24=1 then 1 else 2 := by
  rcases rclass with c|c
  · rw [if_pos c]
    refine valuation_at_power Nat.prime_two (by omega) ?_ ?_
    · exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
    · intro h
      change 4 ∣ r+1 at h
      omega
  · rw [if_neg (by omega)]
    refine valuation_at_power Nat.prime_two (by omega) ?_ ?_
    · exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
    · intro h
      change 8 ∣ r+1 at h
      omega

/-- Exact budget available to the ternary valuation after the three reserved sources. -/
theorem ternary_budget_from_supply {n m r q : ℕ} (n0 : n≠0) (mo : Odd m)
    (rclass : r%24=1 ∨ r%24=19)
    (reserve : (2^(3*m)+1)*(r+1)*(q+1)∣2*n) :
    m.factorization 3+2+(q+1).factorization 3 ≤ n.factorization 3 := by
  have ev := (Nat.factorization_le_iff_dvd (by positivity)
    (Nat.mul_ne_zero (by decide) n0)).mpr reserve 3
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      (cubic_three_exact mo).1, Nat.factorization_eq_zero_of_not_dvd (successor_not_three rclass),
      add_zero,
      Nat.factorization_mul (by decide : (2:ℕ)≠0) n0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at ev
  exact ev

/-- Split the simple successor q according to the remaining odd part of r+1. -/
theorem successor_cases {h r q : ℕ} (rclass : r%24=1 ∨ r%24=19) (prime : q.Prime)
    (ql : 5≤q) (qdiv : q∣r+1) (q1 : (r+1).factorization q=1)
    (ord : 2*3^(h+1)∣r-1) :
    (r+1=2*q ∧ 3^(h+1)∣q-1 ∧ (q+1).factorization 3=0) ∨
    (r+1=4*q ∧ 3^(h+1)∣2*q-1 ∧ 3∣q+1 ∧
      (1≤h → (q+1).factorization 3=1)) ∨
    ∃ t : ℕ, 5≤t ∧ Odd t ∧ ¬3∣t ∧ ¬q∣t ∧
      r+1=(if r%24=1 then 2 else 4)*q*t := by
  let b : ℕ := if r%24=1 then 1 else 2
  have binary : (r+1).factorization 2=b := successor_two_power rclass
  have twoDiv : 2^b∣r+1 := binary ▸ Nat.ordProj_dvd (r+1) 2
  have cop := ((Nat.coprime_primes Nat.prime_two prime).mpr (by omega)).pow_left b
  obtain ⟨t,shape⟩ := cop.mul_dvd_of_dvd_of_dvd twoDiv qdiv
  have tp : 0<t := by
    by_contra! h
    simp [show t=0 by omega] at shape
  have qb : ¬q∣t := by
    intro h
    have square : q^2∣r+1 := by
      rw [shape,pow_two,mul_assoc]
      exact (mul_dvd_mul (dvd_refl q) h).mul_left _
    have z := (prime.pow_dvd_iff_le_factorization (by omega)).mp square
    omega
  have tn : ¬3∣t := fun h => successor_not_three rclass (shape ▸ h.mul_left _)
  have t2 : ¬2∣t := by
    intro h
    have bigger : 2^(b+1)∣r+1 := by
      rw [shape,mul_assoc,pow_succ]
      exact mul_dvd_mul (dvd_refl (2^b)) (h.mul_left q)
    have impossible := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp bigger
    omega
  have want : (3^(h+1)).Coprime 2 :=
    ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_left _
  have d3 : 3∣3^(h+1) := dvd_pow_self 3 (by omega)
  by_cases small : t=1
  · rw [small,mul_one] at shape
    rcases rclass with rc|rc
    · have rr : r+1=2*q := by simpa [b,rc] using shape
      have eq : r-1=2*(q-1) := by omega
      have big : 3^(h+1)∣q-1 := want.dvd_of_dvd_mul_left (eq ▸ (dvd_mul_left _ _).trans ord)
      have q3 := d3.trans big
      have no : ¬3∣q+1 := by intro d; omega
      exact Or.inl ⟨rr,big,Nat.factorization_eq_zero_of_not_dvd no⟩
    · have rr : r+1=4*q := by simpa [b,show r%24≠1 by omega] using shape
      have eq : r-1=2*(2*q-1) := by omega
      have big : 3^(h+1)∣2*q-1 := want.dvd_of_dvd_mul_left (eq ▸ (dvd_mul_left _ _).trans ord)
      have q3 := d3.trans big
      have has : 3∣q+1 := Nat.dvd_of_mod_eq_zero (by omega)
      refine Or.inr (Or.inl ⟨rr,big,has,?_⟩)
      intro hh
      have q9 := (show 9∣3^(h+1) from pow_dvd_pow 3 (by omega : 2≤h+1)).trans big
      refine valuation_at_power Nat.prime_three (by omega) (by simpa using has) ?_
      intro d
      change 9∣q+1 at d
      omega
  have to_ : Odd t := Nat.not_even_iff_odd.mp (fun ev => t2 ev.two_dvd)
  have five : 5≤t := by
    have parity := Nat.odd_iff.mp to_
    omega
  have twoPow : 2^b=if r%24=1 then 2 else 4 := by by_cases c : r%24=1 <;> simp [b,c]
  exact Or.inr (Or.inr ⟨t,five,to_,tn,qb,by rwa [←twoPow]⟩)

/-- The successor r+1 has binary component two and no odd part besides q. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q → n.factorization q = 1 →
        (r + 1).factorization q = 1 →
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) →
        ¬ q ∣ 2 ^ (3 * m) + 1 →
        (2 ^ (3 * m) + 1) * (r + 1) * (q + 1) ∣ 2 * n →
        2*3^(m.factorization 3+1) ∣ r-1 →
        (¬r ∣ m) → (2^(r-1)-1).factorization r = 1 →
        m.factorization 3+2+(q+1).factorization 3 ≤ n.factorization 3 →
        r+1=2*q → 3^(m.factorization 3+1) ∣ q-1 → (q+1).factorization 3=0 → q ≤ K

/-- The successor r+1 has binary component four and no odd part besides q. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q → n.factorization q = 1 →
        (r + 1).factorization q = 1 →
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) →
        ¬ q ∣ 2 ^ (3 * m) + 1 →
        (2 ^ (3 * m) + 1) * (r + 1) * (q + 1) ∣ 2 * n →
        2*3^(m.factorization 3+1) ∣ r-1 →
        (¬r ∣ m) → (2^(r-1)-1).factorization r = 1 →
        m.factorization 3+2+(q+1).factorization 3 ≤ n.factorization 3 →
        r+1=4*q → 3^(m.factorization 3+1) ∣ 2*q-1 → 3 ∣ q+1 →
        (1 ≤ m.factorization 3 → (q + 1).factorization 3 = 1) → q ≤ K

/-- The successor r+1 contains another odd prime component. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q → n.factorization q = 1 →
        (r + 1).factorization q = 1 →
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) →
        ¬ q ∣ 2 ^ (3 * m) + 1 →
        (2 ^ (3 * m) + 1) * (r + 1) * (q + 1) ∣ 2 * n →
        2*3^(m.factorization 3+1) ∣ r-1 →
        (¬r ∣ m) → (2^(r-1)-1).factorization r = 1 →
        m.factorization 3+2+(q+1).factorization 3 ≤ n.factorization 3 →
        (∃ t : ℕ, 5≤t ∧ Odd t ∧ (¬3∣t) ∧ (¬q∣t) ∧
          r+1=(if r%24=1 then 2 else 4)*q*t) → q ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max A (max B D),?_⟩
  intro n m hn mo ha repeated
  dsimp only
  intro witness r rm largest rc simple q qm q5 qsimp vq qlargest qfree reserve
  have rp := Nat.prime_of_mem_primeFactors rm
  have rd := Nat.dvd_of_mem_primeFactors rm
  have qp := Nat.prime_of_mem_primeFactors qm
  have qd := Nat.dvd_of_mem_primeFactors qm
  have r2 : r≠2 := by omega
  have r3 : r≠3 := by omega
  have seed : 2^(3*m)+1 ∣ 2*n :=
    (dvd_mul_right _ (r+1)).trans ((dvd_mul_right _ (q+1)).trans reserve)
  have power := ternary_order_divisor mo rp r3 rd
  obtain ⟨fresh,ordinary⟩ := simple_cubic_root mo rp r2 r3 rd hn.2.ne' simple seed
  have budget := ternary_budget_from_supply hn.2.ne' mo rc reserve
  rcases successor_cases rc qp q5 qd vq power with one|two|many
  · obtain ⟨shape,divisor,zero⟩ := one
    exact (hA n m hn mo ha repeated witness r rm largest rc simple q qm q5 qsimp vq qlargest qfree
      reserve power fresh ordinary budget shape divisor zero).trans (le_max_left _ _)
  · obtain ⟨shape,divisor,three,valuation⟩ := two
    exact (hB n m hn mo ha repeated witness r rm largest rc simple q qm q5 qsimp vq qlargest qfree
      reserve power fresh ordinary budget shape divisor three valuation).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD n m hn mo ha repeated witness r rm largest rc simple q qm q5 qsimp vq qlargest qfree
      reserve power fresh ordinary budget many).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1_H3_R1
