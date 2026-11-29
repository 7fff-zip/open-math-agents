import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# Prime divisors of the Mersenne predecessor at large odd depth

At a prime ell dividing 2^s-1 above the fixed core and 5,
the whole integer (2^ell+1)/3
is a squarefree product of support primes of order ell for -2. Their
residues are 1 or 19 modulo 24. At least one has residue 19, and each
such prime consumes a factor of the fixed core in its own successor.
Distinct indices have distinct witnesses because the orders differ.
Thus 5^m is at most c for m large primes of 2^s-1. For every t^e
dividing s with t prime, there are e distinct orders of 2 at primes
of 2^s-1. Together these facts bound prime multiplicities in s.
Consequently a sufficiently large depth has a prime divisor t above
any fixed cutoff, and an index ell with ord_ell(2)=t.

When the quotient is prime, its successor is 4(2^(ell-2)+1)/3.
Every prime r congruent to 5 modulo 6 dividing ell-2 is then an order
of -2 at a core prime. The two outstanding estimates concern large
prime and composite quotients, respectively.

The local residue, balance and order arguments below use KevinBigham's
parent reduction (#62988), including its prime-power witness.
-/

-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

private lemma paid_outside_support {a c u q x : ℕ} {S : Finset ℕ}
    (primes : ∀ s ∈ S, s.Prime) (hx : x ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (prime : q.Prime) (q2 : q ≠ 2) (outside : q ∉ S) (div : q ∣ 1+x) : q ∣ c := by
  have rhs := (div.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hx)).mul_left u
  rw [bal] at rhs
  have notTwo : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have notS : ¬q ∣ ∏ s ∈ S, s := by
    intro h
    obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
    exact outside (((Nat.prime_dvd_prime_iff_eq prime (primes s hs)).mp hd).symm ▸ hs)
  exact (prime.dvd_mul.mp ((prime.dvd_mul.mp ((prime.dvd_mul.mp rhs).resolve_right notS)).resolve_left notTwo)).resolve_left
    (fun h => notTwo (prime.dvd_of_dvd_pow h))

private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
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

private lemma order_neg_two {p ℓ : ℕ} (hp : p.Prime) (p3 : p≠3) (hl : ℓ.Prime)
    (odd : Odd ℓ) (div : p ∣ 2^ℓ+1) : orderOf (-2 : ZMod p)=ℓ := by
  have cd := (ZMod.natCast_eq_zero_iff (2^ℓ+1) p).mpr div
  push_cast at cd
  have po : (-2 : ZMod p)^ℓ=1 := by
    rw [odd.neg_pow]
    linear_combination -cd
  have neOne : (-2 : ZMod p) ≠ 1 := by
    intro eq
    have z : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -eq
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp z))
  exact ((Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one po)).resolve_left
    (fun h => neOne (orderOf_eq_one_iff.mp h))

private lemma prime_not_one_mod_eight {n : ℕ} (nz : n ≠ 0) (res : n%8 ≠ 1) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%8 ≠ 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,res⟩
  | mul x y ihx ihy =>
    by_cases hx : x%8=1
    · have hy : y%8 ≠ 1 := by
        intro h
        exact res (by rw [Nat.mul_mod,hx,h])
      obtain ⟨p,hp,hd,hm⟩ := ihy (right_ne_zero_of_mul nz) hy
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := ihx (left_ne_zero_of_mul nz) hx
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩

private lemma next_core_prime {a k c u p : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (primes : ∀ s ∈ S, s.Prime)
    (onlySeed : ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hp : p.Prime) (p3 : p≠3) (mod8 : p%8=3) (div : p ∣ 1+(2^a+1)) (inside : p ∈ S) :
    ∃ q, q.Prime ∧ q∣c ∧ q≠2 ∧ q%3=2 ∧ q∣1+p := by
  have p2 : p≠2 := by omega
  have pMod : p%3 ≠ 0 := by
    intro zero
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero zero)).symm
  have pSmall : p < 2^a+1 := by
    have six : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    have pdbl := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two p2)).mul_dvd_of_dvd_of_dvd
      (show 2 ∣ 1+(2^a+1) by omega) div
    have hle := Nat.le_of_dvd (by positivity) pdbl
    have big := Nat.pow_le_pow_right (by decide : 0<2) ha
    omega
  have no3 := onlySeed p (Finset.mem_erase.mpr ⟨pSmall.ne,inside⟩)
  have mod3 : p%3=1 := by omega
  let m := (1+p)/4
  have form : 1+p=4*m := by dsimp [m]; omega
  have m2 : m%3=2 := by omega
  obtain ⟨q,hq,hqd,qres⟩ := prime_two_mod_three m2
  have q2 : q≠2 := by rintro rfl; omega
  have qle := Nat.le_of_dvd (show 0 < m by omega) hqd
  have qs : q < 2^a+1 := by omega
  have qout : q ∉ S := fun hin => (onlySeed q (Finset.mem_erase.mpr ⟨qs.ne,hin⟩)) (by omega)
  have dq : q ∣ 1+p := hqd.trans ⟨4,by omega⟩
  exact ⟨q,hq,paid_outside_support primes inside bal hq q2 qout dq,q2,qres,dq⟩

private theorem prime_level {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (prime : (2^(2^padicValNat 2 a)+1).Prime) (big : c < 2^(2^padicValNat 2 a)+1)
    (depth : 2 < padicValNat 2 a) :
    2^(2^padicValNat 2 a)+1 ∈ S ∧ 5≤2^padicValNat 2 a ∧
      0 < ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
  refine ⟨OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.seed_prime_mem ha hc hS bal prime (fun d => big.not_ge (Nat.le_of_dvd hc.pos d))
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha),?_,Finset.prod_pos (fun _ _ => by positivity)⟩
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ padicValNat 2 a by omega)
  omega

private theorem order_dvd {p r : ℕ} (hp : p.Prime) (p2 : p≠2)
    (order : orderOf (-2 : ZMod p) = r) : r ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [←order]
  apply ZMod.orderOf_dvd_card_sub_one
  apply neg_ne_zero.mpr
  exact fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))

private theorem odd_layer {r n : ℕ} (odd : Odd n) (dr : r∣n) : 2^r+1 ∣ 2^n+1 := by
  obtain ⟨j,rfl⟩ := dr
  have oj := (Nat.odd_mul.mp odd).2
  simpa only [one_pow,←pow_mul] using oj.nat_add_dvd_pow_add_pow (2^r) 1

private theorem three_two_power {ℓ : ℕ} (res : ℓ%6=1) : (2^ℓ : ℕ)%9=2 := by
  have eq : ℓ=6*(ℓ/6)+1 := by omega
  have me := ((by decide : (2^6 : ℕ) ≡ 1 [MOD 9]).pow (ℓ/6)).mul_right 2
  rw [show (2^6 : ℕ)^(ℓ/6)*2 = 2^ℓ by rw [←pow_mul,←pow_succ,←eq]] at me
  simpa [Nat.ModEq] using me

private theorem gcd_budget {c k u : ℕ} {S P : Finset ℕ} (hc : Odd c)
    (sub : P ⊆ S) (outs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^k*c)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*(2^k*c))*(∏ p ∈ S,p)) :
    (∏ p ∈ P, (1+p).gcd c) ∣ c := by
  let g := ∏ p ∈ P, (1+p).gcd c
  have cost : g ∣ ∏ p ∈ S,(1+p) := (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.gcd_dvd_left (1+p) c)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have cop : c.Coprime (2*2^k*∏ p ∈ S,p) := by
    have two := Nat.coprime_two_right.mpr hc
    apply (two.mul_right (two.pow_right k)).mul_right
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((outs p hp).1.coprime_iff_not_dvd.mpr (fun h => (outs p hp).2 (dvd_mul_of_dvd_right h _))).symm
  have copG : g.Coprime (2*2^k*∏ p ∈ S,p) := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p _ => cop.coprime_dvd_left (Nat.gcd_dvd_right (1+p) c)
  apply copG.dvd_of_dvd_mul_left
  have full := cost.mul_left u
  rw [bal] at full
  simpa only [mul_assoc,mul_comm,mul_left_comm] using full

/-- All the prime divisors of a large prime-index quotient have the same
order. Those in the class 19 modulo 24 draw on the same finite core. -/
theorem factor_layer {E a c u ℓ : ℕ} {S : Finset ℕ}
    (hc : Odd c) (nc : ¬3∣c) (bigE : 5≤E) (hu : 0<u)
    (memF : 2^E+1 ∈ S) (outs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (powers : ∀ q k : ℕ, q.Prime → q≠2 → 2≤k → q^k ∣ (2^E+1)+1 → q^k∣c)
    (hℓ : ℓ.Prime) (lar : max c 5 < ℓ) (div : ℓ ∣ E-1)
    (odd : Odd (E-1)) (res : ℓ%6=1) :
    let L := (2^ℓ+1)/3
    1<L ∧ Squarefree L ∧ L.primeFactors ⊆ S ∧
    (∀ p ∈ L.primeFactors, ℓ ∣ p-1 ∧ orderOf (-2 : ZMod p)=ℓ ∧
      (p%24=1 ∨ p%24=19) ∧ (p%24=19 →
        ∃ q ∈ c.primeFactors, q%3=2 ∧ q∣1+p)) ∧
    (∃ p ∈ L.primeFactors, p%24=19) ∧
    (∏ p ∈ L.primeFactors, (1+p).gcd c) ∣ c := by
  intro L
  have mod9 := three_two_power res
  have lePow := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤ℓ by omega)
  have form : 3*L=2^ℓ+1 := by dsimp [L]; omega
  have Lbig : 1<L := by norm_num at lePow; omega
  have eight : 8 ∣ 2^ℓ := pow_dvd_pow 2 (by omega : 3≤ℓ)
  have L8 : L%8=3 := by omega
  have d0 := odd_layer odd div
  have expo : 2^E=2^(E-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have Ldiv : L ∣ 1+(2^E+1) := by
    obtain ⟨j,hj⟩ := d0
    refine ⟨6*j,?_⟩
    rw [expo,←form] at *
    nlinarith only [hj]
  have primes := fun p hp => (outs p hp).1
  have only := (core_free bigE hc.pos hu primes memF nc bal).2.2.2
  have props {p : ℕ} (hp : p.Prime) (hd : p∣L) :
      ℓ ∣ p-1 ∧ orderOf (-2 : ZMod p)=ℓ ∧ ¬p∣c ∧ p ∈ S ∧
      (p%24=1 ∨ p%24=19) ∧
      (p%24=19 → ∃ q ∈ c.primeFactors, q%3=2 ∧ q∣1+p) := by
    have p2 : p≠2 := by rintro rfl; omega
    have p3 : p≠3 := by rintro rfl; omega
    have dh := hd.trans Ldiv
    have ord := order_neg_two hp p3 hℓ (show Odd ℓ from ⟨ℓ/2,by omega⟩)
      (hd.trans (form ▸ dvd_mul_left L 3))
    have step := order_dvd hp p2 ord
    have lsmall := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le; omega) step
    have out : ¬p∣c := fun h => by have := Nat.le_of_dvd hc.pos h; omega
    have hin : p∈S := by
      by_contra h
      exact out (paid_outside_support primes memF bal hp p2 h dh)
    have sep : p≠2^E+1 := by
      rintro rfl
      exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_refl _)).mp dh)
    have no3 := only p (Finset.mem_erase.mpr ⟨sep,hin⟩)
    have nr : ¬3∣p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have p8 := child_mod_eight bigE (primes _ memF) hp p2 dh
    have m3 : (p%24)%3=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣24)]; omega
    have m8 : (p%24)%8=1 ∨ (p%24)%8=3 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 8∣24)]
    have crt (v : ℕ) (h : v<24) (h3 : v%3=1) (h8 : v%8=1 ∨ v%8=3) :
        v=1 ∨ v=19 := by interval_cases v <;> norm_num at *
    refine ⟨step,ord,out,hin,crt _ (Nat.mod_lt _ (by decide)) m3 m8,?_⟩
    intro h
    obtain ⟨q,qp,qc,_,qr,dq⟩ := next_core_prime bigE primes only bal hp p3 (by rw [←Nat.mod_mod_of_dvd p (by decide : 8∣24),h]) dh hin
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qc,hc.pos.ne'⟩,qr,dq⟩
  have sub : L.primeFactors ⊆ S := fun p hp => (props (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)).2.2.2.1
  refine ⟨Lbig,?_,sub,?_,?_,gcd_budget hc sub outs bal⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp sq
    have hd := (dvd_mul_right p p).trans sq
    have o := (props hp hd).2.2.1
    apply o
    apply (dvd_pow_self p (by decide : 2≠0)).trans
    apply powers p 2 hp (by rintro rfl; omega) (by decide)
    simpa only [pow_two,Nat.add_comm 1] using sq.trans Ldiv
  · intro p hp
    obtain ⟨a,b,_,_,d,e⟩ := props (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨a,b,d,e⟩
  · obtain ⟨p,hp,hd,pm⟩ := prime_not_one_mod_eight (n:=L) (by omega) (by omega)
    have := (props hp hd).2.2.2.2.1
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,by omega⟩

/-- In a prime quotient, the shift exposes a second exponent, ell-2.
Its prime factors congruent to five modulo six belong to a fixed order list. -/
theorem shifted_orders {E a c u ℓ : ℕ} {S : Finset ℕ}
    (hc : Odd c) (nc : ¬3∣c) (bigE : 5≤E) (hu : 0<u) (memF : 2^E+1 ∈ S)
    (primes : ∀ p ∈ S, p.Prime)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (lmin : 5<ℓ) (div : ℓ ∣ E-1) (res : ℓ%6=1)
    (inside : (2^ℓ+1)/3 ∈ S) :
    ∀ r : ℕ, r.Prime → r%6=5 → r∣ℓ-2 →
      ∃ q ∈ c.primeFactors, q%3=2 ∧ orderOf (-2 : ZMod q)=r ∧ r∣q-1 := by
  intro r hr r5 dr
  have rm : r=6*(r/6)+5 := by omega
  have rp := (((by decide : (2^6 : ℕ) ≡ 1 [MOD 9]).pow (r/6)).mul (by decide : (2^5 : ℕ) ≡ 5 [MOD 9]))
  rw [←pow_mul,←pow_add,←rm,one_pow,one_mul] at rp
  change 2^r%9=5 at rp
  obtain ⟨q,hq,hdiv,qmod⟩ := prime_two_mod_three (n:=(2^r+1)/3) (by omega)
  have hd := hdiv.trans (Nat.div_dvd_of_dvd (by omega : 3∣2^r+1))
  have q2 : q≠2 := by rintro rfl; have := dvd_pow_self 2 hr.ne_zero; omega
  have q3 : q≠3 := by omega
  have ord := order_neg_two hq q3 hr (show Odd r from ⟨r/2,by omega⟩) hd
  have dx := hd.trans (odd_layer (show Odd (ℓ-2) from ⟨(ℓ-2)/2,by omega⟩) dr)
  let L := (2^ℓ+1)/3
  have rem := three_two_power res
  have eqL : 3*L=2^ℓ+1 := by dsimp [L]; omega
  have pow : 2^ℓ=2^(ℓ-2)*4 := by rw [show ℓ=ℓ-2+2 from by omega] at ⊢; simp only [Nat.add_sub_cancel,pow_add]; norm_num
  have mult : 3*(1+L)=(2^(ℓ-2)+1)*4 := by omega
  have dl : q ∣ 1+L := (hq.dvd_mul.mp (mult ▸ dvd_mul_of_dvd_left dx 4)).resolve_left
    (fun h => q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  have eBound := Nat.le_of_dvd (by omega : 0<E-1) div
  have pBound := Nat.pow_le_pow_right (by decide : 0<2) (show ℓ≤E by omega)
  have qBound := Nat.le_of_dvd (by omega : 0<1+L) dl
  have only := (core_free bigE hc.pos hu primes memF nc bal).2.2.2
  have out : q ∉ S := fun h => only q (Finset.mem_erase.mpr ⟨by omega,h⟩) (by omega)
  have cost := paid_outside_support primes inside bal hq q2 out dl
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,cost,hc.pos.ne'⟩,qmod,ord,order_dvd hq q2 ord⟩

private theorem two_factors {L : ℕ} (h : Squarefree L) (big : 1<L) (np : ¬L.Prime) :
    2≤L.primeFactors.card := by
  by_contra! few
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : L≠1)
  have mem := Nat.mem_primeFactors.mpr ⟨hp,hd,(by omega : L≠0)⟩
  have one : L.primeFactors={p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem,fun x hx => Finset.card_le_one.mp (by omega) x hx p mem⟩
  have eq := Nat.prod_primeFactors_of_squarefree h
  rw [one,Finset.prod_singleton] at eq
  exact np (eq ▸ hp)

/-- All large prime indices draw on a single core budget. Distinct indices
require distinct support primes because each index is an exact order. -/
theorem level_budget {c a u : ℕ} {S W : Finset ℕ}
    (hc : Odd c) (outs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (wit : ∀ ℓ ∈ W, ∃ p ∈ S, orderOf (-2 : ZMod p)=ℓ ∧ 5≤(1+p).gcd c) :
    5^W.card ≤ c := by
  classical
  let P := S.filter fun p => 5≤(1+p).gcd c
  have sub : W ⊆ P.image (fun p => orderOf (-2 : ZMod p)) := by
    intro ℓ hℓ
    obtain ⟨p,hp,eq,cost⟩ := wit ℓ hℓ
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,cost⟩,eq⟩
  have count := (Finset.card_le_card sub).trans Finset.card_image_le
  calc
    5^W.card ≤ 5^P.card := Nat.pow_le_pow_right (by decide) count
    _ = ∏ _ ∈ P, 5 := by simp
    _ ≤ ∏ p ∈ P, (1+p).gcd c := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ c := Nat.le_of_dvd hc.pos (gcd_budget hc (Finset.filter_subset _ _) outs bal)

private theorem residue_of_large {c n ℓ : ℕ} (hc : 0<c) (hl : ℓ.Prime)
    (large : max c 5<ℓ) (div : ℓ∣n)
    (filt : ∀ l : ℕ, l.Prime → l%6=5 → l∣n →
      ∃ q ∈ c.primeFactors, q%3=2 ∧ orderOf (-2 : ZMod q)=l) : ℓ%6=1 := by
  have nr : ¬3∣ℓ := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h
    omega
  obtain ⟨i,hi⟩ := hl.odd_of_ne_two (by omega)
  by_contra ne
  obtain ⟨q,hq,_,ho⟩ := filt ℓ hl (by omega) div
  let : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
  have le : orderOf (-2 : ZMod q) ≤ q := by simpa using orderOf_le_card_univ (x:=(-2 : ZMod q))
  have qc := Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors hq)
  omega

private theorem exact_witness {t : ℕ} (ht : t.Prime) (e : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^(t^(e+1))-1 ∧ t^(e+1) ∣ p-1 ∧ orderOf (2 : ZMod p)=t^(e+1) := by
  let b : ℕ := 2^(t^e)
  let g := ∑ i ∈ Finset.range t, b^i
  have bbig : 1<b := one_lt_pow' (by decide) (pow_ne_zero _ ht.ne_zero)
  have gb : b≤g := by
    simpa [g] using Finset.single_le_sum (f:=fun i : ℕ => b^i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr ht.one_lt)
  obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd (show g≠1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  have prod : g*(b-1) = 2^(t^(e+1))-1 := by
    rw [pow_succ t e, pow_mul]
    exact geom_sum_mul_of_one_le bbig.le _
  have dp : p ∣ 2^(t^(e+1))-1 := prod ▸ dvd_mul_of_dvd_left pg _
  have cast := (ZMod.natCast_eq_zero_iff _ p).mpr dp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1≤2^(t^(e+1))),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at cast
  have bigPow := sub_eq_zero.mp cast
  have distinct : p≠t := by
    rintro rfl
    rw [ZMod.pow_card_pow] at bigPow
    exact one_ne_zero (α := ZMod p) (by linear_combination bigPow)
  have prior : (2 : ZMod p)^(t^e) ≠ 1 := by
    intro one
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr pg
    change ((∑ i ∈ Finset.range t, b^i : ℕ) : ZMod p)=0 at z
    push_cast [b] at z
    simp [one] at z
    exact distinct ((Nat.prime_dvd_prime_iff_eq hp ht).mp ((ZMod.natCast_eq_zero_iff t p).mp z))
  obtain ⟨v,hv,ho⟩ := (Nat.dvd_prime_pow ht).mp (orderOf_dvd_of_pow_eq_one bigPow)
  have ve : v=e+1 := by
    by_contra ne
    exact prior (orderOf_dvd_iff_pow_eq_one.mp (ho ▸ pow_dvd_pow t (show v≤e by omega)))
  have two : (2 : ZMod p) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (pow_ne_zero _ ht.ne_zero)] at bigPow
    exact zero_ne_one bigPow
  have divides := ZMod.orderOf_dvd_card_sub_one two
  rw [ho,ve] at divides
  exact ⟨p,hp,dp,divides,ho.trans (congrArg (fun i => t^i) ve)⟩

/-- Each power of a given prime dividing the depth forces a different
prime order among the divisors of the Mersenne predecessor. -/
theorem multiplicity_bound {s t e : ℕ} (hs : 0<s) (ht : t.Prime) (de : t^e ∣ s) :
    e ≤ (2^s-1).primeFactors.card := by
  classical
  let P := (2^s-1).primeFactors
  let O := P.image (fun l => orderOf (2 : ZMod l))
  have inj : (Finset.range e).card ≤ O.card := by
    apply Finset.card_le_card_of_injOn (fun j => t^(j+1))
    · intro j hj
      have dj : t^(j+1)∣s := (pow_dvd_pow _ (Finset.mem_range.mp hj)).trans de
      obtain ⟨l,lp,ld,_,eq⟩ := exact_witness ht j
      have dm := ld.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 dj)
      have pos := one_lt_pow' (by decide : 1<2) hs.ne'
      exact Finset.mem_image.mpr ⟨l,Nat.mem_primeFactors.mpr ⟨lp,dm,by omega⟩,eq⟩
    · intro x hx y hy eq
      exact Nat.succ.inj (Nat.pow_right_injective ht.two_le eq)
  simpa [O,P] using inj.trans Finset.card_image_le

/-- A bound for the number of predecessor primes forces a large prime
divisor of the depth itself and a prime level with that exact order. -/
theorem prime_in_depth {s D c : ℕ} (hs : 0<s)
    (cost : 5^((2^s-1).primeFactors.filter (fun l => max c 5<l)).card ≤ c)
    (large : D.factorial^(max c 5 + 1 + c) < s) :
    ∃ t l : ℕ, t.Prime ∧ D<t ∧ t∣s ∧ l.Prime ∧ t<l ∧ l∣2^s-1 ∧ orderOf (2 : ZMod l)=t := by
  let P := (2^s-1).primeFactors
  let A := max c 5
  have count : P.card ≤ A+1+c := by
    let W := P.filter fun l => A<l
    have low : P.filter (fun l => ¬A<l) ⊆ Finset.range (A+1) := by
      intro l hl
      have := (Finset.mem_filter.mp hl).2
      exact Finset.mem_range.mpr (by omega)
    have sum := Finset.card_filter_add_card_filter_not (s:=P) (fun l => A<l)
    have hi : W.card ≤ c := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2≤5) W.card).trans cost)
    have bound := Finset.card_le_card low
    rw [Finset.card_range] at bound
    change W.card + _ = _ at sum
    omega
  have bigprime : ∃ t : ℕ, t.Prime ∧ D<t ∧ t∣s := by
    by_contra! no
    have ds : s∣D.factorial^(A+1+c) := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro t e ht de
      by_cases zero : e=0
      · simp [zero]
      have td := (dvd_pow_self t zero).trans de
      have small : t≤D := by by_contra! gt; exact no t ht gt td
      have exp := (multiplicity_bound hs ht de).trans count
      exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial ht.pos small) e).trans (pow_dvd_pow _ exp)
    exact large.not_ge (Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) ds)
  obtain ⟨t,ht,gt,td⟩ := bigprime
  obtain ⟨l,lp,ld,step,eq⟩ := exact_witness ht 0
  simp only [zero_add,pow_one] at ld step eq
  have tle := Nat.le_of_dvd (by have := lp.two_le; omega : 0<l-1) step
  exact ⟨t,l,ht,gt,td,lp,by omega,ld.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 td),eq⟩

/-- Prime Wagstaff quotient. Its translated index must meet the fixed order list. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ¬3 ∣ c → (∃ q ∈ c.primeFactors, q%6=5) →
    ∃ K T D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let s := padicValNat 2 a
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      let F := 2^(2^s)+1
      5≤a → 4≤S.card → K<S.card → T<s →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬q∣b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S,q) →
      F.Prime → c<F → (∀ q k : ℕ, q.Prime → q≠2 → 2≤k → q^k∣F+1 → q^k∣c) →
      Odd s → (∀ l : ℕ, l.Prime → l%6=5 → l∣2^s-1 →
        ∃ q ∈ c.primeFactors, q%3=2 ∧ orderOf (-2 : ZMod q)=l) →
      (∀ p : ℕ, p.Prime → c=p^2 → (2^s-1).Prime) →
      5^((2^s-1).primeFactors.filter (fun l => max c 5<l)).card ≤ c →
      ∀ ℓ : ℕ, ℓ.Prime → max D c<ℓ → ℓ∣2^s-1 → ℓ%6=1 →
      (∃ t : ℕ, t.Prime ∧ max D c<t ∧ t∣s ∧ orderOf (2 : ZMod ℓ)=t) →
      let L := (2^ℓ+1)/3
      L.Prime → L∈S → L%24=19 → ℓ∣L-1 →
      (∃ r : ℕ, r.Prime ∧ r%6=5 ∧ r∣ℓ-2) →
      (∀ r : ℕ, r.Prime → r%6=5 → r∣ℓ-2 →
        ∃ q ∈ c.primeFactors, q%3=2 ∧ orderOf (-2 : ZMod q)=r ∧ r∣q-1) →
      a=2^s

/-- Composite quotient. Its distinct factors obey a joint divisibility budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ¬3 ∣ c → (∃ q ∈ c.primeFactors, q%6=5) →
    ∃ K T D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let s := padicValNat 2 a
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      let F := 2^(2^s)+1
      5≤a → 4≤S.card → K<S.card → T<s →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬q∣b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S,q) →
      F.Prime → c<F → (∀ q k : ℕ, q.Prime → q≠2 → 2≤k → q^k∣F+1 → q^k∣c) →
      Odd s → (∀ l : ℕ, l.Prime → l%6=5 → l∣2^s-1 →
        ∃ q ∈ c.primeFactors, q%3=2 ∧ orderOf (-2 : ZMod q)=l) →
      (∀ p : ℕ, p.Prime → c=p^2 → (2^s-1).Prime) →
      5^((2^s-1).primeFactors.filter (fun l => max c 5<l)).card ≤ c →
      ∀ ℓ : ℕ, ℓ.Prime → max D c<ℓ → ℓ∣2^s-1 → ℓ%6=1 →
      (∃ t : ℕ, t.Prime ∧ max D c<t ∧ t∣s ∧ orderOf (2 : ZMod ℓ)=t) →
      let L := (2^ℓ+1)/3
      Squarefree L → 2≤L.primeFactors.card → L.primeFactors ⊆ S →
      (∀ p ∈ L.primeFactors, ℓ∣p-1 ∧ orderOf (-2 : ZMod p)=ℓ ∧
        (p%24=1 ∨ p%24=19) ∧ (p%24=19 →
          ∃ q ∈ c.primeFactors, q%3=2 ∧ q∣1+p)) →
      (∃ p ∈ L.primeFactors, p%24=19) →
      (∏ p ∈ L.primeFactors, (1+p).gcd c) ∣ c → a=2^s

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hp hcq c hc powerful nc bad
  obtain ⟨K,T,D,one⟩ := hp c hc powerful nc bad
  obtain ⟨J,U,B,many⟩ := hcq c hc powerful nc bad
  let C := max (max D B) (max c 5)
  refine ⟨max K J,max (max T U) (max 2 (C.factorial^(max c 5+1+c))),?_⟩
  intro a S b u F ha card enough depth sub outs bal prime big powers odd filt square
  let s := padicValNat 2 a
  have primes := fun q hq => (outs q hq).1
  obtain ⟨fm,ep,uz⟩ := prime_level (by omega) hc primes bal prime big (by omega)
  have even : 2∣2^s := dvd_pow_self 2 (show s≠0 by dsimp [s]; omega)
  have pos : 0<2^s := by positivity
  have pred : Odd (2^s-1) := ⟨(2^s-1)/2,by omega⟩
  have joint : 5^((2^s-1).primeFactors.filter (fun l => max c 5<l)).card ≤ c := by
    apply level_budget hc outs bal
    intro l hw
    obtain ⟨hmem,hlarge⟩ := Finset.mem_filter.mp hw
    have lp := Nat.prime_of_mem_primeFactors hmem
    have ld := Nat.dvd_of_mem_primeFactors hmem
    have lr := residue_of_large hc.pos lp hlarge ld filt
    obtain ⟨_,_,subL,allL,⟨p,hp,pm⟩,_⟩ := factor_layer hc nc ep uz fm outs bal powers lp hlarge ld pred lr
    obtain ⟨_,eq,_,cost⟩ := allL p hp
    obtain ⟨q,hq,qr,dq⟩ := cost pm
    have pay := Nat.dvd_gcd dq (Nat.dvd_of_mem_primeFactors hq)
    have bound := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left c (by omega : 0<1+p)) pay
    have oddq := hc.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨j,hj⟩ := oddq
    exact ⟨p,subL hp,eq,by omega⟩
  obtain ⟨t,ℓ,tprime,tlarge,ts,hl,tl,div,ord2⟩ := prime_in_depth (D:=C) (by dsimp [s]; omega) joint (by omega)
  have large := tlarge.trans tl
  have bigger : max c 5 < ℓ := lt_of_le_of_lt (le_max_right _ _) large
  have dBound : max D c < ℓ := by dsimp [C] at large; omega
  have bBound : max B c < ℓ := by dsimp [C] at large; omega
  have res := residue_of_large hc.pos hl bigger div filt
  let L := (2^ℓ+1)/3
  obtain ⟨lb,sf,inside,props,ex,budget⟩ := factor_layer hc nc ep uz fm outs bal powers hl bigger div pred res
  by_cases lp : L.Prime
  · have single : L.primeFactors={L} := lp.primeFactors
    change ∃ p ∈ L.primeFactors, p%24=19 at ex
    rw [single] at ex
    obtain ⟨p,hp,pm⟩ := ex
    have eq := Finset.mem_singleton.mp hp
    subst p
    have lm : L ∈ L.primeFactors := single ▸ Finset.mem_singleton_self _
    apply one a S ha card (by omega) (by omega) sub outs bal prime big powers odd filt square joint
      ℓ hl dBound div res ⟨t,tprime,by dsimp [C] at tlarge; omega,ts,ord2⟩ lp (inside lm) pm (props L lm).1
    · obtain ⟨r,hr,dr,rmod⟩ := prime_two_mod_three (n:=ℓ-2) (by omega)
      have r2 : r≠2 := by rintro rfl; omega
      obtain ⟨j,hj⟩ := hr.odd_of_ne_two r2
      exact ⟨r,hr,by omega,dr⟩
    · exact shifted_orders hc nc ep uz fm primes bal (by omega) div res (inside lm)
  · exact many a S ha card (by omega) (by omega) sub outs bal prime big powers odd filt square joint
      ℓ hl bBound div res ⟨t,tprime,by dsimp [C] at tlarge; omega,ts,ord2⟩ sf (two_factors sf lb lp) inside props ex budget

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
