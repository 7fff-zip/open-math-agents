import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
Split the high-divisibility branch (8192 ∣ e, e = v_65537(n)) on whether the partner prime y
divides C = 65537^e + 1. If it does, y is one of 34 explicit candidates (order, size, primality and
supplier constraints, checked by kernel computation). If not, the odd part of C is squarefree and
every odd prime factor of C is 1 mod 49152. Helper lemmas are adapted from the local follow-up work
on this branch. Credit: @kennedygraham67-sketch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

private theorem comp {n t : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (ht : t ∈ n.primeFactors) : 1+t^n.factorization t ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul perf]
  exact Finset.dvd_prod_of_mem _ ht

private theorem simple {n t : ℕ} (nn : n ≠ 0) (pt : t.Prime) (ht : t ∣ n)
    (hs : ¬t^2 ∣ n) : n.factorization t = 1 := by
  have lo := pt.factorization_pos_of_dvd nn ht
  have hi := mt (pt.pow_dvd_iff_le_factorization nn).mpr hs
  omega



private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)


/-- The forced simple factor 5 uses the single factor of 3 in 2n.
Consequently each other odd prime of n congruent to 2 mod 3 must repeat. -/
private theorem repeated {n y q : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t : ℕ, t ∈ ({65537,y}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (yl : 40423≤y) (five : 5∣n) (qp : q.Prime) (q2 : q≠2) (q5 : q≠5)
    (qd : q∣n) (res : q%3=2) : q=65537 ∨ q=y := by
  by_contra! both
  have free {p : ℕ} (pr : p.Prime) (p2 : p≠2) (pf : p≠65537) (py : p≠y) : ¬p^2∣n := by
    intro sq
    have hm := (rep p).mpr ⟨pr,p2,sq⟩
    simp [pf,py] at hm
  have nn := perf.2.ne'
  have fpr : Nat.Prime 5 := by decide
  have fe := simple nn fpr five (free fpr (by decide) (by decide) (by omega))
  have qe := simple nn qp qd (free qp q2 both.1 both.2)
  have ban := collision perf (Nat.mem_primeFactors.mpr ⟨qp,qd,nn⟩)
    (Nat.mem_primeFactors.mpr ⟨fpr,five,nn⟩) q5 fe Nat.prime_three (by decide)
    (free Nat.prime_three (by decide) (by decide) (by omega)) (by decide)
  rw [qe,pow_one] at ban
  exact ban (by clear * - res; omega)

private theorem core_dvd {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n) (fd : 65537∣n) :
    65537^n.factorization 65537+1 ∣ 2*n := by
  rw [Nat.add_comm]
  exact comp perf (Nat.mem_primeFactors.mpr ⟨by norm_num,fd,perf.2.ne'⟩)

/-- A component congruent to 2 mod 3 cannot contain the partner prime
exactly once if it is the only possible odd prime factor congruent to 2 mod 3. -/
private theorem demands_square {n y C : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t : ℕ, t ∈ ({65537,y}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (yl : 40423≤y) (five : 5∣n) (yc : y%3=2)
    (dvd : C∣2*n) (C3 : C%3=2) (C4 : C%4=2) (no5 : ¬5∣C) (noF : ¬65537∣C)
    (yd : y∣C) : y^2∣C := by
  have yp := ((rep y).mp (by simp)).1
  have cop : Nat.Coprime 2 y := (Nat.coprime_primes Nat.prime_two yp).mpr (by omega)
  obtain ⟨t,ht⟩ := cop.mul_dvd_of_dvd_of_dvd (show 2∣C by omega) yd
  have t3 : t%3=2 := by
    rw [ht,Nat.mul_mod (2*y),Nat.mul_mod 2 y,yc] at C3
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;> simp [h] at C3 ⊢
  obtain ⟨q,pr,qt,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 t t3
  have td : t∣C := ht ▸ dvd_mul_left t _
  have qC := qt.trans td
  have q2 : q≠2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := qt
    have h4 : 4∣C := ⟨y*j,by rw [ht,hj]; ring⟩
    clear * - h4 C4; omega
  have qn := ((Nat.coprime_primes pr Nat.prime_two).mpr q2).dvd_of_dvd_mul_left (qC.trans dvd)
  have either := repeated perf rep yl five pr q2 (fun h => no5 (h ▸ qC)) qn res
  rcases either with rfl | rfl
  · exact (noF qC).elim
  · obtain ⟨j,hj⟩ := qt
    exact ⟨2*j,by rw [ht,hj]; ring⟩

theorem exclude_4513793 {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t : ℕ, t ∈ ({65537,4513793}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (five : 5∣n) : n.factorization 65537%8192 ≠ 4096 := by
  intro phase
  have f := ((rep 65537).mp (by simp)).2.2
  have fd := (dvd_pow_self _ (by decide : 2≠0)).trans f
  have lift := Odd.nat_add_dvd_pow_add_pow (65537^4096) 1
    (show Odd (2*(n.factorization 65537/8192)+1) from ⟨_,rfl⟩)
  have eq : n.factorization 65537 = 4096*(2*(n.factorization 65537/8192)+1) := by omega
  rw [one_pow, ← pow_mul, ← eq] at lift
  have impossible := demands_square perf rep (by decide) five (by decide)
    (lift.trans (core_dvd perf fd)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬4513793^2 ∣ (65537:ℕ)^4096+1) impossible


/-- Reduce the exponent modulo the multiplicative order without losing
any two-adic divisibility: the quotient e/d is odd and 2d divides q-1. -/
private theorem core_index {e q : ℕ} (pr : q.Prime) (big : 2<q)
    (div : 8192∣e) (hit : q∣65537^e+1) :
    ∃ d u : ℕ, 8192∣d ∧ Odd u ∧ e=d*u ∧ q∣65537^d+1 ∧ 2*d∣q-1 := by
  let : Fact q.Prime := ⟨pr⟩
  let : Fact (2<q) := ⟨big⟩
  let x := (65537 : ZMod q)
  have neg : x^e = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff ..).mpr hit
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have enz : e≠0 := by
    rintro rfl
    exact ZMod.neg_one_ne_one (by simpa using neg.symm)
  have nz : x≠0 := by
    rintro eq
    rw [eq,zero_pow enz] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have ferm := ZMod.pow_card_sub_one_eq_one nz
  let d := Nat.gcd e (q-1)
  have ord : orderOf x ∣ 2*d := by
    rw [show 2*d=Nat.gcd (2*e) (2*(q-1)) by rw [Nat.gcd_mul_left]]
    apply Nat.dvd_gcd
    · apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm, pow_mul,neg]; norm_num
    · exact (orderOf_dvd_of_pow_eq_one ferm).trans (dvd_mul_left _ _)
  obtain ⟨u,eu⟩ := Nat.gcd_dvd_left e (q-1)
  obtain ⟨v,qv⟩ := Nat.gcd_dvd_right e (q-1)
  change e=d*u at eu
  change q-1=d*v at qv
  have dd : (x^d)^2=1 := by
    rw [←pow_mul, Nat.mul_comm d]
    exact orderOf_dvd_iff_pow_eq_one.mp ord
  have nd : x^d=-1 := (sq_eq_one_iff.mp dd).resolve_left (by
    intro one
    rw [eu,pow_mul,one,one_pow] at neg
    exact ZMod.neg_one_ne_one neg.symm)
  have ou : Odd u := by
    rcases Nat.even_or_odd u with even|odd
    · rw [eu,pow_mul,nd,even.neg_one_pow] at neg
      exact (ZMod.neg_one_ne_one neg.symm).elim
    · exact odd
  have ev : Even v := by
    rcases Nat.even_or_odd v with even|odd
    · exact even
    · rw [qv,pow_mul,nd,odd.neg_one_pow] at ferm
      exact (ZMod.neg_one_ne_one ferm).elim
  have cop : Nat.Coprime 8192 u := (Nat.coprime_two_left.mpr ou).pow_left 13
  refine ⟨d,u,cop.dvd_of_dvd_mul_right (eu ▸ div),ou,eu,?_,?_⟩
  · apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    change x^d+1=0
    rw [nd]; simp
  · obtain ⟨k,hk⟩ := ev.two_dvd
    exact ⟨k,by rw [qv,hk]; ring⟩

private theorem binary_pow_eq {G : Type*} [Monoid G] (x : G) (k : ℕ) :
    npowBinRec k x = x^k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem no_lift {y : ℕ} (yu : y<8500000) (yc : y%3=2)
    (step : 16384∣y-1) : (65537 : ZMod (y^2))^(y-1) ≠ 1 := by
  obtain ⟨i,hi⟩ := step
  have form : y=16384*i+1 := by omega
  have small : i∈List.range 519 := List.mem_range.mpr (by omega)
  have checked : (List.range 519).all (fun i : ℕ => if (16384*i+1)%3=2 then decide (npowBinRec (16384*i+1-1) (65537 : ZMod ((16384*i+1)^2)) ≠ 1) else true)=true := by decide +kernel
  have test := List.all_eq_true.mp checked i small
  subst y
  simpa [yc,binary_pow_eq] using test

/-- Under the high-divisibility hypotheses every odd prime divisor of
65537^e+1 lies in one class modulo 49152, including any repeated divisor. -/
theorem high_prime_class {n y q : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t : ℕ, t ∈ ({65537,y}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (yl : 40423≤y) (cap : y%3=2 → y<8500000) (five : 5∣n)
    (div : 8192∣n.factorization 65537) (pr : q.Prime) (big : 2<q)
    (hit : q∣65537^n.factorization 65537+1) : q%49152=1 := by
  obtain ⟨d,u,hd,odd,eu,seed,twice⟩ := core_index pr big div hit
  have step : 16384∣q-1 := (Nat.mul_dvd_mul_left 2 hd).trans twice
  have dn : d≠0 := by
    rintro rfl
    have h : q∣2 := by simpa using seed
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have noF : ¬65537∣65537^d+1 := by
    intro h
    have := (Nat.dvd_add_right (dvd_pow_self 65537 dn)).mp h
    exact (by decide : ¬65537∣1) this
  have fd : 65537∣n := (dvd_pow_self _ (by decide : 2≠0)).trans
    (((rep 65537).mp (by simp)).2.2)
  have link := odd.nat_add_dvd_pow_add_pow (65537^d) 1
  rw [one_pow,←pow_mul,←eu] at link
  have component := link.trans (core_dvd perf fd)
  obtain ⟨k,hk⟩ := (show 4∣d from dvd_trans (by decide : 4∣8192) hd)
  have congr : Nat.ModEq 60 (65537^d+1) 2 := by
    rw [hk,pow_mul]
    simpa using (((by decide : Nat.ModEq 60 (65537^4) 1).pow k).add_right 1)
  have C3 : (65537^d+1)%3=2 := congr.of_dvd (by decide : 3∣60)
  have C4 : (65537^d+1)%4=2 := congr.of_dvd (by decide : 4∣60)
  have no5 : ¬5∣65537^d+1 := fun h => (by decide : ¬5∣2) ((congr.dvd_iff (by decide : 5∣60)).mp h)
  have qn := ((Nat.coprime_primes pr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (seed.trans component)
  have not0 : q%3≠0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
    clear * - eq step; omega
  have not2 : q%3≠2 := by
    intro h
    have options := repeated perf rep yl five pr (by omega) (fun eq => no5 (eq ▸ seed)) qn h
    have eq := options.resolve_left (fun eq => noF (eq ▸ seed))
    subst y
    have square := demands_square perf rep yl five h component C3 C4 no5 noF seed
    have neg : (65537 : ZMod (q^2))^d = -1 := by
      have z := (ZMod.natCast_eq_zero_iff ..).mpr square
      push_cast at z
      exact eq_neg_of_add_eq_zero_left z
    obtain ⟨j,hj⟩ := twice
    apply no_lift (cap h) h step
    rw [hj, Nat.mul_comm 2 d,pow_mul,pow_mul,neg]
    norm_num
  clear * - big not0 not2 step
  omega




private theorem primes_pass {q : ℕ} (pr : q.Prime) (size : 10000<q) : (fun x : ℕ => ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 167, 173, 179, 181, 191, 229, 233, 277, 307, 311, 347, 359, 367, 389, 433, 463, 479, 521, 541, 557, 653, 727, 743, 761, 809, 811, 823, 859, 877, 887, 971, 1033, 1069, 1117, 1187, 1307, 1321, 1361, 1451, 1483, 1493, 1523, 1579, 1613, 1621, 1699, 1787, 1867, 1933, 2143, 2221, 2381, 2539, 2671, 2719, 2741, 9839] : List ℕ).all fun r => decide (¬r∣x)) q=true := by
  apply List.all_eq_true.mpr
  intro r hr
  have bounds : ∀ z ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 167, 173, 179, 181, 191, 229, 233, 277, 307, 311, 347, 359, 367, 389, 433, 463, 479, 521, 541, 557, 653, 727, 743, 761, 809, 811, 823, 859, 877, 887, 971, 1033, 1069, 1117, 1187, 1307, 1321, 1361, 1451, 1483, 1493, 1523, 1579, 1613, 1621, 1699, 1787, 1867, 1933, 2143, 2221, 2381, 2539, 2671, 2719, 2741, 9839] : List ℕ), 1<z ∧ z<10000 := by decide +kernel
  have b := bounds r hr
  apply decide_eq_true
  intro d
  rcases (Nat.dvd_prime pr).mp d with h|h <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked_table : ((List.range 346).filter (· != 0)).all (fun i : ℕ => !(fun x : ℕ => ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 167, 173, 179, 181, 191, 229, 233, 277, 307, 311, 347, 359, 367, 389, 433, 463, 479, 521, 541, 557, 653, 727, 743, 761, 809, 811, 823, 859, 877, 887, 971, 1033, 1069, 1117, 1187, 1307, 1321, 1361, 1451, 1483, 1493, 1523, 1579, 1613, 1621, 1699, 1787, 1867, 1933, 2143, 2221, 2381, 2539, 2671, 2719, 2741, 9839] : List ℕ).all fun r => decide (¬r∣x)) (49152*i+1) || ([147457, 737281, 1032193, 1130497, 1179649, 1376257, 1720321, 3735553, 4079617, 4423681, 4620289, 4816897, 5308417, 6144001, 6537217, 6635521, 6782977, 8159233, 8257537, 8650753, 9093121, 9338881, 10027009, 10223617, 11304961, 11599873, 12042241, 12484609, 13664257, 14155777, 14499841, 14942209, 15974401, 16760833] : List ℕ).contains (49152*i+1) || (decide ((fun i : ℕ => 3 * (i / 2^(padicValNat 2 i))) i % 2=1) && decide (npowBinRec (8192*(fun i : ℕ => 3 * (i / 2^(padicValNat 2 i))) i) (65537 : ZMod (49152*i+1)) = 1)) || (decide (350000≤49152*i+1) && ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ).all (fun m => !(fun x : ℕ => ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 167, 173, 179, 181, 191, 229, 233, 277, 307, 311, 347, 359, 367, 389, 433, 463, 479, 521, 541, 557, 653, 727, 743, 761, 809, 811, 823, 859, 877, 887, 971, 1033, 1069, 1117, 1187, 1307, 1321, 1361, 1451, 1483, 1493, 1523, 1579, 1613, 1621, 1699, 1787, 1867, 1933, 2143, 2221, 2381, 2539, 2671, 2719, 2741, 9839] : List ℕ).all fun r => decide (¬r∣x)) (m*(49152*i+1)-1))))=true := by decide +kernel

/-- Only 34 partners survive order, size, primality and supplier constraints
when the partner divides the large component. -/
theorem high_partner_list {n y : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t : ℕ, t ∈ ({65537,y}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (yl : 40423≤y) (yu : y<17000000) (cap : y%3=2 → y<8500000) (five : 5∣n)
    (div : 8192∣n.factorization 65537)
    (supplier : 350000≤y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), p+1=m*y)
    (hit : y∣65537^n.factorization 65537+1) : y∈([147457, 737281, 1032193, 1130497, 1179649, 1376257, 1720321, 3735553, 4079617, 4423681, 4620289, 4816897, 5308417, 6144001, 6537217, 6635521, 6782977, 8159233, 8257537, 8650753, 9093121, 9338881, 10027009, 10223617, 11304961, 11599873, 12042241, 12484609, 13664257, 14155777, 14499841, 14942209, 15974401, 16760833] : List ℕ) := by
  have pr := ((rep y).mp (by simp)).1
  have residue := high_prime_class perf rep yl cap five div pr (by omega) hit
  let i := y/49152
  have form : 49152*i+1=y := by dsimp [i]; omega
  have mem : i∈List.range 346 := List.mem_range.mpr (by dsimp [i]; omega)
  have hi : i ≠ 0 := by omega
  have test := List.all_eq_true.mp checked_table i (List.mem_filter.mpr ⟨mem, by simpa using hi⟩)
  have pass := primes_pass pr (by omega)
  simp only [form,pass,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at test
  rcases test with ((keep|⟨odd,one⟩)|⟨big,impossible⟩)
  · exact keep
  · let t := (fun i : ℕ => 3 * (i / 2^(padicValNat 2 i))) i
    have hodd : Odd t := Nat.odd_iff.mpr odd
    have neg : (65537 : ZMod y)^n.factorization 65537 = -1 := by
      have z := (ZMod.natCast_eq_zero_iff ..).mpr hit
      push_cast at z
      exact eq_neg_of_add_eq_zero_left z
    rw [form] at one
    change npowBinRec (8192*t) (65537 : ZMod y)=1 at one
    rw [binary_pow_eq] at one
    obtain ⟨u,eu⟩ := div
    have power : (65537 : ZMod y)^(n.factorization 65537*t)=1 := by
      rw [eu,show 8192*u*t=(8192*t)*u by ring,pow_mul,one,one_pow]
    rw [pow_mul,neg,hodd.neg_one_pow] at power
    let : Fact (2<y) := ⟨by omega⟩
    exact (ZMod.neg_one_ne_one power).elim
  · obtain ⟨p,pm,m,mm,eq⟩ := supplier big
    have good := primes_pass (Nat.prime_of_mem_primeFactors pm) (by
      have mpos : 0 < m := (show ∀ a ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), 0 < a by decide) m mm
      have one := Nat.mul_le_mul_right y (show 1 ≤ m by omega)
      rw [Nat.one_mul] at one
      omega)
    have bad := List.all_eq_true.mp impossible m mm
    simp only at good bad
    rw [←eq,Nat.add_sub_cancel,good] at bad
    contradiction



/-- The odd part of C = 65537^e+1 is squarefree when y ∤ C: C ∣ 2n, and an odd prime
whose square divides n is 65537 or y, neither of which divides C. -/
private theorem odd_part_sqfree {n y : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t : ℕ, t ∈ ({65537,y}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (hy : ¬y∣65537^n.factorization 65537+1) :
    Squarefree ((65537^n.factorization 65537+1)/2) := by
  have fd : 65537∣n := (dvd_pow_self _ (by decide : 2≠0)).trans (((rep 65537).mp (by simp)).2.2)
  have cd := core_dvd perf fd
  have m4 : (65537^n.factorization 65537+1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]; norm_num
  have half : 2*((65537^n.factorization 65537+1)/2) = 65537^n.factorization 65537+1 := by omega
  have en : n.factorization 65537 ≠ 0 := by
    have := ((rep 65537).mp (by simp)).2.2
    intro h0
    have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) perf.2.ne').mp this
    omega
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p pp hsq
  by_cases p2 : p = 2
  · subst p2; omega
  have hC : p*p ∣ 65537^n.factorization 65537+1 := hsq.trans ⟨2, by omega⟩
  have sq : p^2∣n := by
    rw [pow_two]
    exact (((Nat.coprime_primes pp Nat.prime_two).mpr p2).mul ((Nat.coprime_primes pp Nat.prime_two).mpr p2)).dvd_of_dvd_mul_left (hC.trans cd)
  have hm := (rep p).mpr ⟨pp,p2,sq⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have pC : p ∣ 65537^n.factorization 65537+1 := (dvd_mul_right p p).trans hC
  rcases hm with rfl|rfl
  · exact (by decide : ¬ 65537∣1) ((Nat.dvd_add_right (dvd_pow_self 65537 en)).mp pC)
  · exact hy pC


/-- Child 1: the partner divides C, hence lies in the explicit list of 34 candidates. -/
def H1 : Prop := ∃ A : ℕ, ∀ n y : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p ∈ ({65537,y} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), q∣n) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) →
    (∀ N : Finset ℕ, ({65537,y} : Finset ℕ) ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z∣2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    (∏ z ∈ ({65537,y} : Finset ℕ), (1+5/(z:ℚ))) ≤ 5001/5000 →
    48≤padicValNat 2 n → padicValNat 2 n%32=16 →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬d∣padicValNat 2 n/16) →
    40423≤y → y<17000000 → (y%3=2 → y<8500000) → y≠65537 →
    4∣n.factorization y → ¬8191∣n →
    y∉([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000≤y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), p+1=m*y) →
    8192∣n.factorization 65537 → (∀ k ∈ ([15,17,18,20,23,25,28,32,36] : List ℕ), n.factorization 65537 % (2 * 2^k) ≠ 2^k) → y∣65537^n.factorization 65537+1 → y∈([147457, 737281, 1032193, 1130497, 1179649, 1376257, 1720321, 3735553, 4079617, 4423681, 4620289, 4816897, 5308417, 6144001, 6537217, 6635521, 6782977, 8159233, 8257537, 8650753, 9093121, 9338881, 10027009, 10223617, 11304961, 11599873, 12042241, 12484609, 13664257, 14155777, 14499841, 14942209, 15974401, 16760833] : List ℕ) → padicValNat 2 n≤A

/-- Child 2: the partner does not divide C; then the odd part of C is squarefree and every
odd prime factor of C is 1 mod 49152. -/
def H2 : Prop := ∃ A : ℕ, ∀ n y : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p ∈ ({65537,y} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), q∣n) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) →
    (∀ N : Finset ℕ, ({65537,y} : Finset ℕ) ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z∣2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    (∏ z ∈ ({65537,y} : Finset ℕ), (1+5/(z:ℚ))) ≤ 5001/5000 →
    48≤padicValNat 2 n → padicValNat 2 n%32=16 →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬d∣padicValNat 2 n/16) →
    40423≤y → y<17000000 → (y%3=2 → y<8500000) → y≠65537 →
    4∣n.factorization y → ¬8191∣n →
    y∉([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000≤y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), p+1=m*y) →
    8192∣n.factorization 65537 → (∀ k ∈ ([15,17,18,20,23,25,28,32,36] : List ℕ), n.factorization 65537 % (2 * 2^k) ≠ 2^k) → ¬y∣65537^n.factorization 65537+1 → Squarefree ((65537^n.factorization 65537+1)/2) →
    (∀ q : ℕ, q.Prime → 2<q → q∣65537^n.factorization 65537+1 → q%49152=1) → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨A,h1⟩ ⟨B,h2⟩
  refine ⟨max A B, ?_⟩
  intro n y perf rep known gap ext mass a48 phase sieve yl yu cap y65 ey n8191 excl supplier e65 high
  have five : 5∣n := known 5 (by simp)
  by_cases hy : y∣65537^n.factorization 65537+1
  · exact (h1 n y perf rep known gap ext mass a48 phase sieve yl yu cap y65 ey n8191 excl supplier e65 high hy
      (high_partner_list perf rep yl yu cap five e65 supplier hy)).trans (le_max_left _ _)
  · exact (h2 n y perf rep known gap ext mass a48 phase sieve yl yu cap y65 ey n8191 excl supplier e65 high hy
      (odd_part_sqfree perf rep hy)
      (fun q qp q2 hq => high_prime_class perf rep yl cap five e65 qp q2 hq)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1
