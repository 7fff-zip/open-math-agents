import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1

/-!
# The source of the second prime in the five named terminal-13 pairs

Credit: @manolosake. Builds on the named-pair analysis in PR 56174, the
valuation lemma in desk note 288098, and @MacChan1203's terminal-13
profiles. The finite cofactor tests exhibit proper divisors.
-/

namespace TerminalNamedPaths

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 S_sq mod_four_of_dvd_one_add_pow_even one_add_pow_dvd_of_odd_mul)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_two_mod_four)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem low_five_valuation {a : ℕ} (low : a%4=2) :
    (2^a+1).factorization 5 = 1+padicValNat 5 (a/2) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have half : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have single : padicValNat 5 5 = 1 := by rw [←Nat.factorization_def _ Nat.prime_five, Nat.prime_five.factorization_self]
  have val := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide)
    (by decide) (by decide) half
  have power : 4^(a/2)=2^a := by rw [show 4=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  rw [one_pow,power,show 4+1=5 by decide,single] at val
  exact (Nat.factorization_def _ Nat.prime_five).trans val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_low_supplier_parity {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    q ∣ 2^a+1 ↔ Odd (padicValNat 5 (a/2)) := by
  let F := 2^a+1
  let B := ordCompl[5] F
  let v := padicValNat 5 (a/2)
  have ff : F≠0 := by dsimp [F]; positivity
  have clean : ¬5 ∣ B := Nat.not_dvd_ordCompl Nat.prime_five ff
  have part : B ∣ F := Nat.ordCompl_dvd F 5
  have factor : 5^(1+v)*B=F := by
    rw [←show F.factorization 5=1+v from low_five_valuation low]
    exact Nat.ordProj_mul_ordCompl_eq_self F 5
  have expA : 2*(a/2)=a := by omega
  have two := (show 2^2 ≡ 1 [MOD 3] by decide).pow (a/2)
  rw [←pow_mul,expA,one_pow] at two
  have residueF : F%3=2 := by change 2^a%3=1 at two; dsimp [F]; omega
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := facts prime (hK5 e) balance
  have q5 : q≠5 := fun eq => five_absent (eq ▸ hq)
  have noSquare := square q (prime q hq).1 (prime q hq).2
    (fun mem => q5 (Finset.mem_singleton.mp mem))
  have witness {t : ℕ} (dt : t ∣ B) (rm : t%3=2) : q ∣ t := by
    obtain ⟨p,pp,dp,pm⟩ := exists_prime_mod3 t rm
    have df : p ∣ F := (dp.trans dt).trans part
    have p2 : p≠2 := by
      rintro rfl
      have even : 2 ∣ 2^a := dvd_pow_self 2 (by omega : a≠0)
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp df)
    have p5 : p∉({5}:Finset ℕ) := by
      intro mem
      obtain rfl := Finset.mem_singleton.mp mem
      exact clean (dp.trans dt)
    exact (unique p (seed p pp p2 p5 df) (by omega)) ▸ dp
  have Fmod : (5^(1+v)%3*(B%3))%3=2 := (Nat.mul_mod _ _ 3).symm.trans (factor ▸ residueF)
  have period (k : ℕ) : 5^(2*k)%3=1 := by
    have cert := (show 5^2 ≡ 1 [MOD 3] by decide).pow k
    rw [←pow_mul,one_pow] at cert
    exact cert
  change q ∣ F ↔ Odd v
  rcases Nat.even_or_odd v with ev | od
  · obtain ⟨k,hk⟩ := ev
    have ev' : v=2*k := by omega
    have powM : 5^(1+v)%3=2 := by
      rw [show 1+v=2*k+1 by omega,pow_succ,Nat.mul_mod,period]
    rw [powM] at Fmod
    have bm : B%3=1 := by omega
    refine ⟨fun dq => ?_,fun odd => False.elim (by have := Nat.odd_iff.mp odd; omega)⟩
    have qb : q ∣ B := by
      rw [←factor] at dq
      rcases (prime q hq).1.dvd_mul.mp dq with d | d
      · exact (q5 ((Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_five).mp ((prime q hq).1.dvd_of_dvd_pow d))).elim
      · exact d
    obtain ⟨t,bt⟩ := qb
    have tm : t%3=2 := by
      have table : (q%3*(t%3))%3=1 := (Nat.mul_mod _ _ 3).symm.trans (bt ▸ bm)
      rw [qm] at table
      omega
    have tb : t ∣ B := ⟨q,bt.trans (Nat.mul_comm _ _)⟩
    have dqt := witness tb tm
    have bad : q*q ∣ B := bt ▸ Nat.mul_dvd_mul_left q dqt
    exact (noSquare (bad.trans part)).elim
  · refine ⟨fun _ => od,fun _ => ?_⟩
    obtain ⟨k,hk⟩ := od
    have powM : 5^(1+v)%3=1 := by rw [show 1+v=2*(k+1) by omega,period]
    rw [powM] at Fmod
    exact (witness (dvd_refl B) (by omega)).trans part

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_seed_thirteen {e : ℕ} (terminal : e%4=2) :
    13 ∣ 1+5^e :=
  (show 13 ∣ 1+5^2 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) terminal)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem terminal_seed_forces {a d r : ℕ} (low : a%4=2) (odd : Odd d) (div : d∣a)
    (witness : r ∣ 1+2^(2*d)) : r ∣ 2^a+1 := by
  rw [Nat.add_comm (2^a) 1]
  exact witness.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2*d)
    (mod_of_dvd_two_mod_four div (Nat.odd_iff.mp odd) low))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_binary_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) : ¬3∣a ∧ ¬5∣a ∧ ¬19∣a := by
  obtain ⟨_,seed,unique,noTwoShift,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have d13 := five_terminal_seed_thirteen terminal
  have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
  refine ⟨?_,?_,?_⟩
  · intro div
    have binary : 13 ∣ 2^a+1 := terminal_seed_forces low (d:=3) (by decide) div (by decide)
    have both := Nat.mul_dvd_mul binary d13
    exact S_sq prime (hK5 e) balance (by decide : Nat.Prime 13) (by decide) (by decide)
      (both.trans (dvd_mul_right _ _))
  · intro div
    have binary : 41 ∣ 2^a+1 := terminal_seed_forces low (d:=5) (by decide) div (by decide)
    have h41 := seed 41 (by decide) (by decide) (by decide) binary
    exact (by decide : (13:ℕ) ≠ 41)
      (unique 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide))
  · intro div
    have binary : 229 ∣ 2^a+1 := terminal_seed_forces low (d:=19) (by decide) div (by norm_num)
    have binary' : 457 ∣ 2^a+1 := terminal_seed_forces low (d:=19) (by decide) div (by norm_num)
    have h457 := seed 457 (by decide) (by decide) (by decide) binary'
    exact noTwoShift 229 (by decide) (by decide) (by decide) binary 457 h457 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem balance_factorization {a e c : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (absent : c ∉ P) :
    (2^a+1).factorization c + (1+5^e).factorization c +
      ∑ p ∈ P, (p+1).factorization c =
    (2^(a+1)).factorization c + (5^e).factorization c := by
  have raw := congrArg (fun n : ℕ => n.factorization c) balance
  have sp : ∀ p ∈ P, (p+1) ≠ 0 := fun p _ => by omega
  have pp : ∀ p ∈ P, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
  have zs : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr sp
  have zp : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr pp
  have lhs₁ : 2^a+1 ≠ 0 := by positivity
  have lhs₂ : 1+5^e ≠ 0 := by positivity
  have rhs₁ : (2:ℕ)^(a+1) ≠ 0 := by positivity
  have rhs₂ : (5:ℕ)^e ≠ 0 := by positivity
  simp only [Nat.factorization_mul (mul_ne_zero lhs₁ lhs₂) zs, Nat.factorization_mul lhs₁ lhs₂,
    Nat.factorization_mul (mul_ne_zero rhs₁ rhs₂) zp, Nat.factorization_mul rhs₁ rhs₂,
    Finsupp.add_apply, Nat.factorization_prod_apply sp, Nat.factorization_prod_apply pp] at raw
  have zero : ∑ p ∈ P, p.factorization c = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have ne : p≠c := fun eq => absent (eq ▸ hp)
    simp [(prime p hp).1.factorization,ne]
  simpa only [zero,add_zero] using raw

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_exponent_budgets {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) :
    (∑ p ∈ P, (p+1).factorization 2) = a ∧
      1 + ∑ p ∈ P, (p+1).factorization 5 = e := by
  obtain ⟨_,noFive,_⟩ := five_terminal_binary_sieve prime balance low terminal
  have noTwo : 2∉P := fun h => (prime 2 h).2 rfl
  have binOdd : ¬2∣2^a+1 := fun h => (by decide : ¬2∣1)
    ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp h)
  have fiveOne : (1+5^e).factorization 2=1 := by
    have powEq := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    rw [one_pow] at powEq
    change 5^e%4=1 at powEq
    have le1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^e≠0)).mp
      (show 2^1∣1+5^e by change 2 ∣ 1+5^e; omega)
    have ge1 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^e≠0) (k:=2)).mpr
      (show ¬2^2∣1+5^e by change ¬4∣1+5^e; omega)
    omega
  have binFive : (2^a+1).factorization 5=1 := by
    have half : Odd (a/2) := Nat.odd_iff.mpr (by omega)
    have halfNoFive : ¬5∣a/2 := by omega
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have val := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide) (by decide) (by decide) half
    have power : 4^(a/2)=2^a := by rw [show 4=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
    have self : padicValNat 5 5 = 1 := (Nat.factorization_def 5 Nat.prime_five).symm.trans
      Nat.prime_five.factorization_self
    rw [one_pow,power,show 4+1=5 by decide,self,padicValNat.eq_zero_of_not_dvd halfNoFive,add_zero] at val
    exact (Nat.factorization_def _ Nat.prime_five).trans val
  have fiveNondiv : ¬5∣1+5^e := fun h => (by decide : ¬5∣1)
    ((Nat.dvd_add_left (dvd_pow_self 5 (by omega : e≠0))).mp h)
  have b2 := balance_factorization prime balance noTwo
  have b5 := balance_factorization prime balance five_absent
  rw [Nat.factorization_eq_zero_of_not_dvd binOdd,fiveOne,Nat.prime_two.factorization_pow,
    Nat.prime_five.factorization_pow] at b2
  rw [binFive,Nat.factorization_eq_zero_of_not_dvd fiveNondiv,Nat.prime_two.factorization_pow,
    Nat.prime_five.factorization_pow] at b5
  simp only [Finsupp.single_apply, show (5:ℕ)≠2 by decide, show (2:ℕ)≠5 by decide,
    if_false, if_true, add_zero,zero_add] at b2 b5
  exact ⟨by omega,b5⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem one_mod_twelve {p : ℕ} (h3 : p%3=1) (h4 : p%4=1) : p%12=1 := by
  have table : ∀ i : Fin 12, i.val%3=1 → i.val%4=1 → i.val=1 := by decide
  exact table ⟨p%12,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd p (by decide : 3∣12)).trans h3)
    ((Nat.mod_mod_of_dvd p (by decide : 4∣12)).trans h4)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem no_binary_five_copy {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hq : q∈P) (qm : q%3=2)
    (only : ∀ p ∈ P, 3∣p+1 → p=q) : ¬q∣2^a+1 := by
  have halfNo : ¬5∣a/2 := by
    have noFive := (five_terminal_binary_sieve prime balance low terminal).2.1
    omega
  have zero := padicValNat.eq_zero_of_not_dvd halfNo
  intro div
  have odd := (five_low_supplier_parity prime five_absent balance low hq qm only).mp div
  rw [zero] at odd
  exact (by decide : ¬Odd (0:ℕ)) odd

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_seed_classes {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hq : q∈P) (qm : q%3=2)
    (only : ∀ p ∈ P, 3∣p+1 → p=q) :
    (∀ r : ℕ, r.Prime → r∣2^a+1 → r=5 ∨ r%12=1) ∧
    (∀ r : ℕ, r.Prime → r∣1+5^e → r=2 ∨ r%12=1) := by
  have aEven := Nat.even_iff.mpr (by omega : a%2=0)
  have eEven := Nat.even_iff.mpr (by omega : e%2=0)
  obtain ⟨_,fromTwo,_,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have mod_3 (r : ℕ) (pr : r.Prime) (r4 : r%4=1) : r%3=1 ∨ r%3=2 := by
    have noZero : r%3≠0 := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  constructor
  · intro r rp div
    by_cases r5 : r=5
    · exact Or.inl r5
    have r2 : r≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp div)
    have r4 := mod_four_of_dvd_one_add_pow_even rp r2 aEven
      (by simpa only [Nat.add_comm 1 (2^a)] using div : r∣1+2^a)
    rcases mod_3 r rp r4 with r1|r3
    · exact Or.inr (one_mod_twelve r1 r4)
    have mem := fromTwo r rp r2 (fun h => r5 (Finset.mem_singleton.mp h)) div
    have eq := only r mem (by omega)
    exact (no_binary_five_copy prime five_absent balance low terminal hq qm only (eq ▸ div)).elim
  · intro r rp div
    by_cases r2 : r=2
    · exact Or.inl r2
    have r4 := mod_four_of_dvd_one_add_pow_even rp r2 eEven div
    rcases mod_3 r rp r4 with r1|r3
    · exact Or.inr (one_mod_twelve r1 r4)
    have noFive : ¬5∣1+5^e := fun h => (by decide : ¬5∣1)
      ((Nat.dvd_add_left (dvd_pow_self 5 (by omega : e≠0))).mp h)
    have r5 : r≠5 := fun h => noFive (h ▸ div)
    have mem := fromFive r rp r2 (fun h => r5 (Finset.mem_singleton.mp h)) div
    have eq := only r mem (by omega)
    let F := 1+5^e
    let B := F/2
    have p4 := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    rw [one_pow] at p4
    change 5^e%4=1 at p4
    have p3 := (show 5^2 ≡ 1 [MOD 3] by decide).pow (e/2)
    rw [←pow_mul,show 2*(e/2)=e by omega,one_pow] at p3
    change 5^e%3=1 at p3
    have f4 : F%4=2 := by dsimp [F]; omega
    have f3 : F%3=2 := by dsimp [F]; omega
    have decomp : F=2*B := by dsimp [B]; omega
    have modB : B%3=1 := by omega
    have oddB : ¬2∣B := by omega
    have no5F : ¬5∣F := noFive
    have no5B : ¬5∣B := fun h => no5F (decomp ▸ dvd_mul_of_dvd_right h 2)
    have bdiv : r∣B := by
      change r∣F at div
      rw [decomp] at div
      exact (rp.dvd_mul.mp div).resolve_left fun h =>
        r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
    obtain ⟨t,ht⟩ := bdiv
    have t3 : t%3=2 := by
      have mod := (Nat.mul_mod r t 3).symm.trans (ht ▸ modB)
      rw [r3] at mod
      omega
    obtain ⟨s,sp,sd,s3⟩ := exists_prime_mod3 t t3
    have sB : s∣B := sd.trans ⟨r,ht.trans (Nat.mul_comm _ _)⟩
    have s2 : s≠2 := fun h => oddB (h ▸ sB)
    have s5 : s≠5 := fun h => no5B (h ▸ sB)
    have sF : s∣F := by rw [decomp]; exact dvd_mul_of_dvd_right sB 2
    have smem := fromFive s sp s2 (fun h => s5 (Finset.mem_singleton.mp h)) sF
    have same : s=r := (only s smem (by omega)).trans eq.symm
    have sq : r*r∣B := ht ▸ Nat.mul_dvd_mul_left r (same ▸ sd)
    have sqF : r*r∣F := by rw [decomp]; exact dvd_mul_of_dvd_right sq 2
    exact (S_sq prime (hK5 e) balance rp r2 (fun h => r5 (Finset.mem_singleton.mp h))
      ((sqF.mul_left _).trans (dvd_mul_right _ _))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem binary_witnesses : ∀ d ∈ ({7,11,13,17,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ), ∃ r : ℕ,
    Odd d ∧ r.Prime ∧ r≠2 ∧ r≠5 ∧ r≠13 ∧
    (r%3=2 ∨ 7∣r+1) ∧ r ∣ 1+2^(2*d) := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨29,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨565,by rfl⟩⟩
  · exact ⟨2113,by decide,by norm_num,by decide,by decide,by decide,Or.inr (by decide),
      ⟨1985,by rfl⟩⟩
  · exact ⟨53,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨1266205,by rfl⟩⟩
  · exact ⟨137,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨125400505,by rfl⟩⟩
  · exact ⟨1013,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨69465690205,by rfl⟩⟩
  · exact ⟨8681,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨531239029884505,by rfl⟩⟩
  · exact ⟨149,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨126774939137440139965,by rfl⟩⟩
  · exact ⟨10169,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨475533806515735735945,by rfl⟩⟩
  · exact ⟨173,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨447232673152232758272805,by rfl⟩⟩
  · exact ⟨3761,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨5266429308313237011003985,by rfl⟩⟩
  · exact ⟨1181,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨281377645170388626778960004293045,by rfl⟩⟩
  · exact ⟨1709,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨3111124624423442651618038760164645,by rfl⟩⟩
  · exact ⟨269,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨80959373542528110266379088757000615365,by rfl⟩⟩
  · exact ⟨569,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨9798218452781468867107081842112636865545,by rfl⟩⟩
  · exact ⟨293,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨304447033427039223775231648773356471071405,by rfl⟩⟩
  · exact ⟨317,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨1152603814929734162621202549460791024965246485,by rfl⟩⟩
  · exact ⟨389,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨64546033268757642815792179158947726643726019994488786765,by rfl⟩⟩
  · exact ⟨809,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨7945305534037034736919466463985970840653661279519371249945,by rfl⟩⟩
  · exact ⟨41201,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨2496153851425338647962077957084401023310623324727524610065,by rfl⟩⟩
  · exact ⟨857,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨30721205270874325174421828379133731714963563419063334671619305,by rfl⟩⟩
  · exact ⟨5669,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨74307491034437951453814096090083212078952263468371219794892205,by rfl⟩⟩
  · exact ⟨58309,by decide,by norm_num,by decide,by decide,by decide,Or.inr (by decide),
      ⟨1849453543511337172283319219127039096786921018884945547418313485,by rfl⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witnesses : ∀ d ∈ ({43,61,67,71,73,79,83,97,101,107}:Finset ℕ), ∃ r : ℕ,
    Odd d ∧ r.Prime ∧ r≠2 ∧ r≠5 ∧ r≠13 ∧
    (r%3=2 ∨ 7∣r+1) ∧ r ∣ 1+5^(2*d) := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨173,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨7470923162509281745587144978955589356627638284870654861362,by rfl⟩⟩
  · exact ⟨61001,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨308321332652851594686968813553153732645344320721847188474615617784211343277579626,by rfl⟩⟩
  · exact ⟨20369,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨225429564922164101232405964874289222788510105117628105498235620435468968518092592613845354,by rfl⟩⟩
  · exact ⟨853,by decide,by norm_num,by decide,by decide,by decide,Or.inr (by decide),
      ⟨2102769090663265944645221414549932764406489197657608661018812899623602093596602074915471138456642,by rfl⟩⟩
  · exact ⟨293,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨3826070892354449340406087599426392167318121343007551595241142072054037085831701300987408022831731282,by rfl⟩⟩
  · exact ⟨317,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨863378884269529445314797899799090676311281263478728664578241006931308583082278071696716155092986976310657778,by rfl⟩⟩
  · exact ⟨4649,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨22996469865280237867416962505067600592086013165025155499780060160554085962461865852187552192379818869857640388474,by rfl⟩⟩
  · exact ⟨25997,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨153199591407898245665738392676819614339260737315134321851933478226926462814272623854972677108914748426836120218305127074655470547458,by rfl⟩⟩
  · exact ⟨809,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨1923057873257460354494457371378283139861017357454007148671544071319437216945421335347325347072222996587443321864994586565116206264613732714,by rfl⟩⟩
  · exact ⟨25253,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨15040696544188490472376735072366779636828837498309024616924373327254596650924343498250693274892351166345428476597890099567175214834396510493735042,by rfl⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_dual_sieve {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hq : q∈P) (qm : q%3=2)
    (only : ∀ p ∈ P, 3∣p+1 → p=q) :
    (∀ d ∈ ({3,5,7,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ), ¬d∣a) ∧
    (∀ d ∈ ({43,61,67,71,73,79,83,97,101,107}:Finset ℕ), ¬d∣e) := by
  obtain ⟨binaryClass,fiveClass⟩ := five_terminal_seed_classes prime five_absent balance low terminal hq qm only
  obtain ⟨_,fromTwo,unique,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have thirteen := fromFive 13 (by decide) (by decide) (by decide) (five_terminal_seed_thirteen terminal)
  have other {r : ℕ} (rp : r.Prime) (r2 : r≠2) (r5 : r≠5) (r13 : r≠13)
      (bad : r%3=2 ∨ 7∣r+1) : ¬r∣2^a+1 ∧ ¬r∣1+5^e := by
    have r5mem : r ∉ ({5}:Finset ℕ) := fun h => r5 (Finset.mem_singleton.mp h)
    have slot (mem : r∈P) (div : 7∣r+1) : False :=
      r13 (unique 7 (by decide) (by decide) (by decide) r mem 13 thirteen div (by decide))
    constructor
    · intro div
      rcases bad with mod|slot7
      · have spec := (binaryClass r rp div).resolve_left r5
        omega
      · exact slot (fromTwo r rp r2 r5mem div) slot7
    · intro div
      rcases bad with mod|slot7
      · have spec := (fiveClass r rp div).resolve_left r2
        omega
      · exact slot (fromFive r rp r2 r5mem div) slot7
  obtain ⟨three,five,nineteen⟩ := five_terminal_binary_sieve prime balance low terminal
  constructor
  · intro d hd
    have matchD : d=3 ∨ d=5 ∨ d=19 ∨ d∈({7,11,13,17,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ) := by
      have small : d < 114 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hd
        omega
      have check : ∀ i : Fin 114, i.val∈({3,5,7,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ) →
          i.val=3 ∨ i.val=5 ∨ i.val=19 ∨ i.val∈({7,11,13,17,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ) := by decide +kernel
      exact check ⟨d,small⟩ hd
    rcases matchD with rfl|rfl|rfl|dw
    · exact three
    · exact five
    · exact nineteen
    obtain ⟨r,odd,pr,n2,n5,n13,bad,source⟩ := binary_witnesses d dw
    intro dvd
    have dv := source.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2*d)
      (mod_of_dvd_two_mod_four dvd (Nat.odd_iff.mp odd) low))
    rw [Nat.add_comm 1 (2^a)] at dv
    exact (other pr n2 n5 n13 bad).1 dv
  · intro d hd dvd
    obtain ⟨r,odd,pr,n2,n5,n13,bad,source⟩ := five_witnesses d hd
    exact (other pr n2 n5 n13 bad).2 (source.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2*d)
      (mod_of_dvd_two_mod_four dvd (Nat.odd_iff.mp odd) terminal)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem terminal_pow_residue {p j : ℕ} {b : ZMod p} {period : ℕ}
    (cycle : b^period=1) : b^j = b^(j%period) := by
  calc
    _ = b^(j%period+period*(j/period)) := congrArg (fun k : ℕ => b^k) (Nat.mod_add_div j period).symm
    _ = _ := by rw [pow_add,pow_mul,cycle,one_pow,mul_one]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_229_unseeded {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) : ¬229∣2^a+1 ∧ ¬229∣1+5^e := by
  constructor
  · intro d
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) 229).mpr d
    push_cast at z
    rw [terminal_pow_residue (show (2:ZMod 229)^76=1 by decide +kernel)] at z
    have test : ∀ i : Fin 76, (2:ZMod 229)^i.val+1=0 → i.val=38 := by decide +kernel
    have h := test ⟨a%76,Nat.mod_lt _ (by decide)⟩ z
    change a%76=38 at h
    exact (five_terminal_binary_sieve prime balance low terminal).2.2 (by omega)
  · intro d
    have z := (ZMod.natCast_eq_zero_iff (1+5^e) 229).mpr d
    push_cast at z
    rw [terminal_pow_residue (show (5:ZMod 229)^114=1 by decide +kernel)] at z
    have test : ∀ i : Fin 114, 1+(5:ZMod 229)^i.val=0 → i.val=57 := by decide +kernel
    have h := test ⟨e%114,Nat.mod_lt _ (by decide)⟩ z
    change e%114=57 at h
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_unseeded_of_mod_four {a e p : ℕ} (pa : p.Prime) (two : p≠2)
    (evenA : Even a) (evenE : Even e) (mod4 : p%4=3) :
    ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  exact ⟨fun d => by
    have bad := mod_four_of_dvd_one_add_pow_even pa two evenA
      (by simpa only [Nat.add_comm 1 (2^a)] using d : p∣1+2^a)
    omega,fun d => by have bad := mod_four_of_dvd_one_add_pow_even pa two evenE d; omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_next_supplier {a e p q cut : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (terminal : e%4=2) (hq : q∈P) (hp : p∈P) (pmin : 13<p) (qmin : 5<q)
    (qlt : q<p) (hcut : cut∈P) (cut_le : cut≤p) (qcut : q∣cut+1)
    (only : ∀ r ∈ P, 3∣r+1 → r=q)
    (noTwo : ¬p∣2^a+1) (noFive : ¬p∣1+5^e) :
    ∃ r ∈ P, p<r ∧ ∃ k : ℕ, r+1=p*k ∧ k%6=2 ∧
      ¬7∣k ∧ ¬13∣k ∧ ¬q∣k ∧ ¬p∣k ∧
      (∀ c : ℕ, c.Prime → c%3=2 → c≠2 → c≠5 → ¬c∣k) ∧
      (∀ c t : ℕ, c.Prime → c≠2 → c≠5 → t∈P → t≤p → c∣t+1 → ¬c∣k) := by
  obtain ⟨pp,p2⟩ := prime p hp
  have p5 : p ∉ ({5}:Finset ℕ) := by
    intro h
    have eq := Finset.mem_singleton.mp h
    omega
  have rhs : p ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) hp).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with seed | prod
  · rcases pp.dvd_mul.mp seed with bin|five
    · exact (noTwo bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp prod
  obtain ⟨rp,r2⟩ := prime r hr
  obtain ⟨k,hk⟩ := rd
  have rOdd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have pOdd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have kEven : k%2=0 := by
    have d := (Nat.mul_mod p k 2).symm.trans (hk ▸ (show (r+1)%2=0 by omega))
    rw [pOdd] at d
    omega
  have positive : 0<k := by
    by_contra! hz
    simp [show k=0 by omega] at hk
  have large : p<r := by
    have big := Nat.mul_le_mul_left p (show 2≤k by omega)
    omega
  have mod3 {s : ℕ} (hs : s ∈ P) (hs3 : 3<s) (hsq : q<s) : s%3=1 := by
    have pos : s%3≠0 := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime s hs).1).mp
        (Nat.dvd_of_mod_eq_zero h)
      omega
    have occupied : ¬3∣s+1 := fun d => by
      have eq := only s hs d
      omega
    omega
  have pm := mod3 hp (by omega) qlt
  have rm := mod3 hr (by omega) (by omega)
  have km : k%3=2 := by
    have d := (Nat.mul_mod p k 3).symm.trans (hk ▸ (show (r+1)%3=2 by omega))
    rw [pm] at d
    omega
  have k6 : k%6=2 := by
    have test : ∀ i : Fin 6, i.val%2=0 → i.val%3=2 → i.val=2 := by decide
    exact test ⟨k%6,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd k (by decide : 2∣6)).trans kEven)
      ((Nat.mod_mod_of_dvd k (by decide : 3∣6)).trans km)
  obtain ⟨close,_,unique,_,_,square,fromFive,blocked⟩ := facts prime (hK5 e) balance
  have seed13 := five_terminal_seed_thirteen terminal
  have mem13 := fromFive 13 (by decide) (by decide) (by decide) seed13
  have shift {c : ℕ} (d : c∣k) : c∣r+1 := hk ▸ dvd_mul_of_dvd_right d p
  have spent (c t : ℕ) (cp : c.Prime) (c2 : c≠2) (c5 : c≠5) (ht : t∈P)
      (small : t≤p) (div : c∣t+1) : ¬c∣k := fun d => by
    have same := unique c cp c2 (fun h => c5 (Finset.mem_singleton.mp h)) r hr t ht (shift d) div
    omega
  have exQ : ¬q∣k := spent q cut (prime q hq).1 (prime q hq).2 (by omega) hcut cut_le qcut
  refine ⟨r,hr,large,k,hk,k6,?_,?_,exQ,?_,?_,spent⟩
  · intro d
    have same := unique 7 (by decide) (by decide) (by decide) r hr 13 mem13 (shift d) (by decide)
    omega
  · exact fun d => blocked 13 (by decide) (by decide) (by decide) seed13 r hr (shift d)
  · intro d
    exact square p pp p2 p5 r hr (hk ▸ Nat.mul_dvd_mul_left p d)
  · intro c cp c3 c2 c5 d
    have mem := close c cp c2 (fun h => c5 (Finset.mem_singleton.mp h)) r hr (shift d)
    have eq := only c mem (by omega)
    exact exQ (eq ▸ d)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem binary_seed_needs_order_prime {p a d m : ℕ}
    (dp : d.Prime) (d2 : d≠2) (no : ¬d∣a)
    (period : (2:ZMod p)^(d*m)=1) (short : (2:ZMod p)^m≠1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have unity : (2:ZMod p)^(2*a)=1 := by rw [mul_comm,pow_mul,neg]; norm_num
  have aorder := orderOf_dvd_iff_pow_eq_one.mpr unity
  have od : ¬d∣orderOf (2:ZMod p) := fun h => by
    rcases dp.dvd_mul.mp (h.trans aorder) with bad|bad
    · exact d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp bad)
    · exact no bad
  have cop := (Nat.coprime_or_dvd_of_prime dp _).resolve_right od
  have short_dvd : orderOf (2:ZMod p)∣m :=
    cop.symm.dvd_of_dvd_mul_left (orderOf_dvd_iff_pow_eq_one.mpr period)
  exact short (orderOf_dvd_iff_pow_eq_one.mp short_dvd)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_seed_odd_cycle {p e m : ℕ} (evenE : Even e) (odd : Odd m)
    (period : (5:ZMod p)^(2*m)=1) (distinct : (-1:ZMod p) ≠ 1) : ¬p∣1+5^e := by
  intro d
  have z := (ZMod.natCast_eq_zero_iff (1+5^e) p).mpr d
  push_cast at z
  have neg : (5:ZMod p)^e = -1 := by linear_combination z
  have exponent : 2*(e/2)=e := by have := Nat.even_iff.mp evenE; omega
  apply distinct
  calc
    _ = ((5:ZMod p)^e)^m := by rw [neg,odd.neg_one_pow]
    _ = ((5:ZMod p)^(2*m))^(e/2) := by
      rw [←pow_mul,←pow_mul]
      congr 1
      calc
        e*m = (2*(e/2))*m := by rw [exponent]
        _ = (2*m)*(e/2) := by ring
    _ = 1 := by rw [period,one_pow]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_first_third_unseeded {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2)
    (names : r=859 ∨ r=457 ∨ r=34261 ∨ r=6007) :
    ¬r∣2^a+1 ∧ ¬r∣1+5^e := by
  obtain ⟨noThree,_,noNineteen⟩ := five_terminal_binary_sieve prime balance low terminal
  have evenA := Nat.even_iff.mpr (by omega : a%2=0)
  have evenE := Nat.even_iff.mpr (by omega : e%2=0)
  rcases names with rfl|rfl|rfl|rfl
  · exact five_terminal_unseeded_of_mod_four (by norm_num) (by decide) evenA evenE (by decide)
  · refine ⟨binary_seed_needs_order_prime (d:=19) (m:=4) (by decide) (by decide)
      noNineteen (by decide +kernel) (by decide +kernel),?_⟩
    intro d
    have z := (ZMod.natCast_eq_zero_iff (1+5^e) 457).mpr d
    push_cast at z
    have neg : (5:ZMod 457)^e = -1 := by linear_combination z
    have half : Odd (e/2) := Nat.odd_iff.mpr (by omega)
    have hz : ((5:ZMod 457)^e)^(2*19) = ((5:ZMod 457)^(4*19))^(e/2) := by
      rw [←pow_mul,←pow_mul]
      congr 1
      omega
    rw [neg,(show Even (2*19:ℕ) by decide).neg_one_pow,
      (show (5:ZMod 457)^(4*19)=-1 by decide +kernel),half.neg_one_pow] at hz
    exact (by decide : (1:ZMod 457)≠ -1) hz
  · exact ⟨binary_seed_needs_order_prime (d:=3) (m:=11420) (by decide) (by decide)
      noThree (by decide +kernel) (by decide +kernel),
      five_seed_odd_cycle (m:=2855) evenE (by decide) (by decide +kernel) (by decide)⟩
  · exact five_terminal_unseeded_of_mod_four (by norm_num) (by decide) evenA evenE (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem certified_cofactor {p k cutoff first : ℕ} {D C : Finset ℕ}
    (kp : (p*k-1).Prime) (rem : k%6=2) (excluded : ∀ d∈D, ¬d∣k)
    (certificate : ∀ i : Fin cutoff, i.val%6=2 → (∀ d∈D, ¬d∣i.val) →
      i.val=first ∨ ∃ d∈C, 1<d ∧ d<p*i.val-1 ∧ d∣p*i.val-1) :
    k=first ∨ cutoff≤k := by
  by_cases small : k<cutoff
  · rcases certificate ⟨k,small⟩ rem excluded with hit|⟨d,_,lo,hi,div⟩
    · exact Or.inl hit
    · change d < p*k-1 at hi
      change d ∣ p*k-1 at div
      rcases (Nat.dvd_prime kp).mp div with one | all <;> omega
  · exact Or.inr (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem excluded_small_cofactors {k : ℕ} (s7 : ¬7∣k) (s13 : ¬13∣k)
    (noOdd : ∀ p : ℕ, p.Prime → p%3=2 → p≠2 → p≠5 → ¬p∣k) :
    ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k := by
  have data : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), d=7 ∨ d=13 ∨
      (d.Prime ∧ d%3=2 ∧ d≠2 ∧ d≠5) := by decide +kernel
  intro d hd
  rcases data d hd with rfl|rfl|⟨pr,c3,c2,c5⟩
  · exact s7
  · exact s13
  · exact noOdd d pr c3 c2 c5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_43 {k : ℕ} (kp : (43*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=20 ∨ 74≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,23}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_229 {k : ℕ} (kp : (229*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=2 ∨ 8≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:=∅) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_463 {k : ℕ} (kp : (463*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=74 ∨ 80≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,47,73}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_751 {k : ℕ} (kp : (751*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=8 ∨ 38≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={7,19,23}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_859 {k : ℕ} (kp : (859*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 8≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={17}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_457 {k : ℕ} (kp : (457*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 80≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,11,13,29,73}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_34261 {k : ℕ} (kp : (34261*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 2≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:=∅) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check_cofactor_6007 {k : ℕ} (kp : (6007*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 74≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,17,19,41,131}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_named_pair_unseeded {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hp : p∈P)
    (names : p=43 ∨ p=229 ∨ p=463 ∨ p=751) : ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have evenA := Nat.even_iff.mpr (by omega : a%2=0)
  have evenE := Nat.even_iff.mpr (by omega : e%2=0)
  have pp := prime p hp
  rcases names with rfl|rfl|rfl|rfl
  · exact five_terminal_unseeded_of_mod_four pp.1 pp.2 evenA evenE (by decide)
  · exact five_terminal_229_unseeded prime balance low terminal
  · exact five_terminal_unseeded_of_mod_four pp.1 pp.2 evenA evenE (by decide)
  · exact five_terminal_unseeded_of_mod_four pp.1 pp.2 evenA evenE (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_small_pair_paths {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hp : p∈P) (hq : q∈P)
    (qmin : 5<q) (qlt : q<p) (qShift : q∣p+1) (only : ∀ r ∈ P, 3∣r+1 → r=q)
    (names : p=43 ∨ p=229 ∨ p=463 ∨ p=751) :
    ∃ r ∈ P, p<r ∧ ∃ k, r+1=p*k ∧ k%6=2 ∧
      (p=43 → r=859 ∨ 3181 ≤ r) ∧ (p=229 → r=457 ∨ 1831 ≤ r) ∧
      (p=463 → r=34261 ∨ 37039 ≤ r) ∧ (p=751 → r=6007 ∨ 28537 ≤ r) ∧
      (r=859 ∨ r=457 ∨ r=34261 ∨ r=6007 →
        ∃ s ∈ P, r < s ∧ ∃ j, s+1=r*j ∧ j%6=2 ∧
          (r=859 → 6871 ≤ s) ∧ (r=457 → 36559 ≤ s) ∧
          (r=34261 → 68521 ≤ s) ∧ (r=6007 → 444517 ≤ s)) := by
  obtain ⟨bin,five⟩ := five_terminal_named_pair_unseeded prime balance low terminal hp names
  have pmin : 13<p := by rcases names with h|h|h|h <;> omega
  obtain ⟨r,hr,pr,k,eq,m,s7,s13,_,_,res,_⟩ :=
    five_terminal_next_supplier prime balance terminal hq hp pmin qmin
      qlt hp le_rfl qShift only bin five
  have pp : (p*k-1).Prime := (show r=p*k-1 by omega) ▸ (prime r hr).1
  have out := excluded_small_cofactors s7 s13 res
  refine ⟨r,hr,pr,k,eq,m,?_,?_,?_,?_,?_⟩
  · intro h
    subst p
    rcases check_cofactor_43 pp m out with hit|large <;> omega
  · intro h
    subst p
    rcases check_cofactor_229 pp m out with hit|large <;> omega
  · intro h
    subst p
    rcases check_cofactor_463 pp m out with hit|large <;> omega
  · intro h
    subst p
    rcases check_cofactor_751 pp m out with hit|large <;> omega
  · intro first
    obtain ⟨nB,nF⟩ := five_terminal_first_third_unseeded prime balance low terminal first
    obtain ⟨s,hs,rs,j,eqS,mS,t7,t13,_,_,resS,_⟩ :=
      five_terminal_next_supplier prime balance terminal hq hr (by omega) qmin
        (by omega) hp pr.le qShift only nB nF
    have ppS : (r*j-1).Prime := (show s=r*j-1 by omega) ▸ (prime s hs).1
    have outS := excluded_small_cofactors t7 t13 resS
    refine ⟨s,hs,rs,j,eqS,mS,?_,?_,?_,?_⟩
    · intro h
      subst r
      rcases check_cofactor_859 ppS mS outS with hit|large <;> omega
    · intro h
      subst r
      rcases check_cofactor_457 ppS mS outS with hit|large <;> omega
    · intro h
      subst r
      rcases check_cofactor_34261 ppS mS outS with hit|large <;> omega
    · intro h
      subst r
      rcases check_cofactor_6007 ppS mS outS with hit|large <;> omega

end TerminalNamedPaths

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1

-- One power seed supplies p. In particular p is 1 modulo 12.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    padicValNat 2 n % 4 = 2 →
    n.factorization 5 % 4 = 2 →
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    (∑ t ∈ P, (t+1).factorization 2) = a →
    1 + (∑ t ∈ P, (t+1).factorization 5) = e →
    (∀ d ∈ ({3,5,7,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113} : Finset ℕ), ¬d ∣ a) →
    (∀ d ∈ ({43,61,67,71,73,79,83,97,101,107} : Finset ℕ), ¬d ∣ e) →
    (∀ s : ℕ, s.Prime → s ∣ 2^a+1 → s=5 ∨ s%12=1) →
    (∀ s : ℕ, s.Prime → s ∣ 1+5^e → s=2 ∨ s%12=1) →
    ∀ q p k : ℕ, q∈P → p∈P → 3 ∣ q+1 → p+1=q*k → k%6=4 →
    ((q=11 ∧ 109≤p) ∨ (q=23 ∧ 367≤p) ∨ (q=29 ∧ 811≤p) ∨
     (q=47 ∧ 1033≤p) ∨ (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p)) →
    p%12=1 → (p ∣ 2^a+1 ∨ p ∣ 1+5^e) → (∀ r ∈ P, ¬p ∣ r+1) → a≤A

-- A third simple prime supplies p. The four smallest pairs have explicit successor bounds.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    padicValNat 2 n % 4 = 2 →
    n.factorization 5 % 4 = 2 →
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    (∑ t ∈ P, (t+1).factorization 2) = a →
    1 + (∑ t ∈ P, (t+1).factorization 5) = e →
    (∀ d ∈ ({3,5,7,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113} : Finset ℕ), ¬d ∣ a) →
    (∀ d ∈ ({43,61,67,71,73,79,83,97,101,107} : Finset ℕ), ¬d ∣ e) →
    (∀ s : ℕ, s.Prime → s ∣ 2^a+1 → s=5 ∨ s%12=1) →
    (∀ s : ℕ, s.Prime → s ∣ 1+5^e → s=2 ∨ s%12=1) →
    ∀ q p k : ℕ, q∈P → p∈P → 3 ∣ q+1 → p+1=q*k → k%6=4 →
    ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
     (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
     (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p)) →
    ¬p ∣ 2^a+1 → ¬p ∣ 1+5^e →
    (∃ r ∈ P, p < r ∧ ∃ j : ℕ, r+1=p*j ∧ j%6=2 ∧
      ¬7 ∣ j ∧ ¬13 ∣ j ∧ ¬q ∣ j ∧ ¬p ∣ j ∧
      (∀ c : ℕ, c.Prime → c%3=2 → c≠2 → c≠5 → ¬c ∣ j) ∧
    (p=43 ∨ p=229 ∨ p=463 ∨ p=751 →
      (p=43 → r=859 ∨ 3181≤r) ∧ (p=229 → r=457 ∨ 1831≤r) ∧
      (p=463 → r=34261 ∨ 37039≤r) ∧ (p=751 → r=6007 ∨ 28537≤r) ∧
      (r=859 ∨ r=457 ∨ r=34261 ∨ r=6007 →
        ∃ s ∈ P, r < s ∧ ∃ j, s+1=r*j ∧ j%6=2 ∧
          (r=859 → 6871 ≤ s) ∧ (r=457 → 36559 ≤ s) ∧
          (r=34261 → 68521 ≤ s) ∧ (r=6007 → 444517 ≤ s)))) →
    a≤A

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn repeated emin esieve asieve evenA evenE three seven alternatives unique35
    ex136 ex172 low terminal
  rintro ⟨q,qn,p,pn,k,dq,eq,k6,names⟩
  obtain ⟨prime,five_absent,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  have namesPos : 5<q ∧ q<p ∧ 13<p := by
    rcases names with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
  obtain ⟨qmin,qlt,pmin⟩ := namesPos
  have simpleMem (r : ℕ) (rmin : 5<r) (mem : r∈n.primeFactors) : r∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,mem⟩,
      fun h => by have := Finset.mem_singleton.mp h; omega⟩
  have hq := simpleMem q qmin qn
  have hp := simpleMem p (by omega) pn
  have qShift : q ∣ p+1 := ⟨k,eq⟩
  obtain ⟨_,_,unique,binBlocked,_,_,_,fiveBlocked⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) balance
  have only (r : ℕ) (hr : r∈P) (d : 3∣r+1) : r=q :=
    unique 3 (by decide) (by decide) (by decide) r hr q hq d dq
  have qm : q%3=2 := by omega
  have p5 : p∉({5}:Finset ℕ) := fun h => by have := Finset.mem_singleton.mp h; omega
  obtain ⟨qp2,qp5⟩ := TerminalNamedPaths.five_terminal_exponent_budgets prime five_absent balance low terminal
  obtain ⟨binaryClass,fiveClass⟩ := TerminalNamedPaths.five_terminal_seed_classes prime five_absent
    balance low terminal hq qm only
  obtain ⟨binarySieve,fiveSieve⟩ := TerminalNamedPaths.five_terminal_dual_sieve prime five_absent
    balance low terminal hq qm only
  by_cases source : p∣2^padicValNat 2 n+1 ∨ p∣1+5^n.factorization 5
  · have pp := prime p hp
    have modP : p%12=1 := by
      rcases source with bin|five
      · exact (binaryClass p pp.1 bin).resolve_left (by omega)
      · exact (fiveClass p pp.1 five).resolve_left pp.2
    have blocked (r : ℕ) (hr : r∈P) : ¬p∣r+1 := by
      rcases source with bin|five
      · exact binBlocked p pp.1 pp.2 p5 bin r hr
      · exact fiveBlocked p pp.1 pp.2 p5 five r hr
    have notFirst : ¬(p=43 ∨ p=229 ∨ p=463 ∨ p=751) := by
      intro small
      obtain ⟨noTwo,noFive⟩ := TerminalNamedPaths.five_terminal_named_pair_unseeded
        prime balance low terminal hp small
      exact source.elim noTwo noFive
    have refined :     ((q=11 ∧ 109≤p) ∨ (q=23 ∧ 367≤p) ∨ (q=29 ∧ 811≤p) ∨
     (q=47 ∧ 1033≤p) ∨ (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p)) := by
      rcases names with ⟨h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩|v
      · exact Or.inl ⟨h,r.resolve_left (fun eq => notFirst (Or.inl eq))⟩
      · exact Or.inr (Or.inl ⟨h,r.resolve_left (fun eq => notFirst (Or.inr (Or.inl eq)))⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h,r.resolve_left (fun eq => notFirst (Or.inr (Or.inr (Or.inl eq))))⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,r.resolve_left (fun eq => notFirst (Or.inr (Or.inr (Or.inr eq))))⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr v)))
    exact (hA n hn repeated emin esieve evenA evenE three seven alternatives unique35
      low terminal qp2 qp5 binarySieve fiveSieve binaryClass fiveClass
      q p k hq hp dq eq k6 refined modP source blocked).trans (le_max_left A B)
  · have noTwo : ¬p∣2^padicValNat 2 n+1 := fun d => source (Or.inl d)
    have noFive : ¬p∣1+5^n.factorization 5 := fun d => source (Or.inr d)
    obtain ⟨r,hr,pr,j,rEq,jmod,no7,no13,noQ,noP,noOther,_⟩ :=
      TerminalNamedPaths.five_terminal_next_supplier prime balance terminal hq hp pmin
        qmin qlt hp le_rfl qShift only noTwo noFive
    refine (hB n hn repeated emin esieve evenA evenE three seven alternatives unique35
      low terminal qp2 qp5 binarySieve fiveSieve binaryClass fiveClass
      q p k hq hp dq eq k6 names noTwo noFive
      ⟨r,hr,pr,j,rEq,jmod,no7,no13,noQ,noP,noOther,?_⟩).trans (le_max_right A B)
    intro small
    obtain ⟨r',hr',_,j',eq',_,exactBounds⟩ := TerminalNamedPaths.five_terminal_small_pair_paths
      prime balance low terminal hp hq qmin qlt qShift only small
    have same := unique p (prime p hp).1 (prime p hp).2 p5 r hr r' hr' ⟨j,rEq⟩ ⟨j',eq'⟩
    exact same.symm ▸ exactBounds

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1
