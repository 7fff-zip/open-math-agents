import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-! Prime multiplicities and secondary exponents in the 7927 branch. -/

/- Congruence obstructions for the odd part of the exponent on 257. -/

namespace Five257Levels
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)

/-- Repeated squaring keeps the computation in the residue ring. -/
private theorem squarings {G : Type*} [Monoid G] (x : G) (k : ℕ) :
    (fun z : G => z*z)^[k] x = x^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ (2:ℕ) k,pow_mul,pow_two]

/-- An odd extension of any checked index retains all its divisors. -/
private theorem lift_residue {q k h u : ℕ} (ou : Odd u) (div : h∣u)
    (w : (fun z : ZMod q => z*z)^[k] ((257:ZMod q)^h) = -1) :
    q ∣ 1+257^(2^k*u) := by
  obtain ⟨v,hv⟩ := div
  have ov := ou.of_dvd_nat (show v∣u by rw [hv]; exact dvd_mul_left _ _)
  have raw : q∣1+257^(2^k*h) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [Nat.mul_comm (2^k) h,pow_mul,← squarings,w]
    simp
  have extend := ov.nat_add_dvd_pow_add_pow (257^(2^k*h)) 1
  rw [one_pow,←pow_mul, Nat.mul_assoc,←hv] at extend
  exact raw.trans (by simpa only [Nat.add_comm] using extend)

/-- A positive divisor congruent to two modulo three has a prime divisor
congruent to two. If it is coprime to 2, 5 and 257 that prime would supply
a second copy of three, already supplied by five. -/
theorem forbidden_divisor {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {z : ℕ} (off : ¬2∣z ∧ ¬5∣z ∧ ¬257∣z) (mod3 : z%3=2) : ¬z∣1+257^e := by
  intro dz
  obtain ⟨p,hp,div,pm⟩ := exists_prime_mod3 z mod3
  have n2 : p≠2 := fun eq => off.1 (eq ▸ div)
  have n5 : p≠5 := fun eq => off.2.1 (eq ▸ div)
  have n257 : p∉({257}:Finset ℕ) := fun mem => off.2.2 (Finset.mem_singleton.mp mem ▸ div)
  obtain ⟨_,_,unique,_,_,_,seed,_⟩ := facts pr (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) E
  exact n5 (unique 3 (by decide) (by decide) (by decide) p (seed p hp n2 n257 (div.trans dz))
    5 five (by omega) (by decide))

/-- The ordinary support has no prime strictly below 7927 outside its
nine fixed primes. This also excludes any supplier of such a missing prime. -/
private theorem forbidden_edge {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (po : p≠2 ∧ p≠257)
    (ro : r≠2 ∧ r≠257 ∧ r∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ∧ r<7927)
    (edge : r∣p+1) : ¬p∣1+257^e := by
  intro dv
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts pr (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) E
  have inP := seed p hp po.1 (by simpa using po.2) dv
  have rP := child r hr ro.1 (by simpa using ro.2.1) p inP edge
  exact ro.2.2.2.not_ge (gap r rP ro.2.2.1)

private theorem square_acc {G : Type*} [Monoid G] (w e : ℕ) (b y : G) (he : e<2^w) :
    Nat.rec (motive := fun _ => ℕ → G → G → G) (fun _ _ t => t)
      (fun _ rec i x t => rec (i/2) (x*x) (if i%2=0 then t else t*x)) w e b y = y*b^e := by
  induction w generalizing e b y with
  | zero =>
    have e0 : e=0 := by simpa using he
    subst e
    simp
  | succ w ih =>
    have hs : e/2<2^w := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa [pow_succ] using he)
    simp only [ih _ _ _ hs]
    have rep := Nat.mod_add_div e 2
    by_cases even : e%2=0
    · rw [if_pos even,←pow_two,←pow_mul]
      rw [even,zero_add] at rep
      rw [rep]
    · rw [if_neg even,←pow_two,←pow_mul,mul_assoc,←pow_succ']
      congr 2
      omega

private theorem certify_prime (p g w : ℕ) (fs : List ℕ) (limit : p ≤ 2^w) (fac : fs.prod = p-1)
    (pr : ∀ q ∈ fs, q.Prime) :
    let power (e : ℕ) := Nat.rec (motive := fun _ => ℕ → ZMod p → ZMod p → ZMod p)
      (fun _ _ t => t) (fun _ rec i x t => rec (i/2) (x*x) (if i%2=0 then t else t*x)) w e g 1
    power (p-1) = 1 → fs.dedup.all (fun q => decide (power ((p-1)/q) ≠ 1)) = true → p.Prime := by
  intro power whole parts
  have ev (e : ℕ) (he : e ≤ p-1) : power e = (g : ZMod p)^e := by
    have h : e<2^w := by have := Nat.two_pow_pos w; omega
    simpa [power] using square_acc w e (g : ZMod p) 1 h
  apply lucas_primality p (g : ZMod p) (by rwa [ev _ le_rfl] at whole)
  intro q hq dv
  have d : q ∣ (fs : Multiset ℕ).prod := by simpa only [Multiset.prod_coe,fac] using dv
  obtain ⟨r,hr,dd⟩ := hq.prime.exists_mem_multiset_dvd d
  have hrl : r ∈ fs := hr
  have eq := (Nat.prime_dvd_prime_iff_eq hq (pr r hrl)).mp dd
  subst r
  have test := of_decide_eq_true (List.all_eq_true.mp parts q (List.mem_dedup.mpr hrl))
  rwa [ev _ (Nat.div_le_self _ _)] at test

private theorem witness_prime_2 : Nat.Prime 2 := by norm_num
private theorem witness_prime_3 : Nat.Prime 3 := by norm_num
private theorem witness_prime_5 : Nat.Prime 5 := by norm_num
private theorem witness_prime_11 : Nat.Prime 11 := by norm_num
private theorem witness_prime_13 : Nat.Prime 13 := by norm_num
private theorem witness_prime_19 : Nat.Prime 19 := by norm_num
private theorem witness_prime_23 : Nat.Prime 23 := by norm_num
private theorem witness_prime_37 : Nat.Prime 37 := by norm_num
private theorem witness_prime_41 : Nat.Prime 41 := by norm_num
private theorem witness_prime_43 : Nat.Prime 43 := by norm_num
private theorem witness_prime_59 : Nat.Prime 59 := by norm_num
private theorem witness_prime_73 : Nat.Prime 73 := by norm_num
private theorem witness_prime_79 : Nat.Prime 79 := by norm_num
private theorem witness_prime_101 : Nat.Prime 101 := by norm_num
private theorem witness_prime_131 : Nat.Prime 131 := by norm_num
private theorem witness_prime_281 : Nat.Prime 281 := by norm_num
private theorem witness_prime_613 : Nat.Prime 613 := by norm_num
private theorem witness_prime_769 : Nat.Prime 769 := by norm_num
private theorem witness_prime_7681 : Nat.Prime 7681 := by norm_num
private theorem witness_prime_319489 : Nat.Prime 319489 :=
  certify_prime 319489 23 19 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_13, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_786433 : Nat.Prime 786433 :=
  certify_prime 786433 10 20 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_1130497 : Nat.Prime 1130497 :=
  certify_prime 1130497 5 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_23, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_1345537 : Nat.Prime 1345537 :=
  certify_prime 1345537 5 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 73] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_3, witness_prime_73, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_2101249 : Nat.Prime 2101249 :=
  certify_prime 2101249 7 22 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_3, witness_prime_3, witness_prime_19, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_17707009 : Nat.Prime 17707009 :=
  certify_prime 17707009 7 25 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 131] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_11, witness_prime_131, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_143185921 : Nat.Prime 143185921 :=
  certify_prime 143185921 13 28 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 59, 79] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_5, witness_prime_59, witness_prime_79, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_2717908993 : Nat.Prime 2717908993 :=
  certify_prime 2717908993 5 32 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_3, witness_prime_3, witness_prime_3, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_66035122177 : Nat.Prime 66035122177 :=
  certify_prime 66035122177 5 36 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 41] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_41, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem witness_prime_474989023199233 : Nat.Prime 474989023199233 :=
  certify_prime 474989023199233 5 49 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_2, witness_prime_3, witness_prime_3, witness_prime_3, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem exclude_5 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^5*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[5] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=65537) (by decide) (by decide)) (product_at (q:=65537) (by decide +kernel))

private theorem exclude_6 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^6*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[6] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_769 witness_prime_11 (by decide) (by decide) (by decide)) (product_at (q:=769) (by decide +kernel))

private theorem exclude_7 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^7*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[7] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_7681 witness_prime_23 (by decide) (by decide) (by decide)) (product_at (q:=7681) (by decide +kernel))

private theorem exclude_8 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^8*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[8] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=25601) (by decide) (by decide)) (product_at (q:=25601) (by decide +kernel))

private theorem exclude_9 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^9*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[9] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=40961) (by decide) (by decide)) (product_at (q:=40961) (by decide +kernel))

private theorem exclude_11 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^11*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[11] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=114689) (by decide) (by decide)) (product_at (q:=114689) (by decide +kernel))

private theorem exclude_12 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^12*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[12] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_319489 witness_prime_43 (by decide) (by decide) (by decide)) (product_at (q:=319489) (by decide +kernel))

private theorem exclude_13 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^13*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[13] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=124665857) (by decide) (by decide)) (product_at (q:=124665857) (by decide +kernel))

private theorem exclude_14 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^14*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[14] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=163841) (by decide) (by decide)) (product_at (q:=163841) (by decide +kernel))

private theorem exclude_15 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^15*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[15] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=11272193) (by decide) (by decide)) (product_at (q:=11272193) (by decide +kernel))

private theorem exclude_16 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^16*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[16] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_786433 witness_prime_11 (by decide) (by decide) (by decide)) (product_at (q:=786433) (by decide +kernel))

private theorem exclude_17 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^17*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[17] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=409993217) (by decide) (by decide)) (product_at (q:=409993217) (by decide +kernel))

private theorem exclude_18 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^18*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[18] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=26214401) (by decide) (by decide)) (product_at (q:=26214401) (by decide +kernel))

private theorem exclude_20 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^20*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[20] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=715128833) (by decide) (by decide)) (product_at (q:=715128833) (by decide +kernel))

private theorem exclude_21 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^21*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[21] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=10410262529) (by decide) (by decide)) (product_at (q:=10410262529) (by decide +kernel))

private theorem exclude_24 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^24*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[24] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_2717908993 witness_prime_281 (by decide) (by decide) (by decide)) (product_at (q:=2717908993) (by decide +kernel))

private theorem exclude_28 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^28*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[28] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_66035122177 witness_prime_613 (by decide) (by decide) (by decide)) (product_at (q:=66035122177) (by decide +kernel))

private theorem exclude_36 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^36*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[36] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_divisor pr five E (z:=762236435955713) (by decide) (by decide)) (product_at (q:=762236435955713) (by decide +kernel))

private theorem exclude_43 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^43*u) (ou : Odd u) : False := by
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[43] ((257:ZMod q)^1)=-1) : q∣1+257^e := eu ▸ lift_residue ou (one_dvd _) w
  exact (forbidden_edge pr E gap witness_prime_474989023199233 witness_prime_101 (by decide) (by decide) (by decide)) (product_at (q:=474989023199233) (by decide +kernel))

private theorem odd_10 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^10*u) (ou : Odd u) : ∀ h∈({3,17,19,23,53,59,71,73,79,97,109,113,127,131}:Finset ℕ), ¬h∣u := by
  intro h mem hu
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[10] ((257:ZMod q)^h)=-1) : q∣1+257^e := eu ▸ lift_residue ou hu w
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (forbidden_edge pr E gap witness_prime_1130497 witness_prime_37 (by decide) (by decide) (by decide)) (product_at (q:=1130497) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=526661633) (by decide) (by decide)) (product_at (q:=526661633) (by decide +kernel))
  · exact (forbidden_edge pr E gap witness_prime_2101249 witness_prime_41 (by decide) (by decide) (by decide)) (product_at (q:=2101249) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=188417) (by decide) (by decide)) (product_at (q:=188417) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=20248883201) (by decide) (by decide)) (product_at (q:=20248883201) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=120833) (by decide) (by decide)) (product_at (q:=120833) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=2243645441) (by decide) (by decide)) (product_at (q:=2243645441) (by decide +kernel))
  · exact (forbidden_edge pr E gap witness_prime_1345537 witness_prime_41 (by decide) (by decide) (by decide)) (product_at (q:=1345537) (by decide +kernel))
  · exact (forbidden_edge pr E gap witness_prime_143185921 witness_prime_11 (by decide) (by decide) (by decide)) (product_at (q:=143185921) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=340695041) (by decide) (by decide)) (product_at (q:=340695041) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=1785857) (by decide) (by decide)) (product_at (q:=1785857) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=925697) (by decide) (by decide)) (product_at (q:=925697) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=520193) (by decide) (by decide)) (product_at (q:=520193) (by decide +kernel))
  · exact (forbidden_edge pr E gap witness_prime_17707009 witness_prime_23 (by decide) (by decide) (by decide)) (product_at (q:=17707009) (by decide +kernel))

private theorem odd_19 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^19*u) (ou : Odd u) : ∀ h∈({13,67,83,109,113,131}:Finset ℕ), ¬h∣u := by
  intro h mem hu
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[19] ((257:ZMod q)^h)=-1) : q∣1+257^e := eu ▸ lift_residue ou hu w
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (forbidden_divisor pr five E (z:=13631489) (by decide) (by decide)) (product_at (q:=13631489) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=70254593) (by decide) (by decide)) (product_at (q:=70254593) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=4351590401) (by decide) (by decide)) (product_at (q:=4351590401) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=61490593793) (by decide) (by decide)) (product_at (q:=61490593793) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=30096228353) (by decide) (by decide)) (product_at (q:=30096228353) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=2747269121) (by decide) (by decide)) (product_at (q:=2747269121) (by decide +kernel))

private theorem odd_22 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^22*u) (ou : Odd u) : ∀ h∈({5,11,71,89,107}:Finset ℕ), ¬h∣u := by
  intro h mem hu
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[22] ((257:ZMod q)^h)=-1) : q∣1+257^e := eu ▸ lift_residue ou hu w
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (forbidden_divisor pr five E (z:=167772161) (by decide) (by decide)) (product_at (q:=167772161) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=645922817) (by decide) (by decide)) (product_at (q:=645922817) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=595591169) (by decide) (by decide)) (product_at (q:=595591169) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=164248944641) (by decide) (by decide)) (product_at (q:=164248944641) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=897581057) (by decide) (by decide)) (product_at (q:=897581057) (by decide +kernel))

private theorem odd_23 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^23*u) (ou : Odd u) : ∀ h∈({7,31,101,127,131}:Finset ℕ), ¬h∣u := by
  intro h mem hu
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[23] ((257:ZMod q)^h)=-1) : q∣1+257^e := eu ▸ lift_residue ou hu w
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (forbidden_divisor pr five E (z:=19847446529) (by decide) (by decide)) (product_at (q:=19847446529) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=378108116993) (by decide) (by decide)) (product_at (q:=378108116993) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=593074585601) (by decide) (by decide)) (product_at (q:=593074585601) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=2130706433) (by decide) (by decide)) (product_at (q:=2130706433) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=4395630593) (by decide) (by decide)) (product_at (q:=4395630593) (by decide +kernel))

private theorem odd_25 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    {u : ℕ} (eu : e=2^25*u) (ou : Odd u) : ∀ h∈({7,17,37,41,43,53,101,107,113,137}:Finset ℕ), ¬h∣u := by
  intro h mem hu
  have product_at {q : ℕ} (w : (fun z : ZMod q => z*z)^[25] ((257:ZMod q)^h)=-1) : q∣1+257^e := eu ▸ lift_residue ou hu w
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (forbidden_divisor pr five E (z:=469762049) (by decide) (by decide)) (product_at (q:=469762049) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=2281701377) (by decide) (by decide)) (product_at (q:=2281701377) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=2483027969) (by decide) (by decide)) (product_at (q:=2483027969) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=376950489089) (by decide) (by decide)) (product_at (q:=376950489089) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=2885681153) (by decide) (by decide)) (product_at (q:=2885681153) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=49794777089) (by decide) (by decide)) (product_at (q:=49794777089) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=13555990529) (by decide) (by decide)) (product_at (q:=13555990529) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=14361296897) (by decide) (by decide)) (product_at (q:=14361296897) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=106166222849) (by decide) (by decide)) (product_at (q:=106166222849) (by decide +kernel))
  · exact (forbidden_divisor pr five E (z:=18387828737) (by decide) (by decide)) (product_at (q:=18387828737) (by decide +kernel))

theorem exponent_profile {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (gap : ∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q)
    (e0 : 0<e) (em : e%32=0) :
    let k := e.factorization 2
    let u := ordCompl[2] e
    (k=10 ∨ 19≤k) ∧ k∉({20,21,24,28,36,43}:Finset ℕ) ∧
      ∀ h∈(if k=10 then ({3,17,19,23,53,59,71,73,79,97,109,113,127,131}:Finset ℕ) else if k=19 then ({13,67,83,109,113,131}:Finset ℕ) else if k=22 then ({5,11,71,89,107}:Finset ℕ) else if k=23 then ({7,31,101,127,131}:Finset ℕ) else if k=25 then ({7,17,37,41,43,53,101,107,113,137}:Finset ℕ) else ∅), ¬h∣u := by
  let k := e.factorization 2
  let u := ordCompl[2] e
  have eu : e=2^k*u := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have ou : Odd u := Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two e0.ne'; change ¬2∣u at this; omega)
  have large : 5≤k := (Nat.prime_two.pow_dvd_iff_le_factorization e0.ne').mp (show 2^5∣e from Nat.dvd_iff_mod_eq_zero.mpr em)
  have no5 : k≠5 := fun eq => exclude_5 pr five E gap (eq ▸ eu) ou
  have no6 : k≠6 := fun eq => exclude_6 pr five E gap (eq ▸ eu) ou
  have no7 : k≠7 := fun eq => exclude_7 pr five E gap (eq ▸ eu) ou
  have no8 : k≠8 := fun eq => exclude_8 pr five E gap (eq ▸ eu) ou
  have no9 : k≠9 := fun eq => exclude_9 pr five E gap (eq ▸ eu) ou
  have no11 : k≠11 := fun eq => exclude_11 pr five E gap (eq ▸ eu) ou
  have no12 : k≠12 := fun eq => exclude_12 pr five E gap (eq ▸ eu) ou
  have no13 : k≠13 := fun eq => exclude_13 pr five E gap (eq ▸ eu) ou
  have no14 : k≠14 := fun eq => exclude_14 pr five E gap (eq ▸ eu) ou
  have no15 : k≠15 := fun eq => exclude_15 pr five E gap (eq ▸ eu) ou
  have no16 : k≠16 := fun eq => exclude_16 pr five E gap (eq ▸ eu) ou
  have no17 : k≠17 := fun eq => exclude_17 pr five E gap (eq ▸ eu) ou
  have no18 : k≠18 := fun eq => exclude_18 pr five E gap (eq ▸ eu) ou
  have no20 : k≠20 := fun eq => exclude_20 pr five E gap (eq ▸ eu) ou
  have no21 : k≠21 := fun eq => exclude_21 pr five E gap (eq ▸ eu) ou
  have no24 : k≠24 := fun eq => exclude_24 pr five E gap (eq ▸ eu) ou
  have no28 : k≠28 := fun eq => exclude_28 pr five E gap (eq ▸ eu) ou
  have no36 : k≠36 := fun eq => exclude_36 pr five E gap (eq ▸ eu) ou
  have no43 : k≠43 := fun eq => exclude_43 pr five E gap (eq ▸ eu) ou
  change (k=10 ∨ 19≤k) ∧ k∉_ ∧ ∀ h∈_,¬h∣u
  constructor
  · omega
  constructor
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨no20,no21,no24,no28,no36,no43⟩
  · intro h mem
    change h∈(if k=10 then ({3,17,19,23,53,59,71,73,79,97,109,113,127,131}:Finset ℕ) else if k=19 then ({13,67,83,109,113,131}:Finset ℕ) else if k=22 then ({5,11,71,89,107}:Finset ℕ) else if k=23 then ({7,31,101,127,131}:Finset ℕ) else if k=25 then ({7,17,37,41,43,53,101,107,113,137}:Finset ℕ) else ∅) at mem
    by_cases eq10 : k=10
    · exact odd_10 pr five E gap (eq10 ▸ eu) ou h (by simpa [eq10] using mem)
    by_cases eq19 : k=19
    · exact odd_19 pr five E gap (eq19 ▸ eu) ou h (by simpa [eq19] using mem)
    by_cases eq22 : k=22
    · exact odd_22 pr five E gap (eq22 ▸ eu) ou h (by simpa [eq22] using mem)
    by_cases eq23 : k=23
    · exact odd_23 pr five E gap (eq23 ▸ eu) ou h (by simpa [eq23] using mem)
    by_cases eq25 : k=25
    · exact odd_25 pr five E gap (eq25 ▸ eu) ou h (by simpa [eq25] using mem)
    simp [eq10,eq19,eq22,eq23,eq25] at mem

end Five257Levels


/- Charge exported by a prime factor of the repeated prime's own shift. -/

namespace Five257Donor

/-- Reducing the seed exponent modulo the exported multiplicity gives a second,
usually much smaller multiple of the supplier. -/
theorem shortened_multiple {b q U j e : ℕ} (shape : q+1=U*b^j)
    (source : q ∣ b^e+1) : q ∣ U^(e/j)+b^(e%j) := by
  let k := e/j
  let r := e%j
  have split : j*k+r=e := Nat.div_add_mod e j
  have one : U*b^j ≡ 1 [MOD q] := by
    rw [←shape]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).add_right 1
  have reduce : (U*b^j)^k*b^r ≡ b^r [MOD q] := by
    simpa using (one.pow k).mul_right (b^r)
  have eq : U^k*(b^e+1) = (U*b^j)^k*b^r+U^k := by
    calc U^k*(b^e+1) = U^k*(b^(j*k+r)+1) := by rw [split]
      _ = _ := by rw [pow_add,pow_mul,mul_pow]; ring
  have small := (reduce.add_right (U^k)).symm.trans
    (show (U*b^j)^k*b^r+U^k ≡ 0 [MOD q] from by
      rw [←eq]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right source _))
  simpa only [Nat.add_comm] using Nat.modEq_zero_iff_dvd.mp small

theorem cofactor_bound {b q U j e : ℕ} (base : 2≤b) (cofactor : 2≤U) (positive : 0<j)
    (shape : q+1=U*b^j) (source : q∣b^e+1) : (U-1)*b^j ≤ U^(e/j) := by
  have smaller : b^(e%j)<b^j := Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ positive)
  have dvd := shortened_multiple shape source
  have upper := Nat.le_of_dvd (show 0<U^(e/j)+b^(e%j) by positivity) dvd
  have dec : U-1+1=U := by omega
  have eq : (U-1)*b^j+b^j=U*b^j := by rw [←Nat.succ_mul, Nat.succ_eq_add_one,dec]
  omega

theorem quadratic_bound {b q U j e : ℕ} (base : 2≤b) (cofactor : 2≤U) (positive : 0<j)
    (shape : q+1=U*b^j) (source : q∣b^e+1) : b^(j^2)≤U^e := by
  have h := cofactor_bound base cofactor positive shape source
  have one : b^j ≤ (U-1)*b^j := by simpa using Nat.mul_le_mul_right (b^j) (show 1≤U-1 by omega)
  calc b^(j^2) = (b^j)^j := by rw [pow_two,pow_mul]
       _ ≤ (U^(e/j))^j := Nat.pow_le_pow_left (one.trans h) _
       _ ≤ U^e := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e j)

theorem dyadic_charge {q j e : ℕ} (positive : 0<j) (shape : q+1=2*257^j)
    (source : q∣257^e+1) : 8*j^2<e := by
  have h := cofactor_bound (by decide : 2≤257) (by decide : 2≤2) positive shape source
  simp only [Nat.reduceSub,one_mul] at h
  have less : (2:ℕ)^(8*j)<257^j := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) positive.ne'
  have idx : 8*j<e/j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (less.trans_le h)
  have total := Nat.div_mul_le_self e j
  have strict := Nat.mul_lt_mul_of_pos_right idx positive
  nlinarith only [total,strict]

theorem terminal {q k j e : ℕ} (prime : q.Prime) (odd : q≠2) (even : Even e)
    (shape : q+1=2^k*257^j) (source : q∣257^e+1) :
    k=1 ∧ 0<j ∧ Even j ∧ 8*j^2<e := by
  letI : Fact q.Prime := ⟨prime⟩
  obtain ⟨h,eh⟩ := even
  have sum : (257:ZMod q)^e+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (257^e+1) q).mpr source
  have sq : ((257:ZMod q)^h)^2=-1 := by
    rw [←pow_mul,show h*2=e by omega]
    linear_combination sum
  have n3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have qodd := prime.odd_of_ne_two odd
  have flag : q%4=1 := by obtain ⟨v,hv⟩ := qodd; omega
  have k1 : k=1 := by
    by_cases k0 : k=0
    · have eq : q+1=257^j := by simpa [k0] using shape
      have unit : 257^j%2=1 := by rw [Nat.pow_mod]; norm_num
      omega
    by_contra! fail
    have dv : 4∣q+1 := shape ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2≤k)) _
    have rem := Nat.mod_eq_zero_of_dvd dv
    omega
  have simple : q+1=2*257^j := by simpa only [k1,pow_one] using shape
  have pos : 0<j := by by_contra! v; have := prime.two_le; simp [show j=0 by omega] at simple; omega
  have parity : Even j := by
    rcases Nat.even_or_odd j with done | ⟨v,jv⟩
    · exact done
    have one : 257^2 ≡ 1 [MOD 3] := by decide
    have modj : 257^j ≡ 2 [MOD 3] := by
      rw [show j=2*v+1 by omega,pow_succ,pow_mul]
      simpa using (one.pow v).mul (show 257 ≡ 2 [MOD 3] by decide)
    have successor : q+1 ≡ 4 [MOD 3] := by rw [simple]; exact modj.mul_left 2
    change (q+1)%3=1 at successor
    have dvd : 3∣q := by omega
    have q3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dvd
    omega
  exact ⟨k1,pos,parity,dyadic_charge pos simple source⟩

end Five257Donor


/- The zero-charge obstruction for geometric factors of the binary seed.
The Mersenne-leaf estimate is from our earlier event reduction; the analogous
ternary tower is the ternary construction in PR #54273. -/
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.quadruple_tail from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.gap_pair from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.all_blocks from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.split_sources from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.cost_factors from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

namespace Five257Fermat
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

/-- The only conceivable first Mersenne-leaf index is 8d+1, which is
divisible by three. This excludes a terminal consisting purely of twos. -/
theorem quotient_no_pure {d h X u : ℕ} {S : Finset ℕ}
    (d1 : d%3=1) (h3 : 3≤h) (src : (256^d+1)*X=256^(d*h)+1)
    (pr : ∀p∈S,p.Prime ∧ 3<p)
    (bal : X*(∏p∈S,(p+1))=2^u*(∏p∈S,p)) : False := by
  let b := 8*d
  let m := b*(h-1)
  let A := 2^b
  let M := 2^m
  have b8 : 8≤b := by dsimp [b]; omega
  have m8 : 8 ≤ m := by dsimp [m]; exact b8.trans (Nat.le_mul_of_pos_right _ (by omega))
  have ap : 256≤A := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) b8
  have mp : 256≤M := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) m8
  have ae : (256:ℕ)^d=A := by dsimp [A,b]; rw [pow_mul]; norm_num
  have mr : 256^(d*h)=A*M := by
    dsimp [A,M,b,m]
    rw [←pow_add]
    change (2^8)^(_ * _) = _
    rw [←pow_mul]
    have h' : h-1+1=h := by omega
    congr 1
    nlinarith only [congrArg (fun t:ℕ=>8*d*t) h']
  rw [ae,mr] at src
  have below : X<M := by
    by_contra! rev
    have lift := Nat.mul_le_mul_left (A+1) rev
    nlinarith only [lift,src,mp]
  let D:=M-X
  have de : D+X=M := Nat.sub_add_cancel below.le
  have pos : 0<D := Nat.sub_pos_of_lt below
  have exactD : (A+1)*D+1=M := by
    have xx := congrArg (fun z : ℕ=>(A+1)*z) de
    nlinarith only [xx,src]
  have show1 : A*D<M := by nlinarith only [exactD]
  have show2 : 3*M<4*A*D := by
    have a := Nat.mul_le_mul_right D ap
    nlinarith only [a,exactD,pos]
  have mid : M<2*X := by
    have a := Nat.mul_le_mul_right D ap
    nlinarith only [a,exactD,de,pos]
  have den := Finset.prod_pos (s:=S) (f:=fun p:ℕ=>p) (fun p hp=>(pr p hp).1.pos)
  have cmp : (∏p∈S,p)≤∏p∈S,(p+1) := Finset.prod_le_prod' fun p _=>Nat.le_succ p
  have lb : X≤2^u := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X cmp).trans bal.le) den
  have mu : m ≤ u := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    rw [pow_succ] at h
    change 2^u*2≤M at h
    omega
  have mlo : M≤2^u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) mu
  obtain ⟨j,pj,oj,_,lo,hi⟩ := zero_terminal pr (below.trans_le mlo) bal
  have j3 : 3≤j := by have := pj.two_le; obtain ⟨v,hv⟩:=oj; omega
  have two : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) j3
  have scaled := Nat.mul_le_mul_left (2^u-X) two
  have um : u = m := by
    by_contra! bad
    have large := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show m+1≤u by omega)
    rw [pow_succ] at large
    change M*2≤2^u at large
    omega
  subst u
  change M≤D*2^j at lo
  change D*2^j≤3*M at hi
  have bj : b<j := by
    by_contra! rev
    have vv := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rev)
    change D*2^j≤D*A at vv
    nlinarith only [show1,lo,vv]
  have jb : j≤b+1 := by
    by_contra! bad
    have vv := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show b+2≤j by omega))
    rw [pow_add] at vv
    change D*(A*4)≤D*2^j at vv
    nlinarith only [show2,vv,hi]
  have div : 3∣j := by dsimp [b] at bj jb; omega
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pj).mp div
  omega

end Five257Fermat

/- The cost of an ordinary geometric quotient from a square previous index. -/
namespace Five257Fermat
open Finset

/-- For a previous index at least three, divide the mass by 257/256 and
apply the certified negative-window estimate. A second step of the
257-adic progression costs at least 5156. -/
theorem shifted_floor {d h X i c : ℕ} {F : ℚ} (dl : 3≤d) (hl : 3≤h)
    (hit : 0<c) (src : (256^d+1)*X=256^(d*h)+1)
    (fl : 1≤F) (fu : F≤141308844723589/141287244169216)
    (eq : (X:ℚ)*F=(2:ℚ)^i*257^c) : 5156≤c := by
  let A := 256^d
  let m := 8*d*(h-1)
  let M := 2^m
  have ap : 16777216≤A := Nat.pow_le_pow_right (by decide : 0<(256:ℕ)) dl
  have mp : 1<M := Nat.one_lt_pow (by dsimp [m]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)) (by decide : 1<(2:ℕ))
  have am : 256^(d*h)=A*M := by
    dsimp [A,M,m]
    change (2^8)^(d*h)=(2^8)^d*2^(8*d*(h-1))
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    nlinarith only [congrArg (fun z:ℕ=>8*d*z) (show h-1+1=h by omega)]
  rw [am] at src
  change (A+1)*X=A*M+1 at src
  have upper : X<M := by
    by_contra! rev
    have v := Nat.mul_le_mul_left (A+1) rev
    nlinarith only [v,src,mp]
  have lower : 999999*M<1000000*X := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A+1)
    have v := Nat.mul_le_mul_right M (show 1000000≤A by omega)
    nlinarith only [src,v,mp]
  have loq : (999999:ℚ)*2^m<1000000*X := by exact_mod_cast lower
  have hiq : (X:ℚ)<2^m := by exact_mod_cast upper
  have nz : (0:ℚ)<2^m := by positivity
  have gain := mul_le_mul_of_nonneg_left fl (Nat.cast_nonneg X)
  have high := mul_le_mul_of_nonneg_left fu (Nat.cast_nonneg X)
  have low' : (9961/10000:ℚ)*2^m < (X*F)*(256/257:ℚ) := by linarith only [loq,gain,nz]
  have high' : (X*F)*(256/257:ℚ)<(9962636/10000000:ℚ)*2^m := by linarith only [hiq,high,nz]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hit.ne'
  subst c
  have conv : (2:ℚ)^i*257^(k+1)*(256/257)=2^(i+8*(k+1))*(257/256:ℚ)^k := by
    rw [pow_add (2:ℚ) i, pow_mul, show (2:ℚ)^8=256 by norm_num, div_pow, pow_succ (257:ℚ), pow_succ (256:ℚ)]
    field_simp
  rw [eq,conv] at low' high'
  have hh := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.gap_pair low' high'
  omega

private theorem base_floor {h X i c : ℕ} {F : ℚ} (hl : 3≤h)
    (src : 257*X=256^h+1) (fl : 1≤F) (fu : F≤141308844723589/141287244169216)
    (eq : (X:ℚ)*F=(2:ℚ)^i*257^c) : 5155≤c := by
  let m := 8*(h-1)
  let M : ℚ := 2^m
  have sz : (65536:ℚ)≤M := by
    exact pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 16 ≤ m by dsimp [m]; omega)
  have xi : (257:ℚ)*X=256*M+1 := by
    have hq : (257:ℚ)*X=256^h+1 := by exact_mod_cast src
    rw [show h=(h-1)+1 by omega,pow_succ] at hq
    simpa only [M,m,pow_mul, show (2:ℚ)^8=256 by norm_num,mul_comm (256:ℚ)] using hq
  have l : (9961/10000:ℚ)*M<(X:ℚ)*F :=
    (show (9961/10000:ℚ)*M<X by linarith only [xi,sz]).trans_le
      (by have := mul_le_mul_of_nonneg_left fl (Nat.cast_nonneg X); simpa using this)
  have u : (X:ℚ)*F<(9962636/10000000:ℚ)*M :=
    (mul_le_mul_of_nonneg_left fu (Nat.cast_nonneg X)).trans_lt (by linarith only [xi,sz])
  have split : (2:ℚ)^i*257^c=2^(i+8*c)*(257/256:ℚ)^c := by
    rw [pow_add,pow_mul,show (2:ℚ)^8=256 by norm_num,mul_assoc,←mul_pow]
    norm_num
  rw [eq,split] at l u
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.gap_pair l u

theorem geometric_floor {d h X i c : ℕ} {T : Finset ℕ}
    (d1 : d%3=1) (hl : 3≤h) (src : (256^d+1)*X=256^(d*h)+1)
    (pr : ∀p∈T,p.Prime ∧ 3<p) (mass : (∏q∈T,(1+1/(q:ℚ)))≤141308844723589/141287244169216)
    (bal : X*(∏q∈T,(q+1))=2^i*257^c*(∏q∈T,q)) : 5155≤c := by
  have fl : (1:ℚ)≤∏q∈T,(1+1/(q:ℚ)) :=
    Finset.one_le_prod (fun q _ => le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg q)))
  have eq : (X:ℚ)*(∏q∈T,(1+1/(q:ℚ)))=(2:ℚ)^i*257^c := by
    have hb : (X:ℚ)*(∏q∈T,((q:ℚ)+1))=(2:ℚ)^i*(257:ℚ)^c*(∏q∈T,(q:ℚ)) := by
      have cast := congrArg (Nat.cast : ℕ → ℚ) bal
      push_cast at cast
      exact cast
    have pos : 0<∏q∈T,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (pr q hq).1.pos)
    have ratios : (∏q∈T,(1+1/(q:ℚ)))*(∏q∈T,(q:ℚ))=∏q∈T,((q:ℚ)+1) := by
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      have nz : (q:ℚ)≠0 := by exact_mod_cast (pr q hq).1.ne_zero
      field_simp [nz]
    apply mul_right_cancel₀ pos.ne'
    rw [mul_assoc,ratios]
    exact hb
  by_cases one : d=1
  · subst d
    exact base_floor hl (by simpa using src) fl mass eq
  · have pos : 0<c := by
      by_contra! off
      have z : c=0 := by omega
      rw [z,pow_zero,mul_one] at bal
      exact quotient_no_pure d1 hl src pr bal
    exact (show 5155≤5156 by decide).trans (shifted_floor (by omega) hl pos src fl mass eq)

end Five257Fermat

/- Selection of disjoint prime-power factors indexed by odd multiplicities. -/
namespace Five257Fermat
open Finset Polynomial


private theorem prime_power_block {p : ℕ} (pp : p.Prime) (po : Odd p) (k : ℕ) :
    (256^(p^k)+1)*((cyclotomic (p^(k+1)) ℤ).eval (-256)).natAbs = 256^(p^k*p)+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have E := congrArg (Polynomial.eval (-256 : ℤ)) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,(po.pow (n:=k)).neg_pow,
    (po.pow (n:=k+1)).neg_pow] at E
  have EE := congrArg Int.natAbs E
  simp only [Int.natAbs_mul,show -(256:ℤ)^(p^k)-1 = -((256:ℤ)^(p^k)+1) by ring,
    show -(256:ℤ)^(p^(k+1))-1 = -((256:ℤ)^(p^(k+1))+1) by ring,Int.natAbs_neg] at EE
  rw [←pow_succ]
  have absPow (z : ℕ) : ((256:ℤ)^z+1).natAbs = 256^z+1 := by exact_mod_cast Int.natAbs_natCast (256^z+1)
  rw [absPow,absPow] at EE
  simpa only [mul_comm] using EE

theorem odd_power_layers {m : ℕ} (om : Odd m) (noThree : ¬3∣m) :
    ∃ L : List ℕ, ∃ Y : ℕ, 256^m+1=L.prod*Y ∧
    L.length = ∑p∈m.primeFactors,(m.factorization p+1)/2 ∧
    ∀ X∈L, ∃ d h : ℕ, d%3=1 ∧ 3≤h ∧ (256^d+1)*X=256^(d*h)+1 := by
  classical
  let I := m.primeFactors.sigma (fun p=>Finset.range ((m.factorization p+1)/2))
  let ix := fun z : (Σ _p : ℕ,ℕ) => z.1^(2*z.2+1)
  let D := I.image ix
  let f := fun v : ℕ => ((cyclotomic v ℤ).eval (-256)).natAbs
  have input {z} (hz : z∈I) := Finset.mem_sigma.mp hz
  have prime {z} (hz : z∈I) := (Nat.mem_primeFactors.mp (input hz).1).1
  have div {z} (hz : z∈I) := (Nat.mem_primeFactors.mp (input hz).1).2.1
  have src {z} (hz : z∈I) : ix z∣m := by
    apply ((prime hz).pow_dvd_iff_le_factorization om.pos.ne').mpr
    have inR := Finset.mem_range.mp (input hz).2
    omega
  have inject : Set.InjOn ix ↑I := by
    rintro ⟨p,j⟩ hp ⟨q,k⟩ hq eq
    have pp := prime hp
    have qq := prime hq
    change p^(2*j+1)=q^(2*k+1) at eq
    have pd : p∣q^(2*k+1) := eq ▸ dvd_pow_self p (by omega)
    have same : p=q := (Nat.prime_dvd_prime_iff_eq pp qq).mp (pp.dvd_of_dvd_pow pd)
    subst q
    have jk := Nat.pow_right_injective pp.two_le eq
    congr 1
    omega
  have sd : D⊆m.divisors := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨src hi,om.pos.ne'⟩
  let L := D.toList.map f
  have prodL := D.prod_map_toList f
  have whole : (∏i∈m.divisors,f i)=256^m+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.all_blocks om
  have divides := Finset.prod_dvd_prod_of_subset D m.divisors f sd
  rw [←prodL,whole] at divides
  obtain ⟨Y,eq⟩ := divides
  refine ⟨L,Y,eq,?_,?_⟩
  · change (D.toList.map f).length=_
    simp only [List.length_map, Finset.length_toList]
    change (I.image ix).card=_
    rw [Finset.card_image_of_injOn inject]
    simp [I,Finset.card_sigma]
  · intro X hX
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hX
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hv)
    let p := i.1
    have pp : p.Prime := prime hi
    have pd : p∣m := div hi
    have po := om.of_dvd_nat pd
    have p2 : 3≤p := by have := pp.two_le; have := Nat.odd_iff.mp po; omega
    have p3 : ¬3∣p := fun d => noThree (d.trans pd)
    have res : p^(2*i.2)%3=1 := by
      rw [pow_mul]
      have pmod : p^2%3=1 := by
        have residues : p%3=1 ∨ p%3=2 := by omega
        rw [sq,Nat.mul_mod]
        rcases residues with e|e <;> rw [e] <;> decide
      rw [Nat.pow_mod (p^2),pmod,one_pow]; decide
    exact ⟨p^(2*i.2),p,res,p2,prime_power_block pp po (2*i.2)⟩

theorem twice_layer_count {m : ℕ} :
    m.primeFactorsList.length ≤ 2*(∑p∈m.primeFactors,(m.factorization p+1)/2) := by
  have count := (ArithmeticFunction.cardFactors_eq_sum_factorization (n:=m)).symm
  change _ ≤ _
  rw [Finset.mul_sum]
  have se : (∑p∈m.primeFactors,m.factorization p)=m.primeFactorsList.length := by
    simpa only [Finsupp.sum,Nat.support_factorization,ArithmeticFunction.cardFactors_apply] using count
  rw [←se]
  exact Finset.sum_le_sum (fun p _ => by omega)

end Five257Fermat

/- Recover the five ordinary boundary factors from the displayed residual abundance. -/
namespace Five257Fermat
open Finset

theorem residual_from_ratio {a e s : ℕ} {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (small : s∈({8191,16447}:Finset ℕ))
    (ratio : (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏q∈R,(1+1/(q:ℚ)))=
        (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ)))) :
    (2^a+1)*(1+257^e)*(137975824384*8*(s+1))*(∏q∈R,(q+1)) =
      2^a*257^e*(139268347*7927*s)*(∏q∈R,q) ∧
    ∀ T ⊆ R, (∏q∈T,(1+1/(q:ℚ)))≤141308844723589/141287244169216 := by
  have casesS : s=8191 ∨ s=16447 := by simpa using small
  have sp : (0:ℚ)<s := by rcases casesS with rfl|rfl <;> norm_num
  let N : ℕ := ∏q∈R,q
  let U : ℕ := ∏q∈R,(q+1)
  let F : ℚ := ∏q∈R,(1+1/(q:ℚ))
  have nz : 0<N := Finset.prod_pos (fun q hq=>(pr q hq).pos)
  have fin : F*(N:ℚ)=U := by
    dsimp [N,U,F]; push_cast
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have q0 : (q:ℚ)≠0 := by exact_mod_cast (pr q hq).ne_zero
    field_simp
  have Fform : F=(U:ℚ)/(N:ℚ) := (eq_div_iff (by exact_mod_cast nz.ne')).mpr fin
  have nqn : (N:ℚ)≠0 := by exact_mod_cast nz.ne'
  have xp : (0:ℚ)<2^a := by positivity
  have yp : (0:ℚ)<257^e := by positivity
  have rhs :
     (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ))) =
       (139268347:ℚ)*7927*s/(137975824384*8*(s+1)) := by
    rcases casesS with rfl|rfl <;> norm_num
  constructor
  · have eq : ((2^a+1:ℚ)*(1+257^e)*(U:ℚ)) / (2^a*257^e*(N:ℚ)) =
          (139268347:ℚ)*7927*s/(137975824384*8*(s+1)) := by
      rw [←rhs,←ratio]
      change _=(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*F
      rw [Fform]
      field_simp
      ring
    have E := (div_eq_div_iff (by positivity) (by positivity)).mp eq
    change (2^a+1)*(1+257^e)*(137975824384*8*(s+1))*U =
      2^a*257^e*(139268347*7927*s)*N
    exact_mod_cast (by linear_combination E :
      ((2:ℚ)^a+1)*(1+257^e)*(137975824384*8*((s:ℚ)+1))*(U:ℚ) =
        2^a*257^e*(139268347*7927*(s:ℚ))*(N:ℚ))
  · intro T sub
    have f1 (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
    have tm : (∏q∈T,(1+1/(q:ℚ)))≤F := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p _ => zero_le_one.trans (f1 p)) (fun p _ _ => f1 p)
    have all : F≤(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*F := by
      have one : (1:ℚ)≤(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) :=
        one_le_mul_of_one_le_of_one_le (by linarith [one_div_pos.mpr xp]) (by linarith [one_div_pos.mpr yp])
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun q _=>zero_le_one.trans (f1 q)) one
    apply (tm.trans (all.trans_eq ratio)).trans
    rcases casesS with rfl|rfl <;> norm_num

end Five257Fermat

/- The aggregate budget on the 7927 branch, including repeated prime powers. -/
namespace Five257Fermat
open Finset


private theorem budget_list (xs : List ℕ) {Y a e D : ℕ} {R : Finset ℕ} (positive : 0<D)
    (pr : ∀q∈R,q.Prime ∧ 3<q)
    (tier : ∀X∈xs, ∀T⊆R,∀i c : ℕ,
      X*(∏p∈T,(p+1))=2^i*257^c*(∏p∈T,p) → 5155≤c)
    (bal : (xs.prod*Y)*(∏q∈R,(q+1))=2^a*257^e*D*(∏q∈R,q)) :
    5155*xs.length ≤ e+5155*D.primeFactorsList.length := by
  induction xs generalizing R a e D with
  | nil => simp
  | cons X xs ih =>
    have eq : X*(xs.prod*Y)*(∏q∈R,(q+1))=(2^a*257^e*D)*(∏q∈R,q) := by
      simpa only [List.prod_cons,mul_assoc] using bal
    obtain ⟨A,AR,B,BR,x,y,xy,ex,ey⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.split_sources R
      (fun q hq=>⟨(pr q hq).1,by have := (pr q hq).2; omega⟩) eq
    obtain ⟨i,c,t,v,ce,dv,xx,yy⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.cost_factors positive xy
    have tp : 0<t := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
    have vp : 0<v := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
    have count : D.primeFactorsList.length=t.primeFactorsList.length+v.primeFactorsList.length := by
      rw [dv]; simpa using (Nat.perm_primeFactorsList_mul tp.ne' vp.ne').length_eq
    have step : 5155≤c+5155*t.primeFactorsList.length := by
      by_cases t1 : t=1
      · rw [xx,t1,mul_one] at ex
        exact (tier X (List.mem_cons_self ..) A AR i c ex).trans (Nat.le_add_right ..)
      · have ne : t.primeFactorsList≠[] := fun h => ((Nat.primeFactorsList_eq_nil t).mp h).elim tp.ne' t1
        have len := List.length_pos_iff.mpr ne
        omega
    rw [yy] at ey
    have other := ih vp (fun q hq => pr q (BR hq))
      (fun W hW T hT => tier W (List.mem_cons_of_mem _ hW) T (hT.trans BR)) ey
    simp only [List.length_cons]
    omega

/-- Every odd prime-power layer, not just its lowest occurrence, can consume a
separate allocation of at least 5155 units. Five prescribed ordinary primes
are the only exceptions. -/
theorem residual_layers {a e s : ℕ} {R : Finset ℕ} (ha : a%16=8) (noThree : ¬3∣a)
    (pr : ∀q∈R,q.Prime ∧ 3<q) (small : s∈({8191,16447}:Finset ℕ))
    (ratio : (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏q∈R,(1+1/(q:ℚ)))=
        (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ)))) :
    5155*(∑p∈(a/8).primeFactors,((a/8).factorization p+1)/2) ≤ e+25775 := by
  let m := a/8
  have om : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have nm : ¬3∣m := by dsimp [m]; omega
  obtain ⟨L,Y,parts,ct,hL⟩ := odd_power_layers om nm
  have initial : 2^a+1=L.prod*Y := by
    rw [show a=8*m by dsimp [m]; omega,pow_mul]
    exact parts
  obtain ⟨eq,cap⟩ := residual_from_ratio (fun q hq=>(pr q hq).1) small ratio
  have lb : (L.prod*(Y*(1+257^e)*(137975824384*8*(s+1))))*(∏q∈R,(q+1)) =
       2^a*257^e*(139268347*7927*s)*(∏q∈R,q) := by
    rw [initial] at eq
    simpa only [mul_assoc] using eq
  have casesS : s=8191 ∨ s=16447 := by simpa using small
  have sp : s.Prime := by rcases casesS with rfl|rfl <;> norm_num
  have bound := budget_list L (show 0<139268347*7927*s by have := sp.pos; positivity) pr (by
    intro X hx T sub i c term
    obtain ⟨d,h,one,large,src⟩ := hL X hx
    exact geometric_floor one large src (fun q hq=>pr q (sub hq)) (cap T sub) term) lb
  have core : (139268347:ℕ).primeFactorsList.length=3 := by decide +kernel
  have sm := Nat.primeFactorsList_prime sp
  have op := Nat.primeFactorsList_prime (show Nat.Prime 7927 by norm_num)
  have c₁ := (Nat.perm_primeFactorsList_mul (show 139268347≠0 by decide) (show 7927≠0 by decide)).length_eq
  have c₂ := (Nat.perm_primeFactorsList_mul (show 139268347*7927≠0 by decide) sp.ne_zero).length_eq
  simp only [List.length_append,core,sm,op,List.length_cons,List.length_nil] at c₁ c₂
  rw [ct,c₂,c₁] at bound
  exact bound

/-- Specialize the bound to the exact support and the actual ratio of #62219 H1. -/
theorem branch_multiplicity {n s : ℕ} :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let K := insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
    a%16=8 →
    (∀ d∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ), ¬d∣a) →
    s∈({8191,16447}:Finset ℕ) →
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏q∈P\insert s K,(1+1/(q:ℚ))) =
        (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ))) →
    5155*(a/8).primeFactorsList.length ≤ 2*(e+25775) := by
  intro a e P K phase sieve small ratio
  have pr (q : ℕ) (hq : q∈P\insert s K) : q.Prime ∧ 3<q := by
    obtain ⟨inP,notin⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨old,_⟩ := Finset.mem_filter.mp inP
    obtain ⟨q2,qn⟩ := Finset.mem_erase.mp old
    have prime := Nat.prime_of_mem_primeFactors qn
    have q3 : q≠3 := fun h => notin (h ▸ Finset.mem_insert_of_mem (by decide : 3∈insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)))
    exact ⟨prime,by have := prime.two_le; omega⟩
  have cost := residual_layers phase (sieve 3 (by decide)) pr small ratio
  have count := twice_layer_count (m:=a/8)
  omega

end Five257Fermat


/- Two refinements of the finite prime-successor envelope in the 4111 branch. -/


namespace Five257Weight
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths (support_cover finite_forest)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem no32887or {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (not257 : 257∉P)
    (ha : 24≤a) (he : 4≤e) (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : ({3,5,7,19,31,223,991,1783,4111,7927,8191}:Finset ℕ)⊆P)
    (gap : ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,8191}:Finset ℕ) → 28428≤p)
    (banned : ∀p∈({32887}:Finset ℕ),p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,8191}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,8191,131071,156217,228223,262111,263167,524221,524287,528391,1048447,1048573,2096893,2113567,2509861,4194271,4226107,4980127,4998943,9960217,9997951,16777183,16842751,16904431,17345023,19278463}
  let R : Finset ℕ := {2,19,257,1783,4111,7927,8191,131071,156217,228223,262111,263167,524221,524287,528391,1048447,1048573,2096893,2113567,2509861,4194271,4226107,4980127,4998943,9960217,9997951,16777183,16842751,16904431,17345023,19278463}
  let W : Finset ℕ := {2,3,5,7,11,13,17,23,29,37,41,47,71,73,83,107,113,127,137,163,167,193,317,353,829,1367,1447,1531,1747}
  let V : Finset ℕ := {19,1783,4111}
  let Z : Finset ℕ := {32887}
  let bs := fun i : ℕ => if i=0 then [] else if i=1 then [1,16,76,256,361,1216,2056,3566,4096,4111,5776,8191,9766,19456,27436,32896,57056,63416,65536,65776,92416,130321,131056,131071,156256,262111,264196,271016,301226,311296,312436,438976,456446,458231,524221,526336,528391,622516,742216,912896,1014656,1048576,1052416,1249736,1254931,1287326,1478656,1484071,2085136,2096896,2097136,2097146,2105336,2500096,2509861,2956951,3525526,4193776,4193786,4194271,4194296,4227136,4336256,4819616,4980736,4998976,5936246,7023616,7303136,7331696,8148956,8387536,8387576,8421376,8452216,8454256,9904396,9960256,9961396,9997886,9997951,10000346,11875456,12716356,14133841,14606336,14659826,16234496,16777216,16838656,16840696,16842751,16900321,16904431,16908536,19920436,19922906,19995776,20078896,20597216,22893176,23658496,23745136] else if i=2 then [2,32,152,257,512,722,2432,4112,7132,7927,8192,8222,11552,16382,19532,33877,38912,54872,65792,92777,114112,126832,131072,131552,156217,184832,260642,262112,262142,263167,312512,524222,524287,528392,542032,602452,622592,624872,877952,912892,916462,1048442,1048447,1052672,1056527,1056782,1245032,1484432,1825792,2029312,2097152,2104832,2105087,2113567,2499472,2509862,2574652,2861647,2957312,2968142,4170272,4193792,4194272,4194292,4210672,4226107,4336237,4980127,5000192,5019722,5913902,7051052,8387552,8387572,8388542,8388592,8454272,8672512,9639232,9960217,9961472,9997952,11872492,12229597,14047232,14606272,14663392,16297912,16775072,16775152,16842752,16904432,16908512,19808792,19920512,19922792,19922887,19995772,19995902,20000692,23750912,25432712] else if i=3 then [8,38,128,608,1028,1783,2048,2888,4883,9728,13718,16448,28528,31708,32768,32888,46208,65528,78128,132098,135508,150613,155648,156218,219488,228223,263168,311258,371108,456448,507328,524288,526208,624868,643663,739328,1042568,1048448,1048568,1048573,1052668,1250048,1762763,2096888,2096893,2097148,2113568,2168128,2409808,2490368,2499488,2968123,3511808,3651568,3665848,4074478,4193768,4193788,4210688,4226108,4227128,4952198,4980128,4980698,4998943,5000173,5937728,6358178,7303168,7329913,8117248,8388608,8419328,8420348,8454268,9960218,9961453,9997888,10039448,10298608,11446588,11829248,11872568,14604553,16681088,16775168,16777088,16777168,16777183,16842688,16904428,16974593,17344948,17345023,17412778,19278463,19920398,19920493,19920508,20000768,20074013,20078858,20078888,23655608] else if i=4 then [4,19,64,304,514,1024,1444,4864,6859,8224,14264,15854,16384,16444,23104,32764,39064,66049,67754,77824,78109,109744,131584,155629,185554,228224,253664,262144,263104,312434,369664,521284,524224,524284,526334,625024,1048444,1048574,1056784,1084064,1204904,1245184,1249744,1755904,1825784,1832924,2037239,2096884,2096894,2105344,2113054,2113564,2476099,2490064,2490349,2968864,3179089,3651584,4058624,4194304,4209664,4210174,4227134,4980109,4998944,5019724,5149304,5723294,5914624,5936284,8340544,8387584,8388544,8388584,8421344,8452214,8672474,8706389,9960199,9960254,10000384,10039429,10039444,11827804,14102104,16775104,16775144,16777084,16777184,16908544,17345024,19278464,19920434,19922944,19995904,23744984,23843689,24459194] else []
  let D : Set ℕ := fun v => ∃ i : ℕ, i<5 ∧ v∈bs i
  let β := fun p : ℕ => if p=3 then (227321864419328/134971456001057) else if p=5 then (170491398314496/134971456001057) else if p=7 then (7077888262144/6162020771777) else if p=19 then (142076165262080/134971456001057) else if p=31 then (221184008192/214028992073) else if p=223 then (6193152229376/6162020771777) else if p=991 then (214272007936/214028992073) else if p=1783 then (6165504228352/6162020771777) else if p=4111 then (114132676227136/114104884773893) else if p=7927 then (214056007928/214028992073) else if p=8191 then (14155776524288/14153966475779) else if p=131071 then (113246212194304/113245312805729) else if p=156217 then (134972356998976/134971456001057) else if p=228223 then (6162048228224/6162020771777) else if p=262111 then (14154048524224/14153966475779) else if p=263167 then (7105536263168/7105508736833) else if p=524221 then (14153994524222/14153966475779) else if p=524287 then (28311553048576/28311469951427) else if p=528391 then (14266584528392/14266556471609) else if p=1048447 then (56616194096896/56616108903107) else if p=1048573 then (28311499048574/28311469951427) else if p=2096893 then (56616140096894/56616108903107) else if p=2113567 then (57066338113568/57066306886433) else if p=2509861 then (67766276509862/67766244490139) else if p=4194271 then (113245348194272/113245312805729) else if p=4226107 then (114104920226108/114104884773893) else if p=4980127 then (134463460980128/134463424019873) else if p=4998943 then (134971492998944/134971456001057) else if p=9960217 then (268925895960218/268925849039783) else if p=9997951 then (269944713997952/269944667002049) else if p=16777183 then (8388592/8388591) else if p=16842751 then (8421376/8421375) else if p=16904431 then (8452216/8452215) else if p=17345023 then (8672512/8672511) else if p=19278463 then (9639232/9639231) else if p<27000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤27000000 → v*r∈bs ((0*r)%5) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<28428 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤27000000 → v*r∈bs ((1*r)%5) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<28428 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤27000000 → v*r∈bs ((2*r)%5) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<28428 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤27000000 → v*r∈bs ((3*r)%5) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<28428 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤27000000 → v*r∈bs ((4*r)%5) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<28428 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤27000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%5,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<28428 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv
  have good_square (r : ℕ) (hr : r∈V) : r.Prime ∧ r≠2 ∧ r≠257 := by
    have inside : V⊆T := by dsimp only [V,T]; decide +kernel
    have hp := pr r (core (inside hr))
    exact ⟨hp.1,hp.2,fun eq => not257 (eq ▸ core (inside hr))⟩
  have cov := support_cover (M:=27000000) pr bal T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel)
    (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc good_square classified
  apply finite_forest (M:=27000000) pr not257 ha he (by decide) bal T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<27000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 7927 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 262111 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524221 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048447 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 2096893 (by decide)),if_neg (gt 2113567 (by decide)),if_neg (gt 2509861 (by decide)),if_neg (gt 4194271 (by decide)),if_neg (gt 4226107 (by decide)),if_neg (gt 4980127 (by decide)),if_neg (gt 4998943 (by decide)),if_neg (gt 9960217 (by decide)),if_neg (gt 9997951 (by decide)),if_neg (gt 16777183 (by decide)),if_neg (gt 16842751 (by decide)),if_neg (gt 16904431 (by decide)),if_neg (gt 17345023 (by decide)),if_neg (gt 19278463 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem no19531 {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (not257 : 257∉P)
    (ha : 24≤a) (he : 4≤e) (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : ({3,5,7,19,31,223,991,1783,4111,7927,16447}:Finset ℕ)⊆P)
    (gap : ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,16447}:Finset ℕ) → 10368≤p)
    (banned : ∀p∈({8191,19531}:Finset ℕ),p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,16447}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,16447,32887,131071,156217,228223,263167}
  let R : Finset ℕ := {2,19,257,1783,4111,7927,16447,32887,131071,156217,228223,263167}
  let W : Finset ℕ := {2,3,5,7,11,17,29,83,167,317}
  let V : Finset ℕ := {19}
  let Z : Finset ℕ := {8191,19531}
  let bs := fun i : ℕ => if i=0 then [] else if i=1 then [1,8,64,512,722,4096,5776,9766,16444,32768,32887,32894,46208,67754,78128,131552,132098,150613,262144,263096,263152,369664] else if i=2 then [2,16,128,1024,1444,4111,8192,11552,19532,32888,65536,65774,65788,92416,130321,135508,156256,228223,263104,263167,264196,301226] else if i=3 then [38,304,514,2432,3566,4112,7927,19456,27436,28528,32896,63416,78109,131071,155648,219488,228224,263168,312434,371108] else if i=4 then [4,32,256,361,2048,2888,4883,8222,16384,16447,23104,33877,39064,65776,66049,131072,131548,131576,184832,260642,271016,312512,456446,458231] else if i=5 then [19,152,257,1216,1783,2056,9728,13718,14264,16448,31708,77824,109744,114112,131584,156217,185554,253664,312436] else if i=6 then [76,608,1028,4864,6859,7132,8224,15854,38912,54872,57056,65792,92777,126832,156218,262142,311296,312493,438976,456448] else []
  let D : Set ℕ := fun v => ∃ i : ℕ, i<7 ∧ v∈bs i
  let β := fun p : ℕ => if p=3 then (131552263104/78108343783) else if p=5 then (98664197328/78108343783) else if p=7 then (131072262144/114111271777) else if p=19 then (82220164440/78108343783) else if p=31 then (4096008192/3963492073) else if p=223 then (114688229376/114111271777) else if p=991 then (128000256/127854583) else if p=1783 then (114176228352/114111271777) else if p=4111 then (16448032896/16443467113) else if p=7927 then (3964007928/3963492073) else if p=16447 then (8224016448/8223483553) else if p=32887 then (16444032888/16443467113) else if p=131071 then (65536131072/65535368929) else if p=156217 then (78109156218/78108343783) else if p=228223 then (114112228224/114111271777) else if p=263167 then (131584/131583) else if p<500000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤500000 → v*r∈bs ((0*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤500000 → v*r∈bs ((1*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤500000 → v*r∈bs ((2*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤500000 → v*r∈bs ((3*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤500000 → v*r∈bs ((4*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤500000 → v*r∈bs ((5*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤500000 → v*r∈bs ((6*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤500000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%7,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<10368 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv
  have good_square (r : ℕ) (hr : r∈V) : r.Prime ∧ r≠2 ∧ r≠257 := by
    have inside : V⊆T := by dsimp only [V,T]; decide +kernel
    have hp := pr r (core (inside hr))
    exact ⟨hp.1,hp.2,fun eq => not257 (eq ▸ core (inside hr))⟩
  have cov := support_cover (M:=500000) pr bal T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel)
    (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc good_square classified
  apply finite_forest (M:=500000) pr not257 ha he (by decide) bal T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<500000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 7927 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem no32887 {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (not257 : 257∉P)
    (ha : 24≤a) (he : 4≤e) (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531}:Finset ℕ)⊆P)
    (gap : ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,16447,19531}:Finset ℕ) → 22097≤p)
    (banned : ∀p∈({8191,32887}:Finset ℕ),p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,16447,19531}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,16447,19531,131071,228223,263167,524287,528391}
  let R : Finset ℕ := {2,257,1783,4111,7927,16447,19531,131071,228223,263167,524287,528391}
  let W : Finset ℕ := {2,3,5,7,11,17,29,31,107}
  let V : Finset ℕ := {}
  let Z : Finset ℕ := {8191,32887}
  let bs := fun i : ℕ => if i=0 then [] else if i=1 then [1,8,64,512,4096,16444,19531,32768,32894,131552,132098,156248,262144,263152,524287] else if i=2 then [2,16,128,1024,4111,8192,32888,39062,65536,65788,228223,263104,263167,264196,312496,524288,526304] else if i=3 then [514,3566,4112,7927,28528,32896,63416,131071,228224,263168,507328,528391] else if i=4 then [4,32,256,2048,8222,16384,16447,65776,66049,78124,131072,131576,456446,458231,526208,526334,528392,624992] else if i=5 then [257,1783,2056,14264,16448,31708,114112,131584,253664,524284] else if i=6 then [1028,7132,8224,15854,57056,65792,126832,262142,456448,526336] else []
  let D : Set ℕ := fun v => ∃ i : ℕ, i<7 ∧ v∈bs i
  let β := fun p : ℕ => if p=3 then (24672032896/14648230469) else if p=5 then (18504024672/14648230469) else if p=7 then (196608262144/171167021777) else if p=19 then (15420020560/14648230469) else if p=31 then (6144008192/5945242073) else if p=223 then (172032229376/171167021777) else if p=991 then (5952007936/5945242073) else if p=1783 then (171264228352/171167021777) else if p=4111 then (3084004112/3083245889) else if p=7927 then (5946007928/5945242073) else if p=16447 then (12336016448/12335233553) else if p=19531 then (14649019532/14648230469) else if p=131071 then (98304131072/98303118929) else if p=228223 then (171168228224/171167021777) else if p=263167 then (197376263168/197374986833) else if p=524287 then (262144/262143) else if p=528391 then (264196/264195) else if p<750000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤750000 → v*r∈bs ((0*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤750000 → v*r∈bs ((1*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤750000 → v*r∈bs ((2*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤750000 → v*r∈bs ((3*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤750000 → v*r∈bs ((4*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤750000 → v*r∈bs ((5*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤750000 → v*r∈bs ((6*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤750000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%7,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<22097 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv
  have good_square (r : ℕ) (hr : r∈V) : r.Prime ∧ r≠2 ∧ r≠257 := by
    have inside : V⊆T := by dsimp only [V,T]; decide +kernel
    have hp := pr r (core (inside hr))
    exact ⟨hp.1,hp.2,fun eq => not257 (eq ▸ core (inside hr))⟩
  have cov := support_cover (M:=750000) pr bal T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel)
    (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc good_square classified
  apply finite_forest (M:=750000) pr not257 ha he (by decide) bal T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<750000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 7927 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem no131071 {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (not257 : 257∉P)
    (ha : 24≤a) (he : 4≤e) (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887}:Finset ℕ)⊆P)
    (gap : ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887}:Finset ℕ) → 67347≤p)
    (banned : ∀p∈({8191,8221,131071}:Finset ℕ),p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887,228223,263167,524287,528391,1048573,2113567,2499967,4999933,16777183,16842751,29212543,29326783}
  let R : Finset ℕ := {2,257,1783,7927,16447,19531,32887,228223,263167,524287,528391,1048573,2113567,2499967,4999933,16777183,16842751,29212543,29326783}
  let W : Finset ℕ := {2,3,5,7,11,13,17,23,29,31,41,47,59,83,107,223,241,1367}
  let V : Finset ℕ := {1783,7927}
  let Z : Finset ℕ := {8191,8221,131071}
  let bs := fun i : ℕ => if i=0 then [] else if i=1 then [1,8,64,512,4096,19531,32768,32887,32894,132098,156248,262144,263096,263152,524287,912892,916462,1048573,1052668,1056784,1249984,2037239,2097152,2104768,2105216,2113567,2499967,4194296,4999933,6358178,7303136,7331696,8388584,8421344,8454272,9999872,14133841,16297912,16777216,16838144,16841728,16908536,19999736,33554368,39999464,50865424,58425088,58653568,67108672,67370752,67371004,67634176] else if i=2 then [2,16,128,1024,8192,39062,65536,65774,65788,228223,263167,264196,312496,524288,526192,526304,1048574,1825784,1832924,2097146,2105336,2113568,2499968,4074478,4194304,4209536,4210432,4227134,4999934,8388592,9999866,12716356,14606272,14663392,16777168,16842688,16842751,16908544,19999744,28267682,32595824,33554432,33676288,33683456,33817072,39999472,62837329,67108736] else if i=3 then [514,3566,4112,7927,28528,32896,63416,228224,263168,507328,528391,1825792,2105344,4058624,4227128,10038934,14606336,16777183,16842752,16903918,16907516,29212543,29326783,32468992,33817024,58653311,67633919,67898372,69647546] else if i=4 then [4,32,256,2048,16384,16447,66049,78124,131072,131548,131576,456446,458231,526334,528392,624992,1048576,1052384,1052608,2097148,3179089,3651568,3665848,4194292,4210672,4227136,4999936,8148956,8388608,8419072,8420864,8454268,9999868,16777184,19999732,25432712,29212544,29326784,33554336,33685376,33685502,33817088,39999488,56535364,65191648,67108864,67352576,67366912,67634144] else if i=5 then [257,1783,2056,14264,16448,31708,114112,131584,253664,912896,1052672,2029312,2113564,5019467,7303168,8421376,8451959,8453758,16234496,16908512,33949186,34823773,40155736,58425344,58637521,58650002,67108732,67371008,67615672,67630064] else if i=6 then [1028,7132,8224,15854,57056,65792,126832,456448,526336,1014656,1056782,3651584,4210688,4226879,8117248,8454256,16974593,20077868,29212672,29325001,33554366,33685504,33807836,33815032,58425086,58653566,64937984,67634048] else []
  let D : Set ℕ := fun v => ∃ i : ℕ, i<7 ∧ v∈bs i
  let β := fun p : ℕ => if p=3 then (623181832421376/369995037000067) else if p=5 then (467386374316032/369995037000067) else if p=7 then (2483028001554432/2161728152787457) else if p=19 then (389488645263360/369995037000067) else if p=31 then (606208008192/586597992073) else if p=223 then (2172649501360128/2161728152787457) else if p=991 then (587264007936/586597992073) else if p=1783 then (2162950173229056/2161728152787457) else if p=4111 then (2434304032896/2433637967113) else if p=7927 then (586672007928/586597992073) else if p=16447 then (1217152016448/1217077983553) else if p=19531 then (370014213000192/369995037000067) else if p=32887 then (2433712032888/2433637967113) else if p=228223 then (2161737757212672/2161728152787457) else if p=263167 then (19474432263168/19474357736833) else if p=524287 then (77594625048576/77594400951427) else if p=528391 then (39101008528392/39100933471609) else if p=1048573 then (77594477048574/77594400951427) else if p=2113567 then (156404034113568/156403955886433) else if p=2499967 then (369995268999936/369995037000067) else if p=4999933 then (369995120999934/369995037000067) else if p=16777183 then (1241511632777184/1241511525222817) else if p=16842751 then (1246363664842752/1246363557157249) else if p=29212543 then (2161728285212544/2161728152787457) else if p=29326783 then (2170182045326784/2170181912673217) else if p<74000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤74000000 → v*r∈bs ((0*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤74000000 → v*r∈bs ((1*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤74000000 → v*r∈bs ((2*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤74000000 → v*r∈bs ((3*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤74000000 → v*r∈bs ((4*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤74000000 → v*r∈bs ((5*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤74000000 → v*r∈bs ((6*r)%7) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤74000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%7,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<67347 ∨ p∈Z ∨ (∃b∈W,1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V,r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv
  have good_square (r : ℕ) (hr : r∈V) : r.Prime ∧ r≠2 ∧ r≠257 := by
    have inside : V⊆T := by dsimp only [V,T]; decide +kernel
    have hp := pr r (core (inside hr))
    exact ⟨hp.1,hp.2,fun eq => not257 (eq ▸ core (inside hr))⟩
  have cov := support_cover (M:=74000000) pr bal T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel)
    (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc good_square classified
  apply finite_forest (M:=74000000) pr not257 ha he (by decide) bal T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<74000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 7927 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 2113567 (by decide)),if_neg (gt 2499967 (by decide)),if_neg (gt 4999933 (by decide)),if_neg (gt 16777183 (by decide)),if_neg (gt 16842751 (by decide)),if_neg (gt 29212543 (by decide)),if_neg (gt 29326783 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
/-- Further compulsory primes in both branches, with the gap after the
entire compulsory prefix obtained from its exact rational gain. -/
theorem compulsory {a e s : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (not257 : 257∉P) (ha : 24≤a) (he : 4≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : (insert 7927 {3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (pair : s∈({8191,16447}:Finset ℕ)) (hs : s∈P)
    (absent : s=16447 → 8191∉P ∧ 8221∉P) :
    32887∈P ∧ (s=16447 → 19531∈P ∧ 131071∈P) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at pair
  rcases pair with rfl|rfl
  · have h8191 : 8191∈P := hs
    have h32887 : 32887∈P := by
      by_contra off
      have all : ({3,5,7,19,31,223,991,1783,4111,7927,8191}:Finset ℕ)⊆P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,8191}:Finset ℕ)⊆(insert 8191 (insert 7927 {3,5,7,19,31,223,991,1783,4111}))).trans (Finset.insert_subset_iff.mpr ⟨h8191,core⟩)
      apply no32887or pr not257 ha he bal all
      · intro q hq hn
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=18084767253659648/9042701709005779) pr bal all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hn
      · intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        subst q; exact off
    exact ⟨h32887,fun bad => False.elim ((by decide : (8191:ℕ)≠16447) bad)⟩
  · obtain ⟨no8191,no8221⟩ := absent rfl
    have h19531 : 19531∈P := by
      by_contra off
      have all : ({3,5,7,19,31,223,991,1783,4111,7927,16447}:Finset ℕ)⊆P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,16447}:Finset ℕ)⊆(insert 16447 (insert 7927 {3,5,7,19,31,223,991,1783,4111}))).trans (Finset.insert_subset_iff.mpr ⟨hs,core⟩)
      apply no19531 pr not257 ha he bal all
      · intro q hq hn
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=36310821751488512/18157162130145043) pr bal all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hn
      · intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
    have h32887 : 32887∈P := by
      by_contra off
      have all : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531}:Finset ℕ)⊆P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531}:Finset ℕ)⊆(insert 19531 (insert 16447 (insert 7927 {3,5,7,19,31,223,991,1783,4111})))).trans (Finset.insert_subset_iff.mpr ⟨h19531,(Finset.insert_subset_iff.mpr ⟨hs,core⟩)⟩)
      apply no32887 pr not257 ha he bal all
      · intro q hq hn
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=37327524760530190336/18664607029676991307) pr bal all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hn
      · intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
    have h131071 : 131071∈P := by
      by_contra off
      have all : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887}:Finset ℕ)⊆P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887}:Finset ℕ)⊆(insert 32887 (insert 19531 (insert 16447 (insert 7927 {3,5,7,19,31,223,991,1783,4111}))))).trans (Finset.insert_subset_iff.mpr ⟨h32887,(Finset.insert_subset_iff.mpr ⟨h19531,(Finset.insert_subset_iff.mpr ⟨hs,core⟩)⟩)⟩)
      apply no131071 pr not257 ha he bal all
      · intro q hq hn
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=298620198084241522688/149312316075161083219) pr bal all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hn
      · intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
    exact ⟨h32887,fun _=>⟨h19531,h131071⟩⟩

end Five257Weight


/- The first possible prime outside the compulsory support in each branch. -/
namespace Five257Weight
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

theorem compulsory_gaps {a e s : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (not257 : 257∉P) (ha : 24≤a) (he : 4≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : (insert 7927 {3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (pair : s∈({8191,16447}:Finset ℕ)) (hs : s∈P)
    (absent : s=16447 → 8191∉P ∧ 8221∉P) :
    32887∈P ∧
    (s=8191 → ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,8191,32887}:Finset ℕ) → 209666≤p) ∧
    (s=16447 → 19531∈P ∧ 131071∈P ∧
      ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887,131071}:Finset ℕ) → 138524≤p) := by
  obtain ⟨h32887,other⟩ := compulsory pr not257 ha he bal core pair hs absent
  refine ⟨h32887,?_,?_⟩
  · intro sel
    subst s
    have all : ({3,5,7,19,31,223,991,1783,4111,7927,8191,32887}:Finset ℕ)⊆P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,8191,32887}:Finset ℕ)⊆(insert 32887 (insert 8191 (insert 7927 {3,5,7,19,31,223,991,1783,4111})))).trans (Finset.insert_subset_iff.mpr ⟨h32887,(Finset.insert_subset_iff.mpr ⟨hs,core⟩)⟩)
    intro p hp hpout
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=144678138029277184/72339414036505243) pr bal all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hp hpout
  · intro sel
    subst s
    obtain ⟨h19531,h131071⟩ := other rfl
    refine ⟨h19531,h131071,?_⟩
    have all : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887,131071}:Finset ℕ)⊆P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887,131071}:Finset ℕ)⊆(insert 131071 (insert 32887 (insert 19531 (insert 16447 (insert 7927 {3,5,7,19,31,223,991,1783,4111})))))).trans (Finset.insert_subset_iff.mpr ⟨h131071,(Finset.insert_subset_iff.mpr ⟨h32887,(Finset.insert_subset_iff.mpr ⟨h19531,(Finset.insert_subset_iff.mpr ⟨hs,core⟩)⟩)⟩)⟩)
    intro p hp hpout
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=39140746603297704861761536/19570514580287438338597549) pr bal all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hp hpout
end Five257Weight


namespace Five257Glue
open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors card_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Among unitary perfect numbers with bounded binary exponent, the exponent on 257
is uniformly bounded by the finiteness theorem of Subbarao and Warren. -/
theorem bounded_secondary (A : ℕ) : ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n≤A → n.factorization 257≤E := by
  classical
  let S : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n≤A}
  have finite : S.Finite := ((Set.finite_Iic (A+2)).biUnion fun k _ => finite_card_primeFactors k).subset (by
    intro n hn
    exact Set.mem_biUnion (x:=n.primeFactors.card)
      (Set.mem_Iic.mpr ((card_primeFactors_le hn.1).trans (Nat.add_le_add_right hn.2 2))) ⟨hn.1,rfl⟩)
  obtain ⟨E,upper⟩ := (finite.image (fun n : ℕ => n.factorization 257)).bddAbove
  exact ⟨E,fun n hn cap => upper ⟨n,⟨hn,cap⟩,rfl⟩⟩

/-- An upper bound for the length and for each prime factor bounds the whole exponent. -/
theorem bound_product {a B L : ℕ} (ha : a%16=8)
    (length : (a/8).primeFactorsList.length≤L)
    (cap : ∀ p∈(a/8).primeFactors,p≤B) : a≤8*(max 1 B)^L := by
  have nz : a/8≠0 := by omega
  have terms (p : ℕ) (mem : p∈(a/8).primeFactorsList) : p ≤ max 1 B :=
    (cap _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList mem,Nat.dvd_of_mem_primeFactorsList mem,nz⟩)).trans (le_max_right _ _)
  have prod := List.prod_le_pow_card (a/8).primeFactorsList (max 1 B) terms
  rw [Nat.prod_primeFactorsList nz] at prod
  have bound := prod.trans (Nat.pow_le_pow_right (by omega : 0 < max 1 B) length)
  omega

theorem exponent_data {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) :
    let a:=padicValNat 2 n
    let e:=n.factorization 257
    let P:=(n.primeFactors.erase 2).filter (fun q => q∉({257}:Finset ℕ))
    (∀q∈P,q.Prime ∧ q≠2) ∧ 257∉P ∧ 2≤e ∧
      (2^a+1)*(1+257^e)*(∏q∈P,(q+1))=2^(a+1)*257^e*(∏q∈P,q) := by
  have pos:=up.2.ne'
  have z : Nat.Prime 257 := by norm_num
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated pos rep
  obtain ⟨pr,bal⟩ := kernel_balance_one up (Nat.mem_primeFactors.mpr ⟨z,hd,pos⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact ⟨pr,by simp,(z.pow_dvd_iff_le_factorization pos).mp ((rep 257).mpr rfl).2.2,bal⟩

end Five257Glue

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- Bound the exponent at 257 for supports satisfying the compulsory-prime and multiplicity bounds. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n s : ℕ,
  let a:=padicValNat 2 n
  let e:=n.factorization 257
  let m:=a/8
  let P:=(n.primeFactors.erase 2).filter (fun q => q∉({257}:Finset ℕ))
  let C:Finset ℕ:={3,5,7,19,31,223,991,1783,4111}
  let K:=insert 7927 C
  let k:=e.factorization 2
  let u:=ordCompl[2] e
  let D:Finset ℕ:=if k=10 then ({3,17,19,23,53,59,71,73,79,97,109,113,127,131}) else if k=19 then ({13,67,83,109,113,131}) else if k=22 then ({5,11,71,89,107}) else if k=23 then ({7,31,101,127,131}) else if k=25 then ({7,17,37,41,43,53,101,107,113,137}) else ∅
  (Erdos1052.IsUnitaryPerfect n ∧ (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) ∧
    e%32=0 ∧ a%16=8 ∧ 24≤a ∧ ¬607∣n ∧ K⊆P ∧
    (∀ d∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ),¬d∣a) ∧
    ∀ q∈P,q∉C → 7927≤q) →
  (s∈({8191,16447}:Finset ℕ) ∧ s∈P ∧ s∉K ∧ (∀q∈P,q∉K → s≤q) ∧
    (s=16447 → 8191∉P ∧ 8221∉P) ∧
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏q∈P \ insert s K,(1+1/(q:ℚ)))=
      (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ))) ∧
    5155*2^m.primeFactors.card≤2*(e+25775)) →
  (32887∈P ∧
    (s=8191 → ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,8191,32887}:Finset ℕ) → 209666≤p) ∧
    (s=16447 → 19531∈P ∧ 131071∈P ∧ ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887,131071}:Finset ℕ) → 138524≤p) ∧
    (k=10 ∨ 19≤k) ∧ k∉({20,21,24,28,36,43}:Finset ℕ) ∧ (∀h∈D,¬h∣u) ∧
    5155*(∑p∈m.primeFactors,(m.factorization p+1)/2)≤e+25775 ∧
    5155*m.primeFactorsList.length≤2*(e+25775) ∧
    ∀q f j : ℕ,q.Prime → q≠2 → q∣257^e+1 → q+1=2^f*257^j →
      f=1 ∧ 0<j ∧ Even j ∧ 8*j^2<e) → e≤E

/-- For each fixed exponent at 257, bound the largest prime divisor of the odd part of the binary exponent. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ M : ℕ, ∀ n s : ℕ,
  let a:=padicValNat 2 n
  let e:=n.factorization 257
  let m:=a/8
  let P:=(n.primeFactors.erase 2).filter (fun q => q∉({257}:Finset ℕ))
  let C:Finset ℕ:={3,5,7,19,31,223,991,1783,4111}
  let K:=insert 7927 C
  let k:=e.factorization 2
  let u:=ordCompl[2] e
  let D:Finset ℕ:=if k=10 then ({3,17,19,23,53,59,71,73,79,97,109,113,127,131}) else if k=19 then ({13,67,83,109,113,131}) else if k=22 then ({5,11,71,89,107}) else if k=23 then ({7,31,101,127,131}) else if k=25 then ({7,17,37,41,43,53,101,107,113,137}) else ∅
  e=j →
  (Erdos1052.IsUnitaryPerfect n ∧ (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) ∧
    e%32=0 ∧ a%16=8 ∧ 24≤a ∧ ¬607∣n ∧ K⊆P ∧
    (∀ d∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ),¬d∣a) ∧
    ∀ q∈P,q∉C → 7927≤q) →
  (s∈({8191,16447}:Finset ℕ) ∧ s∈P ∧ s∉K ∧ (∀q∈P,q∉K → s≤q) ∧
    (s=16447 → 8191∉P ∧ 8221∉P) ∧
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏q∈P \ insert s K,(1+1/(q:ℚ)))=
      (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ))) ∧
    5155*2^m.primeFactors.card≤2*(e+25775)) →
  (32887∈P ∧
    (s=8191 → ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,8191,32887}:Finset ℕ) → 209666≤p) ∧
    (s=16447 → 19531∈P ∧ 131071∈P ∧ ∀p∈P,p∉({3,5,7,19,31,223,991,1783,4111,7927,16447,19531,32887,131071}:Finset ℕ) → 138524≤p) ∧
    (k=10 ∨ 19≤k) ∧ k∉({20,21,24,28,36,43}:Finset ℕ) ∧ (∀h∈D,¬h∣u) ∧
    5155*(∑p∈m.primeFactors,(m.factorization p+1)/2)≤e+25775 ∧
    5155*m.primeFactorsList.length≤2*(e+25775) ∧
    ∀q f j : ℕ,q.Prime → q≠2 → q∣257^e+1 → q+1=2^f*257^j →
      f=1 ∧ 0<j ∧ Even j ∧ 8*j^2<e) → ∀p∈m.primeFactors,p≤M

/-- A bound in the parent gives both residual bounds, including the bound on
the secondary exponent by the Subbarao–Warren finiteness theorem. -/
theorem steps_necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 → H1 ∧ H2 := by
  rintro ⟨A,base⟩
  obtain ⟨E,secondary⟩ := Five257Glue.bounded_secondary A
  constructor
  · refine ⟨E,?_⟩
    intro n s
    dsimp only
    rintro ⟨up,rep,em,am,large,n607,core,divs,gap⟩
      ⟨pair,sp,fresh,least,absent,ratio,prior⟩ _
    exact secondary n up (base n up rep em am large n607 core divs gap s pair sp fresh least absent ratio prior)
  · intro j
    refine ⟨A,?_⟩
    intro n s
    dsimp only
    rintro _ ⟨up,rep,em,am,large,n607,core,divs,gap⟩
      ⟨pair,sp,fresh,least,absent,ratio,prior⟩ _
    intro p hp
    have pos : 0<padicValNat 2 n/8 := by omega
    exact ((Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors hp)).trans (Nat.div_le_self _ _)).trans
      (base n up rep em am large n607 core divs gap s pair sp fresh least absent ratio prior)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨E,hE⟩ fixed
  let M (j : ℕ) := Classical.choose (fixed j)
  have hM (j : ℕ) := Classical.choose_spec (fixed j)
  let B := (Finset.range (E+1)).sup M
  refine ⟨8*(max 1 B)^(2*(E+25775)),?_⟩
  intro n
  dsimp only
  intro up rep em am large n607 core divs gap s pair sp fresh least absent ratio prior
  let a:=padicValNat 2 n
  let e:=n.factorization 257
  let P:=(n.primeFactors.erase 2).filter (fun q => q∉({257}:Finset ℕ))
  obtain ⟨pr,no257,e2,bal⟩ := Five257Glue.exponent_data up rep
  have e4 : 4≤e := by change 2≤e at e2; change e%32=0 at em; omega
  obtain ⟨yes,gap8,gap16⟩ := Five257Weight.compulsory_gaps pr no257 large e4 bal core pair sp absent
  have five : 5∈P := core (by decide)
  obtain ⟨phase,off,small⟩ := Five257Levels.exponent_profile pr five bal gap (by omega) em
  have multi := Five257Fermat.branch_multiplicity (n:=n) am divs pair ratio
  change 5155*(a/8).primeFactorsList.length≤2*(e+25775) at multi
  let T := P\insert s (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))
  have pT (q : ℕ) (hq : q∈T) : q.Prime ∧ 3<q := by
    obtain ⟨qp,outside⟩ := Finset.mem_sdiff.mp hq
    have prime := pr q qp
    have q3 : q≠3 := by
      rintro rfl
      exact outside (Finset.mem_insert_of_mem (by decide : 3∈insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)))
    exact ⟨prime.1,by have := prime.1.two_le; omega⟩
  have sum := Five257Fermat.residual_layers am (divs 3 (by decide)) pT pair ratio
  have even : Even e := ⟨e/2,by change e%32=0 at em; omega⟩
  have term (q f j : ℕ) (prime : q.Prime) (odd : q≠2) (src : q∣257^e+1) (eq : q+1=2^f*257^j) :
      f=1 ∧ 0<j ∧ Even j ∧ 8*j^2<e := by
    exact Five257Donor.terminal prime odd even eq src
  have capE := hE n s ⟨up,rep,em,am,large,n607,core,divs,gap⟩
    ⟨pair,sp,fresh,least,absent,ratio,prior⟩ ⟨yes,gap8,gap16,phase,off,small,sum,multi,term⟩
  have capP := hM e n s rfl ⟨up,rep,em,am,large,n607,core,divs,gap⟩
    ⟨pair,sp,fresh,least,absent,ratio,prior⟩ ⟨yes,gap8,gap16,phase,off,small,sum,multi,term⟩
  have cap : M e ≤ B := Finset.le_sup (f:=M) (Finset.mem_range.mpr (by change e≤E at capE; omega))
  have len : (a/8).primeFactorsList.length≤2*(E+25775) := by change e≤E at capE; omega
  exact Five257Glue.bound_product am len (fun p hp => (capP p hp).trans cap)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
