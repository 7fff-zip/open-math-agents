import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Separating the bounded smooth part of the binary exponent

Let a be the exponent of 2 in a unitary perfect number whose unique repeated
odd prime is 5, with exponent 4. The target includes a = 2 modulo 4, a≥128,
3 not dividing a, and the exclusion of primes from 7 through 420.

H1 is finite arithmetic. For each of the next 611 primes, up to 5200,
a certificate at a height j≤58 forbids q^j from dividing a. Consequently
the product of ALL prime-power factors of a supported on primes ≤5200
divides the fixed product of p^57 over those primes. This applies to mixed
supports, regardless of which larger primes divide a.

H2 asks only for a bound on the complementary product over primes >5200 in the classes 1 and 3 modulo 8.
Conversely the original bound gives H2 since that product divides a.
The donor argument below builds on adammcarter's balance identity and
Pixelstorm44's residue collision criterion. Credit: @novnski.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- Finite certificates. Removing one 5 from the seed supplies two ordinary
factors that both require a prime congruent to 2 modulo 3. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 420<q → q≤5200 →
  ∃ j x y : ℕ, 0<j ∧ j≤58 ∧ x%3=2 ∧ y%3=2 ∧
    ¬5∣x ∧ ¬5∣y ∧ x*y∣2^(2*q^j)+1

/-- A uniform bound for the part supported on primes above 5200 congruent to 1 or 3 modulo 8. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) → n.factorization 5=4 →
    padicValNat 2 n % 4=2 → 128≤padicValNat 2 n →
    (∀ q, q.Prime → 7≤q → q≤420 → ¬q∣padicValNat 2 n) →
    ¬15∣padicValNat 2 n → ¬25∣padicValNat 2 n → ¬27∣padicValNat 2 n →
    ¬3∣padicValNat 2 n →
    let a := padicValNat 2 n
    (∏ p ∈ a.primeFactors.filter (fun p => 5200<p ∧ (p%8=1 ∨ p%8=3)), p^(a.factorization p)) ≤ B

/-- An odd divisor of a contributes its seed to the unitary sum. -/
lemma seed_dvd {a d : ℕ} (hm : a%4=2) (odd : Odd d) (hd : d∣a) :
    2^(2*d)+1 ∣ 2^a+1 := by
  have even : a=2*(a/2) := by omega
  obtain ⟨t,ht⟩ := (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
    (even ▸ hd : d∣2*(a/2))
  have ht' : Odd (d*t) := by rw [←ht,Nat.odd_iff]; omega
  have h := (Nat.odd_mul.mp ht').2.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  rw [one_pow,←pow_mul,mul_assoc,←ht,←even] at h
  exact h

lemma no_collision {n x y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5=4)
    (hl : 128≤padicValNat 2 n) (x3 : x%3=2) (y3 : y%3=2)
    (x5 : ¬5∣x) (y5 : ¬5∣y) (hxy : x*y∣2^padicValNat 2 n+1) : False := by
  classical
  obtain ⟨hP,_,eq⟩ := setup h hs
  rw [he] at eq
  obtain ⟨_,mem,uniq,_,sq,_⟩ := facts hP (hK5 4) eq
  obtain ⟨p,hp,px,p3⟩ := exists_prime_mod3 x x3
  obtain ⟨q,hq,qy,q3⟩ := exists_prime_mod3 y y3
  have both := (Nat.mul_dvd_mul px qy).trans hxy
  have pd := (dvd_mul_right p q).trans both
  have qd := (dvd_mul_left q p).trans both
  have odd : ¬2∣2^padicValNat 2 n+1 := by
    have : 2∣2^padicValNat 2 n := dvd_pow_self _ (by omega)
    omega
  have p2 : p≠2 := by rintro rfl; exact odd pd
  have q2 : q≠2 := by rintro rfl; exact odd qd
  have p5 : p∉({5}:Finset ℕ) := by simpa using (show p≠5 by rintro rfl; exact x5 px)
  have q5 : q∉({5}:Finset ℕ) := by simpa using (show q≠5 by rintro rfl; exact y5 qy)
  have same := uniq 3 (by decide) (by decide) (by decide) p (mem p hp p2 p5 pd)
    q (mem q hq q2 q5 qd) (by omega) (by omega)
  subst q
  exact sq p hp p2 p5 both


/- The general Aurifeuillean obstruction is adapted from Pixelstorm44's
reduction on primitive divisors. It applies to every odd exponent divisor
in the classes 5 and 7 modulo 8, without an upper cutoff. -/
lemma aurifeuille (d : ℕ) (hc : d%8=5 ∨ d%8=7) (h5 : ¬5 ∣ d) :
    ∃ x y : ℕ, x%3=2 ∧ y%3=2 ∧ ¬5∣x ∧ ¬5∣y ∧ x*y∣2^(2*d)+1 := by
  let minusFactor (z : ℕ) := 2*z*z+1-2*z
  let plusFactor (z : ℕ) := 2*z*z+1+2*z

  have minus_add {z : ℕ} (hz : 1 ≤ z) :
      minusFactor z + 2*z = 2*z*z+1 := by
    apply Nat.sub_add_cancel
    nlinarith [Nat.mul_le_mul_left (2*z) hz]

  have factors {z : ℕ} (hz : 1 ≤ z) :
      minusFactor z * plusFactor z = 4*z^4+1 := by
    have ha := minus_add hz
    dsimp [plusFactor]
    nlinarith only [congrArg (fun t : ℕ => t*(2*z*z+1)) ha,
      congrArg (fun t : ℕ => t*(2*z)) ha]
  let t := d/2
  let z := 2^t
  let r := t%20
  let w := 2^r
  have hd : d=2*t+1 := by dsimp [t]; omega
  have ht : t = 20*(t/20)+r := by dsimp [r]; omega
  have hzw : z ≡ w [MOD 75] := by
    change 2^t ≡ 2^r [MOD 75]
    calc 2^t = 2^(20*(t/20)+r) := congrArg (2^·) ht
         _ = (2^20)^(t/20)*2^r := by rw [pow_add,pow_mul]
         _ ≡ 1^(t/20)*2^r [MOD 75] :=
           ((show 2^20 ≡ 1 [MOD 75] by decide).pow _).mul_right _
         _ = 2^r := by simp
  have hzz : 2*z*z+1 ≡ 2*w*w+1 [MOD 75] :=
    (((hzw.mul_left 2).mul hzw).add_right 1)
  have hm : minusFactor z ≡ minusFactor w [MOD 75] := by
    apply (hzw.mul_left 2).add_right_cancel
    rwa [minus_add (by exact Nat.one_le_pow _ _ (by decide)),minus_add (by exact Nat.one_le_pow _ _ (by decide))]
  have hp := hzz.add (hzw.mul_left 2)
  change plusFactor z % 75 = plusFactor w % 75 at hp
  change minusFactor z % 75 = minusFactor w % 75 at hm
  have table : ∀ i : Fin 20, ((2*i.val+1)%8=5 ∨ (2*i.val+1)%8=7) →
      ¬5 ∣ 2*i.val+1 →
      ((minusFactor (2^i.val)%75)%3=2 ∧ ¬5 ∣ minusFactor (2^i.val)%75 ∧
       (plusFactor (2^i.val)%75)/5%3=2 ∧ 5 ∣ plusFactor (2^i.val)%75 ∧ ¬25 ∣ plusFactor (2^i.val)%75) ∨
      ((plusFactor (2^i.val)%75)%3=2 ∧ ¬5 ∣ plusFactor (2^i.val)%75 ∧
       (minusFactor (2^i.val)%75)/5%3=2 ∧ 5 ∣ minusFactor (2^i.val)%75 ∧ ¬25 ∣ minusFactor (2^i.val)%75) := by decide
  have row := table ⟨r,Nat.mod_lt _ (by decide)⟩ (by change (2*r+1)%8=5 ∨ (2*r+1)%8=7; omega)
    (by change ¬5 ∣ 2*r+1; omega)
  dsimp only [w] at hm hp
  rw [← hm, ← hp] at row
  have eqn : minusFactor z * plusFactor z = 2^(2*d)+1 := by
    rw [factors (by exact Nat.one_le_pow _ _ (by decide)), hd, show 2*(2*t+1)=t*4+2 by omega,pow_add,pow_mul]
    dsimp [z]; ring
  rw [← eqn]
  rcases row with a|a
  · refine ⟨minusFactor z,plusFactor z/5,?_,?_,?_,?_,Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd ?_)⟩ <;>
      omega
  · refine ⟨minusFactor z/5,plusFactor z,?_,?_,?_,?_,Nat.mul_dvd_mul (Nat.div_dvd_of_dvd ?_) dvd_rfl⟩ <;>
      omega

lemma high_class {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (he : n.factorization 5=4)
    (hm : padicValNat 2 n%4=2) (hl : 128 ≤ padicValNat 2 n) (hp : p.Prime)
    (large : 5200<p) (divides : p∣padicValNat 2 n) : p%8=1 ∨ p%8=3 := by
  have odd := hp.odd_of_ne_two (by omega)
  by_contra avoid
  have hc : p%8=5 ∨ p%8=7 := by rw [Nat.odd_iff] at odd; omega
  have h5 : ¬5∣p := fun eq => (by omega : 5≠p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp eq)
  obtain ⟨x,y,x3,y3,x5,y5,xy⟩ := aurifeuille p hc h5
  exact no_collision h hs he hl x3 y3 x5 y5 (xy.trans (seed_dvd hm odd divides))

lemma small_cap (cert : H1) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5=4)
    (hm : padicValNat 2 n%4=2) (hl : 128≤padicValNat 2 n)
    (sieve : ∀ q, q.Prime → 7≤q → q≤420 → ¬q∣padicValNat 2 n)
    (h25 : ¬25∣padicValNat 2 n) (h3 : ¬3∣padicValNat 2 n)
    {p : ℕ} (hp : p.Prime) (hcut : p≤5200) :
    (padicValNat 2 n).factorization p ≤ 57 := by
  let a := padicValNat 2 n
  have nz : a≠0 := by dsimp [a]; omega
  change a.factorization p ≤ 57
  by_contra! high
  have div58 := (hp.pow_dvd_iff_le_factorization nz).mpr (show 58≤a.factorization p by omega)
  have pd : p∣a := (dvd_pow_self p (by decide : 58≠0)).trans div58
  by_cases cut : 420<p
  · obtain ⟨j,x,y,_,cap,x3,y3,x5,y5,xy⟩ := cert p hp cut hcut
    have jd := (pow_dvd_pow p cap).trans div58
    have odd := (hp.odd_of_ne_two (by omega)).pow (n:=j)
    exact no_collision h hs he hl x3 y3 x5 y5 (xy.trans (seed_dvd hm odd jd))
  · by_cases seven : 7≤p
    · exact sieve p hp seven (by omega) pd
    · have cases : p=2 ∨ p=3 ∨ p=5 := by
        have lim : p≤6 := by omega
        interval_cases p <;> norm_num at *
      have d2 := (pow_dvd_pow p (show 2≤58 by decide)).trans div58
      rcases cases with rfl | rfl | rfl
      · change 4∣padicValNat 2 n at d2; omega
      · exact h3 pd
      · exact h25 d2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1 := by
  classical
  rintro cert ⟨B,rough⟩
  let K := ∏ p ∈ Nat.primesLE 5200, p^57
  have Kpos : 0<K := Finset.prod_pos (fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _)
  refine ⟨K*B,?_⟩
  intro n h hs he hm hl sift h15 h25 h27 h3
  let a := padicValNat 2 n
  have nz : a≠0 := by dsimp [a]; omega
  let S := a.primeFactors.filter (fun p => p≤5200)
  let R := a.primeFactors.filter (fun p => 5200<p)
  have sub : S ⊆ Nat.primesLE 5200 := by
    intro p hp
    obtain ⟨hf,le⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨le,Nat.prime_of_mem_primeFactors hf⟩
  have divides : (∏ p ∈ S, p^(a.factorization p)) ∣ K := by
    refine (Finset.prod_dvd_prod_of_dvd (fun p => p^(a.factorization p)) (fun p => p^57) ?_).trans
      (Finset.prod_dvd_prod_of_subset S (Nat.primesLE 5200) (fun p => p^57) sub)
    intro p hp
    obtain ⟨hf,le⟩ := mem_filter.mp hp
    exact pow_dvd_pow p (small_cap cert h hs he hm hl sift h25 h3 (Nat.prime_of_mem_primeFactors hf) le)
  have split : (∏ p ∈ S,p^(a.factorization p))*(∏ p ∈ R,p^(a.factorization p))=a := by
    calc (∏ p ∈ S,p^(a.factorization p))*(∏ p ∈ R,p^(a.factorization p))
           = ∏ p ∈ a.primeFactors,p^(a.factorization p) := by
             simpa only [S,R,not_le] using
               prod_filter_mul_prod_filter_not a.primeFactors (fun p => p≤5200) (fun p => p^(a.factorization p))
         _ = a := (Nat.prod_primeFactors_pow_factorization nz).symm
  have classes : R = a.primeFactors.filter (fun p => 5200<p ∧ (p%8=1 ∨ p%8=3)) := by
    ext p
    simp only [R,mem_filter]
    constructor
    · rintro ⟨mem,large⟩
      exact ⟨mem,large,high_class h hs he hm hl (Nat.prime_of_mem_primeFactors mem)
        large (Nat.dvd_of_mem_primeFactors mem)⟩
    · rintro ⟨mem,large,_⟩
      exact ⟨mem,large⟩
  have bound := rough n h hs he hm hl sift h15 h25 h27 h3
  change (∏ p ∈ a.primeFactors.filter (fun p => 5200<p ∧ (p%8=1 ∨ p%8=3)),p^(a.factorization p)) ≤ B at bound
  rw [←classes] at bound
  change a≤K*B
  rw [←split]
  exact Nat.mul_le_mul (Nat.le_of_dvd Kpos divides) bound

/-- The original bound gives the rough bound with the same constant. -/
lemma rough_of_original
    (bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1) : H2 := by
  classical
  obtain ⟨B,all⟩ := bound
  refine ⟨B,?_⟩
  intro n h hs he hm hl sift h15 h25 h27 h3
  let a := padicValNat 2 n
  let R := a.primeFactors.filter (fun p => 5200<p ∧ (p%8=1 ∨ p%8=3))
  have nz : a≠0 := by dsimp [a]; omega
  have sub : R ⊆ a.primeFactors := filter_subset _ _
  have div : (∏ p ∈ R,p^(a.factorization p)) ∣ a := by
    have divProd := Finset.prod_dvd_prod_of_subset R a.primeFactors (fun p => p^(a.factorization p)) sub
    calc (∏ p ∈ R,p^(a.factorization p)) ∣ ∏ p ∈ a.primeFactors,p^(a.factorization p) := divProd
         _ = a := (Nat.prod_primeFactors_pow_factorization nz).symm
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div).trans
    (all n h hs he hm hl sift h15 h25 h27 h3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2
