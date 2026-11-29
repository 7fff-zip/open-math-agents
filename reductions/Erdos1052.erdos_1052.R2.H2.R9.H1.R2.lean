import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.Fermat
import Mathlib.Algebra.Ring.GeomSum

/-! Suppose a unitary-perfect integer has binary exponent a=2tb,
where t and b are odd and 3 divides t. If c is its odd powerful core, U
is the odd part of the unitary divisor sum of c, and Y=(2^(2t)+1)U, put
Z=Y times 3 if 5 does not divide c, and multiply also by 7 if 13 does
not divide c. Then tau(b)-1 is at most Omega(c/gcd(c,Z)).
GeneralEvenSeed.sixth_all_at_perfect applies this to the integer itself.

The fixed-core factor allocation and signed cyclotomic estimates build on
@ubuwaits's Erdős1052-large-prime-branches.txt, sections 9–13. Graham
(Fibonacci Quarterly 27, 1989, 317–322) classified full unitary-perfect
integers with squarefree odd part. Here every residual cyclotomic group
must consume a factor of the core. The base reserves 5 and 13, together
with the odd parts of their shifts whenever the corresponding prime is
simple. Odd-parity neutral groups would require a Mersenne number with
exponent divisible by three. Even-parity neutral groups would have gain at
least 128/65, which a neutral support missing 5 and 13 cannot attain while
below 2. The finite interval certificate uses the descending census of
@ubuwaits, with all unenumerated prime factors bounded by its path tail. -/

namespace OddCyclotomicSeeds
theorem squarefree_card {a : ℕ} (ha : Squarefree a) (nz : a≠0) :
    a.divisors.card = 2^a.primeFactors.card := by
  rw [Nat.card_divisors nz]
  calc
    _ = ∏ _p ∈ a.primeFactors, 2 := Finset.prod_congr rfl (fun p hp => by
      rw [Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)])
    _ = _ := by simp

end OddCyclotomicSeeds

namespace OddNormalizedPaths
private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring



/-- A neutral group's loss above an odd binary cutoff. At u=1, the
additional exclusion of 3 ensures that the first possible starting
exponent is still u+2. -/
theorem reciprocal_window {S : Finset ℕ} {A u : ℕ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S) (ou : Odd u)
    (floor : ∀q∈S,2^u<q)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    1-1/(∏ q ∈ S,(1+1/(q:ℚ))) ≤ 2/(3*(2:ℚ)^u) := by
  have cap : (∏q∈S,ordCompl[2](q+1))∣1*(∏q∈S,q) := by
    rw [one_mul,←bal]; exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have powers (q : ℕ) (hq : q∈L) : ∃ k : ℕ, Odd k ∧ q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    let k := (q+1).factorization 2
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    have eq : q+1=2^k := by simpa only [Nat.dvd_one.mp hodd,mul_one] using form
    have me : mersenne k=q := by unfold mersenne; omega
    have kp := Nat.Prime.of_mersenne (me ▸ (hp q hmem).1)
    refine ⟨k,kp.odd_of_ne_two ?_,eq⟩
    intro h
    rw [h] at eq
    exact no3 ((show q=3 by omega) ▸ hmem)
  have start (q : ℕ) (hq : q∈L) : 2^(u+2)≤q+1 := by
    obtain ⟨k,ok,eq⟩ := powers q hq
    have uk : u<k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      have := floor q (Finset.mem_filter.mp hq).1
      omega
    have sk : u+2≤k := by have := Nat.odd_iff.mp ok; have := Nat.odd_iff.mp ou; omega
    exact eq ▸ Nat.pow_le_pow_right (by decide) sk
  have tail := pure_tail L (2^(u+2)) (by positivity) start powers
  have rbound := reciprocal_bound S hp un
  change 1-(∑ q ∈ L,2/((q:ℚ)+1))≤_ at rbound
  push_cast at tail
  rw [pow_add] at tail
  have val : 8 / (3 * ((2:ℚ)^u * 2^2))=2/(3*2^u) := by field_simp; ring
  rw [val] at tail
  linarith

theorem global_gain {S : Finset ℕ} {A : ℕ} (hp : ∀q∈S,q.Prime ∧ q≠2)
    (no3 : 3∉S) (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    (∏ q ∈ S,(1+1/(q:ℚ)))≤3/2 := by
  have floor : ∀q∈S,2^1<q := fun q hq => by
    have := (hp q hq).1.two_le; have := (hp q hq).2; omega
  have w := reciprocal_window hp no3 (by decide : Odd 1) floor bal
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  change 1-1/G ≤ 2/(3*(2:ℚ)^1) at w
  norm_num at w
  have rg : 2/3≤1/G := by rw [one_div]; linarith
  have h := (le_div_iff₀ (by linarith : 0<G)).mp rg
  change G≤_
  linarith

/-- For a neutral group, A=2^z V and AG a power of two imply that
VG is itself a dyadic power, also for negative z. -/
theorem normalized_dyadic {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V) :
    ∃ k : ℤ,V*(∏ q ∈ S,(1+1/(q:ℚ)))=(2:ℚ)^k := by
  have h := NinthRouting.group_ratio (A:=A) (d:=1) hp (by simpa only [Nat.add_comm 1,one_mul] using bal)
  simp only [Nat.cast_one,mul_one,norm,mul_assoc] at h
  let j := ∑ q ∈ S,(1+q).factorization 2
  refine ⟨(j:ℤ)-z,?_⟩
  rw [zpow_sub₀ (by norm_num),zpow_natCast]
  apply (eq_div_iff (zpow_ne_zero _ (by norm_num))).mpr
  simpa only [mul_comm ((2:ℚ)^z)] using h

theorem dyadic_between {V G : ℚ} {k : ℤ}
    (eq : V*G=(2:ℚ)^k) (lo : (1:ℚ)/2 < V*G) (hi : V*G<2) : V*G=1 := by
  have kz : k=0 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with h|h
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show k≤(-1:ℤ) by omega)
      norm_num at w; linarith
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show (1:ℤ)≤k by omega)
      norm_num at w; linarith
  simpa only [kz,zpow_zero] using eq

end OddNormalizedPaths

namespace FixedCoreOddLayers
open scoped ArithmeticFunction.Omega
/- The normalization and the notation in this section are from @ubuwaits,
OddExponent.lean at 3956165ebdbbe5920bf147a1d571025cce305579.
Their statements for arbitrary positive exponents apply at odd a here. -/





theorem oddPart_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    (fun n : ℕ => ordCompl[2] n) (∏ q ∈ S, f q) = ∏ q ∈ S, (fun n : ℕ => ordCompl[2] n) (f q) := by
  induction S using Finset.induction_on with
  | empty => simp []
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
    exact Nat.ordCompl_mul _ _ 2




theorem abundancy_cross {S : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) :
    (fun S : Finset ℕ => ∏ q∈S,(1+1/(q:ℚ))) S * ((fun S : Finset ℕ => ∏ q∈S,q) S : ℚ) = ((fun S : Finset ℕ => ∏ q∈S,(1+q)) S : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring


theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c) = (2^a+1)*(fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  dsimp only
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem normalize {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0)
    {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hd : (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^a*c)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^a*c)*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S ∧ (∀ q ∈ S, ¬ q ∣ c) ∧ (fun S : Finset ℕ => ∏ q∈S,(1+1/(q:ℚ))) S < 2 ∧
    (fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S = c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
  have h2d : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hs : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S := fun q hq =>
    ⟨(hp q hq).1, fun he => (hp q hq).2 (he ▸ h2d)⟩
  have hcop (q : ℕ) (hq : q ∈ S) (hu : q ∣ c) : False := (hp q hq).2 (dvd_mul_of_dvd_right hu _)
  rw [sigma_power_two_times ha hc hc0] at hd
  refine ⟨hs,hcop,?_,?_⟩
  · have hsig : c ≤ (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := calc
      c = _ := (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc0).symm
      _ ≤ _ := Finset.prod_le_prod' (fun q _ => Nat.le_add_left _ _)
    have hcQ : (0:ℚ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc0)
    have hsQ : (c:ℚ) ≤ (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c := by exact_mod_cast hsig
    have hprod : 0 < ((fun S : Finset ℕ => ∏ q∈S,q) S:ℚ) := by exact_mod_cast (Finset.prod_pos fun q hq => (hs q hq).1.pos)
    have hh : ((2:ℚ)^a+1)*((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c:ℚ)*((fun S : Finset ℕ => ∏ q∈S,(1+q)) S:ℚ) =
        2*(2^a*(c:ℚ))*((fun S : Finset ℕ => ∏ q∈S,q) S:ℚ) := by exact_mod_cast hd
    rw [← abundancy_cross hs,← mul_assoc] at hh
    have ht := mul_right_cancel₀ hprod.ne' hh
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left hn (show (0:ℚ) ≤ (2^a+1)*((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c:ℚ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsQ (show (0:ℚ) ≤ 2^a by positivity)
    linarith
  · have mult (u v : ℕ) : (fun n : ℕ => ordCompl[2] n) (u*v) = (fun n : ℕ => ordCompl[2] n) u * (fun n : ℕ => ordCompl[2] n) v := Nat.ordCompl_mul _ _ _
    have strip (j u : ℕ) : (fun n : ℕ => ordCompl[2] n) (2^j*u)=(fun n : ℕ => ordCompl[2] n) u := Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
    have hr : 2*(2^a*c)*(fun S : Finset ℕ => ∏ q∈S,q) S = 2^(a+1)*(c*(fun S : Finset ℕ => ∏ q∈S,q) S) := by rw [pow_succ]; ac_rfl
    have H := congrArg (fun n : ℕ => ordCompl[2] n) (hd.trans hr)
    have hM : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
    have hm : (fun n : ℕ => ordCompl[2] n) (2^a+1)=2^a+1 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr hM)
    have hodd : (fun n : ℕ => ordCompl[2] n) c=c := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (.inr (by obtain ⟨i,hi⟩ := hc; omega))
    have hpr : (fun n : ℕ => ordCompl[2] n) ((fun S : Finset ℕ => ∏ q∈S,q) S) = (fun S : Finset ℕ => ∏ q∈S,q) S := by
      apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      right
      intro h
      obtain ⟨q,hq,hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      exact (hs q hq).2 (((hs q hq).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hq2)
    dsimp only at mult strip hm hodd hpr
    rw [mult,mult (2^a+1),strip,mult c,hm,hodd,hpr] at H
    have hop : (fun n : ℕ => ordCompl[2] n) ((fun S : Finset ℕ => ∏ q∈S,(1+q)) S)=(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S := oddPart_prod S _
    simpa only [hop,mul_comm (2^a+1) ((fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c))] using H



end FixedCoreOddLayers

namespace OddCycloNormal
open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem expand_supported {m u : ℕ} (hu : u ≠ 0)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    expand ℤ u (cyclotomic m ℤ) = cyclotomic (u*m) ℤ := by
  induction u using induction_on_primes with
  | zero => exact (hu rfl).elim
  | one => simp
  | prime_mul p v pp ih =>
    have v0 : v ≠ 0 := fun h => hu (by simp [h])
    have vS : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m := fun q hq qv =>
      support q hq (dvd_mul_of_dvd_right qv _)
    have pm := support p pp (dvd_mul_right p v)
    rw [expand_mul, ih v0 vS, cyclotomic_expand_eq_cyclotomic pp
      (dvd_mul_of_dvd_right pm v)]
    congr 1
    ac_rfl

theorem product_abs {n : ℕ} (hn : Odd n) (b : ℕ) :
    (∏ d∈n.divisors, ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs) = b^n+1 := by
  have s := congrArg (fun f : ℤ[X] => f.eval (-(b:ℤ)))
    (prod_cyclotomic_eq_X_pow_sub_one hn.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at s
  rw [hn.neg_pow, ←neg_add'] at s
  change (∏ d∈n.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-(b:ℤ)))) = _
  rw [←map_prod, s]
  change Int.natAbs (-((b:ℤ)^n+1))=b^n+1
  rw [Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (b^n+1)

theorem normalize_at {m b : ℕ} (hm : Odd m) (hb : 0<b) :
    (((cyclotomic m ℤ).eval (-(b:ℤ))).natAbs : ℚ) =
      (b:ℚ)^(m.totient) * ∏ e∈m.divisors,(1 + (1/(b:ℚ))^e)^(μ (m/e)) := by
  let f (d : ℕ) : ℚ := if Odd d then
    ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^d.totient else 1
  let g (d : ℕ) : ℚ := 1 + (1/(b:ℚ))^d
  have down (j n : ℕ) (dvd : j∣n) (hn : Odd n) : Odd j := by
    obtain ⟨k, rfl⟩ := dvd
    exact (Nat.odd_mul.mp hn).1
  have fn (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    by_cases od : Odd d
    · have dv := Finset.dvd_prod_of_mem (fun j : ℕ => ((cyclotomic j ℤ).eval (-(b:ℤ))).natAbs)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
      rw [product_abs od] at dv
      have nz : ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs ≠ 0 := by intro h; simp [h] at dv
      rw [show f d = _ from if_pos od]
      exact div_ne_zero (Nat.cast_ne_zero.mpr nz) (pow_ne_zero _ (by exact_mod_cast hb.ne'))
    · simp [f, od]
  have gn (d : ℕ) (_ : 0<d) : g d ≠ 0 := by dsimp [g]; positivity
  have top (n : ℕ) (_ : 0<n) (on : Odd n) : ∏ e∈n.divisors,f e = g n := by
    have eqf : ∀ e∈n.divisors, f e =
        ((cyclotomic e ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^e.totient :=
      fun e he => if_pos (down e n (Nat.dvd_of_mem_divisors he) on)
    rw [Finset.prod_congr rfl eqf, Finset.prod_div_distrib, ←Nat.cast_prod,
      product_abs on, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    dsimp [g]
    push_cast
    rw [div_pow, one_pow]
    field_simp
  have raw := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero
    {d : ℕ | Odd d} down fn gn).mp top m hm.pos hm
  rw [Nat.prod_divisorsAntidiagonal' (fun x y => g y ^ μ x)] at raw
  simp only [f, hm, if_true, g] at raw
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hb.ne'))).mp raw.symm

theorem normalize {m u : ℕ} (hm : Odd m) (hu : Odd u)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    (((cyclotomic (u*m) ℤ).eval (-2)).natAbs : ℚ) = (2:ℚ)^(u*m.totient) *
      ∏ e∈m.divisors,(1+(1/(2:ℚ)^u)^e)^(μ (m/e)) := by
  rw [←expand_supported hu.pos.ne' support, expand_eval, hu.neg_pow]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_mul] using
    (normalize_at (m:=m) (b:=2^u) hm (by positivity))

/-- The normalization in the dyadic notation used by the interval estimates. -/
theorem normalize_dyadic {m u : ℕ} (hm : Odd m) (hu : Odd u)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    ∃ J : ℤ, (((cyclotomic (u*m) ℤ).eval (-2)).natAbs : ℚ) =
      (2:ℚ)^J * ∏ e∈m.divisors,(1+((1/2:ℚ)^u)^e)^(μ (m/e)) := by
  refine ⟨(u*m.totient : ℕ), ?_⟩
  simpa only [zpow_natCast, div_pow, one_pow] using normalize hm hu support

end OddCycloNormal

namespace FixedCoreMobiusFour

private theorem geom_tail {y : ℚ} (hy : 0 ≤ y) (h : y < 1) (S : Finset ℕ)
    (k : ℕ) (floor : ∀ e ∈ S, k ≤ e) :
    (∑ e ∈ S, y^e) ≤ y^k/(1-y) := by
  let M := S.sup id + 1
  have sub : S ⊆ Finset.Ico k M := fun e he => Finset.mem_Ico.mpr
    ⟨floor e he, Nat.lt_succ_of_le (Finset.le_sup (f := id) he)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (geom_sum_Ico_le_of_lt_one hy h)

private theorem prod_loss (S : Finset ℕ) {t : ℕ → ℚ}
    (ht : ∀ e ∈ S, 0 ≤ t e ∧ t e ≤ 1) :
    1 - ∑ e ∈ S, t e ≤ ∏ e ∈ S, (1-t e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    have ev := ht e (Finset.mem_insert_self e S)
    have su : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1 :=
      fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have sn := Finset.sum_nonneg (fun i hi => (su i hi).1)
    rw [Finset.sum_insert he, Finset.prod_insert he]
    exact (show 1-(t e+∑ i ∈ S,t i) ≤ (1-t e)*(1-∑ i ∈ S,t i) by
      nlinarith [mul_nonneg ev.1 sn]).trans
      (mul_le_mul_of_nonneg_left (ih su) (sub_nonneg.mpr ev.2))

private theorem factor_bounds {z w : ℚ} (hz : 0 ≤ z)
    (hw : w=1+z ∨ w=(1+z)⁻¹) : 1-z ≤ w ∧ 1-z ≤ w⁻¹ ∧ 0<w := by
  have hinv : 1-z ≤ (1+z)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  rcases hw with rfl | rfl
  · exact ⟨by linarith, hinv, by positivity⟩
  · simpa only [inv_inv] using (show 1-z ≤ (1+z)⁻¹ ∧ 1-z ≤ 1+z ∧
      0<(1+z)⁻¹ from ⟨hinv,by linarith,by positivity⟩)

private theorem signed_lower {y : ℚ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ e ∈ S, 1-y^e ≤ w e) :
    1-∑ e ∈ S,y^e ≤ ∏ e ∈ S,w e := by
  have hr (e : ℕ) : 0 ≤ y^e ∧ y^e ≤ 1 := ⟨by positivity,pow_le_one₀ hy h1⟩
  exact (prod_loss S (fun e _ => hr e)).trans (Finset.prod_le_prod
    (fun e _ => sub_nonneg.mpr (hr e).2) hw)


private theorem odd_sum {w : ℚ} (hw : 0<w) (h4 : w≤1/4) (S : Finset ℕ)
    (floor : ∀e∈S,3≤e) (odd : ∀e∈S,Odd e) : (∑e∈S,w^e) ≤ w/15 := by
  let h (e : ℕ) := (e-3)/2
  have eq (e : ℕ) (he : e∈S) : e=3+2*h e := by
    obtain ⟨i,hI⟩ := odd e he
    have := floor e he
    dsimp [h]; omega
  have inj (i : ℕ) (hi : i∈S) (j : ℕ) (hj : j∈S) (hh : h i=h j) : i=j := by
    have := eq i hi; have := eq j hj; omega
  have w2 := mul_self_le_mul_self hw.le h4
  have wgt : w^2<1 := by nlinarith
  have ss : (∑e∈S,w^e)=w^3*(∑j∈S.image h,(w^2)^j) := by
    rw [Finset.mul_sum,Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro i hi
    calc w^i=w^(3+2*h i) := congrArg (w^·) (eq i hi)
         _ = _ := by rw [pow_add,pow_mul]
  rw [ss]
  have g := geom_tail (sq_nonneg w) wgt (S.image h) 0 (fun _ _ => Nat.zero_le _)
  rw [pow_zero] at g
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left w2 hw.le]

private theorem four_bounds {y : ℚ} (hy : 0 < y) (h4 : y ≤ 1/4) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e ∈ S, 3 ≤ e) (odd : ∀e∈S,Odd e)
    (sign : ∀ e ∈ S, w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1-y/15 ≤ ∏ e ∈ S,w e ∧ (∏ e ∈ S,w e) ≤ 1/(1-y/15) := by
  have h1 : y<1 := by linarith
  have hs := odd_sum hy h4 S floor odd
  have b (e : ℕ) (he : e∈S) := factor_bounds (pow_nonneg hy.le e) (sign e he)
  have low := signed_lower hy.le h1.le S w (fun e he => (b e he).1)
  have invlow := signed_lower hy.le h1.le S (fun e => (w e)⁻¹)
    (fun e he => (b e he).2.1)
  rw [Finset.prod_inv_distrib] at invlow
  have pos := Finset.prod_pos (fun e he => (b e he).2.2)
  refine ⟨by linarith, ?_⟩
  have he : 1-y/15 ≤ 1/(∏ e ∈ S,w e) := by rw [one_div]; linarith
  rw [le_div_iff₀ (by linarith : 0<1-y/15)]
  simpa only [mul_comm] using (le_div_iff₀ pos).mp he

private theorem first_positive {y : ℚ} (hy : 0<y) (h4 : y≤1/4) (S : Finset ℕ)
    (w : ℕ → ℚ) {r : ℕ} (hr : r∈S) (least : ∀ e∈S,r≤e) (pos : w r=1+y^r)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1 < ∏ e∈S,w e := by
  have h1 : y<1 := by linarith
  have sub (e : ℕ) (he : e∈S.erase r) : r+1 ≤ e :=
    Nat.succ_le_iff.mpr (lt_of_le_of_ne (least e (Finset.mem_of_mem_erase he))
      (Finset.ne_of_mem_erase he).symm)
  have hs := geom_tail hy.le h1 (S.erase r) (r+1) sub
  have hm : y^(r+1)/(1-y) ≤ y^r/3 := by
    rw [pow_succ, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hy.le r) (sub_nonneg.mpr h4)]
  have lower := signed_lower hy.le h1.le (S.erase r) w
    (fun e he => (factor_bounds (pow_nonneg hy.le e) (sign e (Finset.mem_of_mem_erase he))).1)
  have hb : 1-y^r/3 ≤ ∏ i∈S.erase r,w i := by linarith
  rw [← Finset.mul_prod_erase S w hr, pos]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb (by positivity))
  have yp := pow_pos hy r
  have y1 : y^r ≤ 1 := pow_le_one₀ hy.le h1.le
  nlinarith [mul_nonneg yp.le (sub_nonneg.mpr y1)]

open scoped ArithmeticFunction.Moebius

private theorem correction_floor {m e : ℕ} (odd : Odd m)
    (he : e∈m.divisors.erase 1) : 3≤e := by
  have eh := Finset.mem_erase.mp he
  obtain ⟨k, hk⟩ := odd.of_dvd_nat (Nat.dvd_of_mem_divisors eh.2)
  omega

private theorem correction_sign {m e : ℕ} (sq : Squarefree m)
    (he : e∈m.divisors.erase 1) (y : ℚ) :
    (1+y^e)^(μ (m/e))=1+y^e ∨ (1+y^e)^(μ (m/e))=(1+y^e)⁻¹ := by
  have ed := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2
  have sq' := sq.squarefree_of_dvd (Nat.div_dvd_of_dvd ed)
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq') with h|h
  · left; simp [h]
  · right; simp [h]

/-- For either Möbius sign, normalize by the appropriate leading 1+w factor.
The odd-parity reciprocal is at least 59/48 at the endpoint 1/4. -/
theorem windows {w : ℚ} (hw : 0<w) (h4 : w≤1/4) {m : ℕ} (hm : 1< m)
    (odd : Odd m) (sq : Squarefree m) :
    let C := ∏ e∈m.divisors.erase 1,(1+w^e)^(μ (m/e))
    (μ m=1 → 1<(1+w)*C ∧ (1+w)*C<1+w) ∧
      (μ m= -1 → 1/2<C/(1+w) ∧ C/(1+w)<1 ∧
        1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w) := by
  let S := m.divisors.erase 1
  let f (e : ℕ) : ℚ := (1+w^e)^(μ (m/e))
  let C := ∏e∈S,f e
  have fl (e : ℕ) (he : e∈S) := correction_floor odd he
  have sg (e : ℕ) (he : e∈S) := correction_sign sq he w
  have od (e : ℕ) (he : e∈S) : Odd e := odd.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2)
  obtain ⟨lo,up⟩ := four_bounds hw h4 S f fl od sg
  change 1-w/15≤C at lo
  change C≤1/(1-w/15) at up
  have cp : 0<C := by linarith
  have sl : 0<1-w/15 := by linarith
  have wp : 0<1+w := by linarith
  have wq := mul_nonneg hw.le (sub_nonneg.mpr h4)
  have csmall : C<1+w := up.trans_lt (by rw [div_lt_iff₀ sl]; nlinarith)
  let r := m.minFac
  have rp : Nat.Prime r := Nat.minFac_prime (by omega)
  have rd : r∣m := Nat.minFac_dvd m
  have hr : r∈S := Finset.mem_erase.mpr ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rd,by omega⟩⟩
  have least (e : ℕ) (he : e∈S) : r≤e := Nat.minFac_le_of_dvd (by have := fl e he; omega)
    (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2)
  have de : m/r*r=m := Nat.div_mul_cancel rd
  have co := Nat.coprime_of_squarefree_mul (show Squarefree (m/r*r) by rw [de]; exact sq)
  have mu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime co
  rw [de,ArithmeticFunction.moebius_apply_prime rp] at mu
  change (μ m=1 → 1<(1+w)*C ∧ (1+w)*C<1+w) ∧ _
  constructor
  · intro ht
    have fr : μ (m/r)= -1 := by linarith
    have invsign (e : ℕ) (h : e∈S) : (f e)⁻¹=1+w^e ∨ (f e)⁻¹=(1+w^e)⁻¹ := by
      rcases sg e h with hp|hn
      · exact Or.inr (congrArg Inv.inv hp)
      · exact Or.inl (by change ((1+w^e)^(μ (m/e)))⁻¹=_; rw [hn,inv_inv])
    have p := first_positive hw h4 S (fun e => (f e)⁻¹) hr least (by simp [f,fr]) invsign
    rw [Finset.prod_inv_distrib] at p
    change 1<C⁻¹ at p
    rw [←one_div,lt_div_iff₀ cp,one_mul] at p
    refine ⟨?_,by simpa only [mul_one] using mul_lt_mul_of_pos_left p wp⟩
    exact lt_of_lt_of_le (by nlinarith : 1<(1+w)*(1-w/15)) (mul_le_mul_of_nonneg_left lo wp.le)
  · intro ht
    have fr : μ (m/r)=1 := by linarith
    have p := first_positive hw h4 S f hr least (by simp [f,fr]) sg
    change 1<C at p
    have lo' : 1-w/15≤1/C := by
      rw [le_div_iff₀ cp]; simpa only [mul_comm] using (le_div_iff₀ sl).mp up
    have u := mul_le_mul_of_nonneg_left lo' wp.le
    rw [←mul_div_assoc,mul_one] at u
    change 1/2<C/(1+w) ∧ C/(1+w)<1 ∧ 1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w
    refine ⟨(lt_div_iff₀ wp).mpr (by linarith), (div_lt_one wp).mpr csmall,
      (by nlinarith : 1+11*w/12≤(1+w)*(1-w/15)).trans u, (div_lt_iff₀ cp).mpr ?_⟩
    exact lt_mul_of_one_lt_right wp p

end FixedCoreMobiusFour

namespace ScaleTwoAllocation
open scoped ArithmeticFunction.Omega

/-- A neutral factor must use the specific prime q₀. Across all the factors
in a disjoint routing this gives only one possible extra unit of budget. -/
theorem count {q₀ : ℕ} (layers : List ℕ) (R : Finset ℕ) (D : ℕ)
    (hD : D ≠ 0) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : layers.prod * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * ∏ q ∈ R, q)
    (cost : ∀ A ∈ layers, ∀ T ⊆ R,
       A * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) = ∏ q ∈ T, q → q₀ ∈ T) :
    layers.length ≤ Ω D + (if q₀∈R then 1 else 0) := by
  induction layers generalizing R D with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨T,U,d,e,dis,cover,hde,hT,hU⟩ :=
      NinthRouting.split_support R hR (by simpa using hbal)
    have st : T ⊆ R := cover ▸ Finset.subset_union_left
    have su : U ⊆ R := cover ▸ Finset.subset_union_right
    have hd : d ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have he : e ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have rest := ih U e he (fun q hq => hR q (su hq)) hU
      (fun B hB V hV => cost B (by simp [hB]) V (hV.trans su))
    rw [←hde, ArithmeticFunction.cardFactors_mul hd he, List.length_cons]
    by_cases one : d=1
    · have mem := cost A (by simp) T st (by simpa [one] using hT)
      have absent : q₀∉U := Finset.disjoint_left.mp dis mem
      rw [if_neg absent] at rest
      rw [if_pos (st mem)]
      omega
    · have pos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<d by omega)
      by_cases mem : q₀∈U
      · rw [if_pos mem] at rest
        rw [if_pos (su mem)]
        omega
      · rw [if_neg mem] at rest
        omega
end ScaleTwoAllocation

namespace ScaleTwoFirstRoot

/-- A neutral gain of the size required by an odd-parity cyclotomic index
forces the very first Mersenne root above the even power-of-two cutoff. -/
theorem first_root {T : Finset ℕ} {A k : ℕ} (ek : Even k) (k2 : 2≤k)
    (hp : ∀ q∈T, q.Prime ∧ q≠2)
    (bal : A*(∏ q∈T,ordCompl[2](q+1))=∏ q∈T,q)
    (lo : 1+11/(12*(2:ℚ)^k) ≤ ∏q∈T,(1+1/(q:ℚ)))
    (hi : (∏q∈T,(1+1/(q:ℚ))) < 1+1/(2:ℚ)^k) :
    2^(k+1)-1∈T := by
  classical
  let G := ∏q∈T,(1+1/(q:ℚ))
  let x := (2:ℚ)^k
  change 1+11/(12*x)≤G at lo
  change G<1+1/x at hi
  have four : (4:ℚ)≤x := (show (2:ℚ)^2≤2^k from pow_le_pow_right₀ (by norm_num) k2)
  have xp : 0<x := by linarith
  have g1 : 1<G := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) lo
  have nonempty : T.Nonempty := by
    by_contra h
    have emp : T=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [G,emp] at g1
  let r := T.min' nonempty
  have hr : r∈T := T.min'_mem nonempty
  have ltq {q : ℕ} (hq : q∈T) : 2^k<q := by
    have per := Finset.one_le_prod (s:=T.erase q) (fun z _ => NinthRouting.gain_one_le z)
    have gq : 1+1/(q:ℚ)≤G := by
      dsimp only [G]
      rw [←Finset.mul_prod_erase T (fun z : ℕ => 1+1/(z:ℚ)) hq]
      exact le_mul_of_one_le_right (by positivity) per
    have qpos : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have w := (div_lt_div_iff₀ qpos xp).mp (show 1/(q:ℚ)<1/x by linarith)
    have v : (2:ℚ)^k<(q:ℚ) := by change x<_; linarith
    exact_mod_cast v
  have no3 : 3∉T := by
    intro hm
    have := ltq hm
    have b := Nat.pow_le_pow_right (by decide : 0<2) k2
    omega
  have cap : (∏q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul,←bal]; exact dvd_mul_left _ _
  have root : ∀ q∈T,¬q∣r+1 := by
    intro q hq dv
    have le := Nat.le_of_dvd (by omega : 0<r+1) dv
    have min := T.min'_le q hq
    have qr := (hp q hq).1
    have rr := (hp r hr).1
    have neq := (hp r hr).2
    have qne := (hp q hq).2
    have l := qr.two_le
    have b := rr.odd_of_ne_two neq
    rcases (show q=r ∨ q=r+1 by omega) with e|e
    · subst q
      have w : r∣1 := by simpa using Nat.dvd_sub dv (dvd_refl r)
      exact rr.ne_one (Nat.dvd_one.mp w)
    · have oq := qr.odd_of_ne_two qne
      have := Nat.odd_iff.mp b
      have := Nat.odd_iff.mp oq
      omega
  obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hr root
  let j := (r+1).factorization 2
  have peq : r+1=2^j := by simpa only [Nat.dvd_one.mp hodd,mul_one] using form
  have kj : k<j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    have := ltq hr
    omega
  by_contra absent
  have ge : k+1<j := by
    by_contra! h
    have e : j=k+1 := by omega
    have mr : 2^(k+1)-1=r := by rw [←e,←peq]; omega
    exact absent (mr ▸ hr)
  have m : mersenne j=r := by unfold mersenne; omega
  have jp := Nat.Prime.of_mersenne (m ▸ (hp r hr).1)
  have jo := jp.odd_of_ne_two (by omega)
  have ko : Odd (k+1) := ek.add_odd (by decide : Odd 1)
  have farther : k+3≤j := by have := Nat.odd_iff.mp ko; have := Nat.odd_iff.mp jo; omega
  have rootpow : 2^(k+1)<r := by
    have b:= Nat.pow_le_pow_right (by decide : 0<2) farther
    rw [show k+3=k+1+2 by omega,pow_add] at b
    have z : 0<(2:ℕ)^(k+1) := by positivity
    omega
  have ha := OddNormalizedPaths.reciprocal_window hp no3 ko
    (fun q hq => lt_of_lt_of_le rootpow (T.min'_le q hq)) bal
  change 1-1/G ≤ 2/(3*(2:ℚ)^(k+1)) at ha
  rw [pow_succ] at ha
  change 1-1/G≤2/(3*(x*2)) at ha
  have upper := (le_div_iff₀ (by linarith : 0<G)).mp
    (show 1-2/(3*(x*2))≤1/G by linarith)
  field_simp [xp.ne'] at upper lo
  nlinarith [mul_nonneg (sub_nonneg.mpr four) (show 0≤G-1 by linarith)]
end ScaleTwoFirstRoot

namespace ScaleTwoAllocation
open scoped ArithmeticFunction.Omega

/-- A fixed finite set of distinguished simple primes acts as an extra
budget. Each one can occur in at most one neutral group. -/
theorem finite_budget (credits : Finset ℕ) (layers : List ℕ) (R : Finset ℕ) (D : ℕ)
    (hD : D ≠ 0) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : layers.prod * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * ∏ q ∈ R, q)
    (cost : ∀ A ∈ layers, ∀ T ⊆ R,
       A * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) = ∏ q ∈ T, q → ∃ q∈credits,q∈T) :
    layers.length ≤ Ω D + (credits ∩ R).card := by
  classical
  induction layers generalizing R D with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨T,U,d,e,dis,cover,hde,hT,hU⟩ :=
      NinthRouting.split_support R hR (by simpa using hbal)
    have st : T ⊆ R := cover ▸ Finset.subset_union_left
    have su : U ⊆ R := cover ▸ Finset.subset_union_right
    have hd : d ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have he : e ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have rest := ih U e he (fun q hq => hR q (su hq)) hU
      (fun B hB V hV => cost B (by simp [hB]) V (hV.trans su))
    rw [←hde, ArithmeticFunction.cardFactors_mul hd he, List.length_cons]
    have sub : credits ∩ U ⊆ credits ∩ R := Finset.inter_subset_inter_left su
    by_cases one : d=1
    · obtain ⟨q,marked,here⟩ := cost A (by simp) T st (by simpa [one] using hT)
      have diff : credits ∩ U ⊂ credits ∩ R := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
        intro eq
        have mem : q∈credits ∩ U := eq ▸ Finset.mem_inter.mpr ⟨marked,st here⟩
        exact Finset.disjoint_left.mp dis here (Finset.mem_inter.mp mem).2⟩
      have lt := Finset.card_lt_card diff
      omega
    · have pos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<d by omega)
      have le := Finset.card_le_card sub
      omega
end ScaleTwoAllocation

namespace HeightTwoNeutralCost
/-- Assign each summand to one member of a finite budget. The assignment
may depend on the member whose cost is being bounded. -/
theorem charge_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (D : Finset β) (cost : α → ℚ) (budget : β → ℚ)
    (uses : α → β → Prop) (nonneg : ∀p∈D,0≤budget p)
    (unique : ∀i∈I,∀j∈I,∀p∈D,uses i p → uses j p → i=j)
    (charge : ∀i∈I,∃p∈D,uses i p ∧ cost i≤budget p) :
    ∑i∈I,cost i ≤ ∑p∈D,budget p := by
  classical
  induction I using Finset.induction_on generalizing D with
  | empty => simpa using Finset.sum_nonneg nonneg
  | @insert i I mem ih =>
    obtain ⟨p,hp,hi,hc⟩ := charge i (Finset.mem_insert_self _ _)
    have others (j : α) (hj : j∈I) : ∃q∈D.erase p,uses j q ∧ cost j≤budget q := by
      obtain ⟨q,hq,hj',hb⟩ := charge j (Finset.mem_insert_of_mem hj)
      have hn : q≠p := by
        rintro rfl
        have eq := unique i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) q hq hi hj'
        exact mem (eq.symm ▸ hj)
      exact ⟨q,Finset.mem_erase.mpr ⟨hn,hq⟩,hj',hb⟩
    have rest := ih (D.erase p) (fun q h => nonneg q (Finset.mem_of_mem_erase h))
      (fun j hj k hk q hq => unique j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
        q (Finset.mem_of_mem_erase hq)) others
    rw [Finset.sum_insert mem,←Finset.add_sum_erase D budget hp]
    exact add_le_add hc rest

/-- Splitting a prefix need only account for its reciprocal losses and the
remaining roots. Prefix and donor weights carry their own finite witnesses. -/
theorem total_loss {T P : Finset ℕ} (pref donors : Finset (ℕ×ℚ)) {y : ℕ}
    (hp : ∀p∈T,p.Prime ∧ p≠2) (sub : P⊆T)
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (hpre : ∀p∈P,∃v∈pref,v.1=p ∧ 1/((p:ℚ)+1)≤v.2)
    (hprepos : ∀v∈pref,0≤v.2) (hpos : ∀v∈donors,0≤v.2)
    (hdon : ∀v∈donors,v.1∈T) (hy : 0<y)
    (shape : ∀q∈T\P,(∀r∈T\P,¬r∣q+1) →
      (y≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k) ∨
      ∃v∈donors,v.1∣q+1 ∧ 2/((q:ℚ)+1)≤v.2) :
    1 - 1/(∏q∈T,(1+1/(q:ℚ))) ≤ (∑v∈pref,v.2)+(∑v∈donors,v.2)+8/(3*(y:ℚ)) := by
  classical
  let R := T\P
  let L := R.filter fun q => ∀r∈R,¬r∣q+1
  let pure (q : ℕ) := y≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k
  have actual {p : ℕ} (m : p∈R) : p∈T := (Finset.mem_sdiff.mp m).1
  have sparse := OddNormalizedPaths.pure_tail (L.filter pure) y hy
    (fun _ m => (Finset.mem_filter.mp m).2.1) (fun _ m => (Finset.mem_filter.mp m).2.2)
  have mixed : ∑q∈L.filter (fun q => ¬pure q),2/((q:ℚ)+1) ≤ ∑v∈donors,v.2 := by
    apply charge_sum _ _ _ _ (fun q v => v.1∣q+1) hpos
    · intro i hi j hj v hv
      exact uniq v.1 (hdon v hv) i (actual (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
        j (actual (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
    · intro i hi
      obtain ⟨m,hnot⟩ := Finset.mem_filter.mp hi
      obtain ⟨mi,hr⟩ := Finset.mem_filter.mp m
      exact (shape i mi hr).resolve_left hnot
  have rootloss : ∑q∈L,2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) + ∑v∈donors,v.2 := by
    rw [←Finset.sum_filter_add_sum_filter_not L pure]
    exact add_le_add sparse mixed
  have rem := OddNormalizedPaths.reciprocal_bound R (fun p h => hp p (actual h))
    (fun r hr p hs q hq => uniq r (actual hr) p (actual hs) q (actual hq))
  change 1-(∑q∈L,2/((q:ℚ)+1)) ≤ 1/(∏q∈R,(1+1/(q:ℚ))) at rem
  have pc : ∑p∈P,1/((p:ℚ)+1) ≤ ∑v∈pref,v.2 := by
    apply charge_sum _ _ _ _ (fun p v => v.1=p) hprepos _ hpre
    intro i _ j _ v _ h1 h2
    exact h1.symm.trans h2
  have invpre := OddNormalizedPaths.loss_product P (fun p => 1/((p:ℚ)+1)) (fun _ _ => by positivity)
    (fun q _ => (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg q)))
  have ie (p : ℕ) (h : p∈T) : (1-1/((p:ℚ)+1))=(1+1/(p:ℚ))⁻¹ := by
    have lo : 0<(p:ℚ) := by exact_mod_cast (hp p h).1.pos
    field_simp [show (p:ℚ)≠0 by positivity,show (p:ℚ)+1≠0 by positivity]
    ring
  have ip : (∏q∈P,(1-1/((q:ℚ)+1))) = 1/(∏q∈P,(1+1/(q:ℚ))) := by
    rw [one_div,←Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun q m => ie q (sub m))
  rw [ip] at invpre
  have low (U : Finset ℕ) : 1 ≤ ∏q∈U,(1+1/(q:ℚ)) :=
    Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have de : (∏q∈P,(1+1/(q:ℚ)))*(∏q∈R,(1+1/(q:ℚ))) = ∏q∈T,(1+1/(q:ℚ)) := by
    rw [mul_comm]
    exact Finset.prod_sdiff sub
  have a0 := low P
  have b0 := low R
  have ia := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) a0
  have ib := one_div_le_one_div_of_le (by decide : (0:ℚ)<1) b0
  rw [div_one] at ia ib
  rw [←de,←one_div_mul_one_div]
  nlinarith [mul_nonneg (sub_nonneg.mpr ia) (sub_nonneg.mpr ib)]

private theorem neutral_capacity {T : Finset ℕ} {K : ℕ}
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) :
    (∏q∈T,ordCompl[2](q+1)) ∣ 1*∏q∈T,q :=
  ⟨K,by simpa only [one_mul,mul_comm] using cap.symm⟩

theorem neutral_unique {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) :
    ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q :=
  Sparse139.unique_consumers (fun r h => ⟨(hp r h).1,(hp r h).2,(hp r h).1.not_dvd_one⟩)
    (neutral_capacity cap)

theorem neutral_pure {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) (q : ℕ) (hq : q∈T)
    (hroot : ∀r∈T,¬r∣q+1) : ∃k:ℕ,k.Prime ∧ q+1=2^k := by
  obtain ⟨_,dvd,eq⟩ := Core19181Capacity.root_form (neutral_capacity cap) hp hq hroot
  have one := Nat.eq_one_of_dvd_one dvd
  rw [one,mul_one] at eq
  have mq : mersenne ((q+1).factorization 2)=q := by unfold mersenne; omega
  exact ⟨_,Nat.Prime.of_mersenne (by rw [mq]; exact (hp q hq).1),eq⟩

theorem shift_member {T : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) {q p : ℕ} (hq : q∈T)
    (pp : p.Prime) (p2 : p≠2) (h : p∣q+1) : p∈T := by
  have dn : ¬2∣p := fun hd => p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd).symm
  have od := Nat.dvd_ordCompl_of_dvd_not_dvd h dn
  have all := dvd_mul_of_dvd_right (od.trans (Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2](q+1)) hq)) K
  rw [cap] at all
  obtain ⟨r,hr,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp all
  rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr).1).mp hd]

theorem root_alternative {T P : Finset ℕ} {K : ℕ} (hp : ∀q∈T,q.Prime ∧ q≠2)
    (cap : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q) (q : ℕ) (hq : q∈T\P)
    (hroot : ∀r∈T\P,¬r∣q+1) : (∃k:ℕ,k.Prime ∧ q+1=2^k) ∨ ∃p∈P,p∣q+1 := by
  classical
  by_cases bare : ∀r∈T,¬r∣q+1
  · exact Or.inl (neutral_pure hp cap q (Finset.mem_sdiff.mp hq).1 bare)
  · push Not at bare
    obtain ⟨p,pt,pd⟩ := bare
    exact Or.inr ⟨p,by by_contra h; exact hroot p (Finset.mem_sdiff.mpr ⟨pt,h⟩) pd,pd⟩

end HeightTwoNeutralCost

namespace ScaleTwoSecondRoot
open HeightTwoNeutralCost

private theorem tag_sum (N : ℕ) (L : List (ℕ×ℕ)) :
    (∑v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L,v.2) ≤ (((L.map Prod.snd).sum:ℕ):ℚ)/N := by
  classical
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [show (fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N (v::L)=insert (v.1,(v.2:ℚ)/N) ((fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L) by simp]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    by_cases h : (v.1,(v.2:ℚ)/N)∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (by positivity))
    · rw [Finset.sum_insert h]; exact add_le_add le_rfl ih

private theorem row {T P : Finset ℕ} {u x K : ℕ} (u3 : 3≤u) (xval : x=2^(2*u)) (xl : 64≤x)
    (hp : ∀q∈T,q.Prime ∧ q≠2) (floor : ∀q∈T,x<q)
    (bal : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (lo : 1+11/(12*(x:ℚ)) ≤ ∏q∈T,(1+1/(q:ℚ)))
    (sub : P⊆T) (pre donor : List (ℕ×ℕ))
    (first : 2*x-1∈P) (second : 8*x-1∉T)
    (pre_fit : ∀p∈P,∃c:ℕ,(p,c)∈pre ∧ 1000*x≤c*(p+1))
    (inT : ∀v∈donor,v.1∈T)
    (mix : ∀q∈T\P,∀r∈P,r∣q+1 → ∃v∈donor,v.1∣q+1 ∧ 2*(1000*x)≤v.2*(q+1))
    (cost : (pre.map Prod.snd).sum+(donor.map Prod.snd).sum≤816) : False := by
  classical
  let N := 1000*x
  have npos : (0:ℚ)<N := by exact_mod_cast (by dsimp [N]; omega : 0<N)
  have tagmem (L : List (ℕ×ℕ)) (v : ℕ×ℕ) (h : v∈L) : (v.1,(v.2:ℚ)/N)∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,h,rfl⟩)
  have pos (L : List (ℕ×ℕ)) : ∀v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N L, 0≤v.2 := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); positivity
  have pbound (p : ℕ) (h : p∈P) : ∃v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N pre,v.1=p ∧ 1/((p:ℚ)+1)≤v.2 := by
    obtain ⟨c,hc,le⟩ := pre_fit p h
    refine ⟨_,tagmem pre (p,c) hc,rfl,(div_le_div_iff₀ (by positivity) npos).mpr ?_⟩
    simp only [one_mul]; exact_mod_cast le
  have dbound : ∀v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor,v.1∈T := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); exact inT w hw
  have shape (q : ℕ) (hq : q∈T\P) (hroot : ∀r∈T\P,¬r∣q+1) :
      (32*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k) ∨ ∃v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor,v.1∣q+1 ∧ 2/((q:ℚ)+1)≤v.2 := by
    rcases root_alternative hp bal q hq hroot with ⟨k,pk,eqn⟩|⟨r,hr,hd⟩
    · obtain ⟨qt,notP⟩ := Finset.mem_sdiff.mp hq
      have big := floor q qt
      have prior : 2*u<k := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have ko := pk.odd_of_ne_two (by omega)
      have ne1 : k≠2*u+1 := by
        intro e; rw [e,pow_succ,←xval] at eqn
        exact notP ((show 2*x-1=q by omega) ▸ first)
      have ne3 : k≠2*u+3 := by
        intro e; rw [e,pow_add,←xval] at eqn
        exact second ((show q=8*x-1 by omega) ▸ qt)
      have kg : 2*u+5≤k := by have := Nat.odd_iff.mp ko; omega
      have l := Nat.pow_le_pow_right (by decide : 0<2) kg
      rw [pow_add,←xval,←eqn] at l
      exact Or.inl ⟨by omega,k,ko,eqn⟩
    · obtain ⟨v,hv,vd,le⟩ := mix q hq r hr hd
      exact Or.inr ⟨_,tagmem donor v hv,vd,(div_le_div_iff₀ (by positivity) npos).mpr (by exact_mod_cast le)⟩
  have up := total_loss ((fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N pre) ((fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor) hp sub (neutral_unique hp bal)
    pbound (pos pre) (pos donor) dbound (y:=32*x) (by omega) shape
  have charge : ((∑v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N pre,v.2)+(∑v∈(fun (N : ℕ) (L : List (ℕ×ℕ)) => (L.map fun v => (v.1,(v.2:ℚ)/N)).toFinset) N donor,v.2)) ≤ 816/(N:ℚ) := by
    refine (add_le_add (tag_sum N pre) (tag_sum N donor)).trans ?_
    rw [←add_div]; apply div_le_div_of_nonneg_right _ npos.le; exact_mod_cast cost
  let G := ∏q∈T,(1+1/(q:ℚ))
  change 1+11/(12*(x:ℚ))≤G at lo
  have xq : (64:ℚ)≤x := by exact_mod_cast xl
  have xp : (0:ℚ)<x := by linarith
  have gm : 0<G := lt_of_lt_of_le (by positivity) lo
  have small : 1-1/G ≤ 9/(10*(x:ℚ)) := by
    refine up.trans ((add_le_add charge le_rfl).trans ?_)
    dsimp [N]; push_cast
    field_simp; linarith
  have inv : (1-9/(10*(x:ℚ)))*G≤1 := (le_div_iff₀ gm).mp (by linarith)
  have posFactor : 0≤1-9/(10*(x:ℚ)) := by
    apply sub_nonneg.mpr; rw [div_le_one (by positivity)]; linarith
  have bad := (mul_le_mul_of_nonneg_left lo posFactor).trans inv
  field_simp at bad
  nlinarith

private theorem eight_gap {p q : ℕ} (pp : p.Prime ∧ p≠2) (qp : q.Prime ∧ q≠2)
    (pr : p%3=1) (qr : q%3=1) (hd : p∣q+1) (miss : q+1≠2*p) : 8*p≤q+1 := by
  have odd := Nat.odd_iff.mp (qp.1.odd_of_ne_two qp.2)
  have cp := (Nat.coprime_primes Nat.prime_two pp.1).mpr pp.2.symm
  obtain ⟨j,eq⟩ := cp.mul_dvd_of_dvd_of_dvd (show 2∣q+1 by omega) hd
  by_cases big : 4≤j
  · have := Nat.mul_le_mul_left (2*p) big; omega
  · interval_cases j <;> (try simp at eq) <;> omega

/-- The later odd-parity gain window forces both first Mersenne roots. In
particular both 2u+1 and 2u+3 are prime, so an odd u>1 is 2 modulo 3. -/
theorem two_roots {T : Finset ℕ} {K u : ℕ} (ou : Odd u) (u1 : 1<u)
    (hp : ∀q∈T,q.Prime ∧ q≠2)
    (bal : K*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (lo : 1+11/(12*(4:ℚ)^u) ≤ ∏q∈T,(1+1/(q:ℚ)))
    (hi : (∏q∈T,(1+1/(q:ℚ))) < 1+1/(4:ℚ)^u) :
    2^(2*u+1)-1∈T ∧ 2^(2*u+3)-1∈T ∧ u%3=2 := by
  classical
  let x := 4^u
  let A := 2*x-1
  let B := 4*x-3
  let D := 8*x-1
  have u3 : 3≤u := by have := Nat.odd_iff.mp ou; omega
  have xl : 64≤x := Nat.pow_le_pow_right (by decide : 0<4) u3
  have xval : x=2^(2*u) := by rw [pow_mul]; rfl
  have eA : A+1=2*x := by dsimp [A]; omega
  have eB : B+1=2*A := by dsimp [A,B]; omega
  have ae : 2^(2*u+1)-1=A := by rw [pow_succ,←xval]; dsimp [A]; omega
  have de : 2^(2*u+3)-1=D := by rw [pow_add,←xval]; dsimp [D]; omega
  have scale : (2:ℚ)^(2*u)=(4:ℚ)^u := by rw [pow_mul]; norm_num
  have am := ScaleTwoFirstRoot.first_root (even_two.mul_right u) (by omega : 2≤2*u) hp bal
    (by simpa only [scale] using lo) (by simpa only [scale] using hi)
  have hA : A∈T := ae ▸ am
  have lox : 1+11/(12*(x:ℚ))≤∏q∈T,(1+1/(q:ℚ)) := by simpa [x] using lo
  have floor (q : ℕ) (hq : q∈T) : x<q := by
    have per := Finset.one_le_prod (s:=T.erase q) (fun z _ => NinthRouting.gain_one_le z)
    have lower : 1+1/(q:ℚ)≤∏p∈T,(1+1/(p:ℚ)) := by
      rw [←Finset.mul_prod_erase T (fun p : ℕ => 1+1/(p:ℚ)) hq]
      exact le_mul_of_one_le_right (by positivity) per
    have xhi : (∏p∈T,(1+1/(p:ℚ)))<1+1/(x:ℚ) := by simpa [x] using hi
    have qpos : (0:ℚ)<q := by exact_mod_cast (hp q hq).1.pos
    have xp : (0:ℚ)<x := by exact_mod_cast (by omega : 0<x)
    have w := (div_lt_div_iff₀ qpos xp).mp (show 1/(q:ℚ)<1/(x:ℚ) by linarith)
    exact_mod_cast (show (x:ℚ)<q by linarith)
  have res (q : ℕ) (hq : q∈T) : q%3=1 := by
    have large := floor q hq
    have n3 : ¬3∣q := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp d; omega
    have n3s : ¬3∣q+1 := fun d => by
      have sm := shift_member hp bal hq Nat.prime_three (by decide) d
      have := floor 3 sm; omega
    omega
  have xm5 : x%5=4 := by
    obtain ⟨j,ej⟩ := ou
    have mod := ((show (4:ℕ)^2 ≡ 1 [MOD 5] by decide).pow j).mul_right 4
    change ((4^2)^j*4)%5=(1^j*4)%5 at mod
    dsimp [x]; rw [ej,pow_add,pow_mul]; simpa using mod
  have dm : D∈T := by
    by_contra missing
    by_cases bm : B∈T
    · apply row u3 xval xl hp floor bal lox (P:={A,B}) (by
        intro p m; simp only [Finset.mem_insert,Finset.mem_singleton] at m; rcases m with rfl|rfl <;> assumption)
        [(A,500),(B,252)] [(B,64)] (by simp [A]) missing
      · intro p h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl
        · exact ⟨500,by simp,by omega⟩
        · exact ⟨252,by simp,by dsimp [B]; omega⟩
      · intro v h; simp only [List.mem_singleton] at h; subst v; exact bm
      · intro q hq r hr dv
        obtain ⟨qt,notP⟩ := Finset.mem_sdiff.mp hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl
        · have eq := neutral_unique hp bal A hA q qt B bm dv (by rw [eB]; exact dvd_mul_left A 2)
          exact (notP (by rw [eq]; simp)).elim
        · have miss : q+1≠2*B := by
            intro e
            have d : 5∣q := by dsimp [B] at e; omega
            have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hp q qt).1).mp d
            have := floor q qt; omega
          have big := eight_gap (hp B bm) (hp q qt) (res B bm) (res q qt) dv miss
          exact ⟨(B,64),by simp,dv,by change 2*(1000*x)≤64*(q+1); dsimp [B] at big; omega⟩
      · norm_num
    · apply row u3 xval xl hp floor bal lox (P:={A}) (Finset.singleton_subset_iff.mpr hA)
        [(A,500)] [(A,252)] (by simp [A]) missing
      · intro p h; simp only [Finset.mem_singleton] at h; subst p
        exact ⟨500,by simp,by omega⟩
      · intro v h; simp only [List.mem_singleton] at h; subst v; exact hA
      · intro q hq r hr dv
        obtain ⟨qt,notP⟩ := Finset.mem_sdiff.mp hq
        simp only [Finset.mem_singleton] at hr; subst r
        have miss : q+1≠2*A := fun eq => bm ((show q=B by omega) ▸ qt)
        have big := eight_gap (hp A hA) (hp q qt) (res A hA) (res q qt) dv miss
        exact ⟨(A,252),by simp,dv,by change 2*(1000*x)≤252*(q+1); omega⟩
      · norm_num
  have p1 := Nat.Prime.of_mersenne (show (mersenne (2*u+1)).Prime by simpa only [mersenne,ae] using (hp A hA).1)
  have p3 := Nat.Prime.of_mersenne (show (mersenne (2*u+3)).Prime by simpa only [mersenne,de] using (hp D dm).1)
  have n1 : ¬3∣2*u+1 := fun h => by have := (Nat.dvd_prime p1).mp h; omega
  have n3 : ¬3∣2*u+3 := fun h => by have := (Nat.dvd_prime p3).mp h; omega
  refine ⟨am,de.symm ▸ dm,?_⟩
  have decomp := Nat.mod_add_div u 3
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with r|r|r
  · exact (n3 ⟨2*(u/3)+1,by omega⟩).elim
  · exact (n1 ⟨2*(u/3)+1,by omega⟩).elim
  · exact r

end ScaleTwoSecondRoot

namespace SixthScaleNoFiveThirteen

open Core19181Capacity Core19181Reflection Core19181MersenneTail

/- Graham path tail and an ascending finite interval check for neutral support. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem sound (extra : ℕ → Bool) (extra_sound : ∀q:ℕ,q.Prime → extra q=true) :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({5,13} : Finset ℕ)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := []
  let target : ℚ := 2
  let coefficient : ℕ := 65
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := 128*D
  let high (D : ℕ) := 130*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q)) && extra q
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  (∃ fuel, accepted fuel (3,initialL,0) = true) →
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/65) ≤ gain R) (hhi : gain R < target), False := by
  intro gain Eligible oddPart Capacity initialL target coefficient lin low high invariant Hit St Step proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted roots mass lowerStep StateBalance calculation
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b

  have take_interval {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D') :
      invariant (B+b) (D'*q) (R.erase q) := by
    have EQ (f : ℕ) : t*((f*(D'*q))*(∏ p ∈ R.erase q,p)) = f*D*(∏ p ∈ R,p) := by
      rw [hD,← Finset.mul_prod_erase R (fun r : ℕ => r) hq]
      ac_rfl
    have EC : t*(lin (B+b)*(∏ p ∈ R.erase q,(p+1))) = lin B*(∏ p ∈ R,(p+1)) := by
      rw [← Finset.mul_prod_erase R (fun r : ℕ => r+1) hq,hform]
      simp only [lin,pow_add]
      ac_rfl
    constructor
    · exact Nat.le_of_mul_le_mul_left (c := t) (by rw [EC]; exact (EQ _).trans_le E.1) ht
    · apply Nat.lt_of_mul_lt_mul_left (a := t)
      rw [EC]
      exact E.2.trans_eq (EQ _).symm
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
  have cutoff_floor {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R) :
      (lin B)/(high D-lin B)+1 ≤ p := by
    have hd := state_head E
    have e := E.2
    rw [← Finset.mul_prod_erase R (fun r => r+1) hp,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hp] at e
    have h : lin B*(p+1) < high D*p := by
      by_contra! hn
      apply (not_lt_of_ge ?_) e
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul hn (residual_le (R.erase p))
    have hg : lin B*(p+1) = lin B*p+lin B := by ring
    have hg' : high D*p = lin B*p + p*(high D-lin B) := by
      have hsum : lin B+(high D-lin B) = high D := by omega
      calc _ = (lin B+(high D-lin B))*p := congrArg (·*p) hsum.symm
           _ = _ := by ring
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  have gain_cross {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p) :
      gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
    dsimp only [gain]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by decide : 0<(128:ℕ)) hD)
    have hP : (0:ℚ)<∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have h1 : (low D:ℚ)*(∏ p ∈ R,(p:ℚ)) ≤ (lin B:ℚ)*(∏ p ∈ R,((p:ℚ)+1)) := by
      have z := (Nat.cast_le (α := ℚ)).mpr E.1
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using z
    rw [← gain_cross hp] at h1
    have hx : (low D:ℚ) ≤ (lin B:ℚ)*gain R := by
      apply le_of_mul_le_mul_right ?_ hP
      simpa only [mul_assoc] using h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  have checked_below {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)) :
      m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
    have hm : m < scale := by
      by_contra! hz
      rw [Nat.sub_eq_zero_of_le hz,mul_zero] at E
      omega
    have hd : 0 < low D := by
      by_contra! h
      rw [show low D = 0 by omega,zero_mul] at E
      omega
    have hq : (lin B:ℚ)*(scale:ℚ)<(low D:ℚ)*((scale:ℚ)-(m:ℚ)) := by
      have h := (show ((lin B*scale:ℕ):ℚ)<((low D*(scale-m):ℕ):ℚ) from by exact_mod_cast E)
      simpa only [Nat.cast_mul,Nat.cast_sub hm.le] using h
    refine ⟨hm,?_⟩
    have hd' : 0<(low D:ℚ) := by exact_mod_cast hd
    have hs' : 0<(scale:ℚ) := by exact_mod_cast hs
    apply (div_lt_iff₀ hd').mpr
    apply (lt_of_mul_lt_mul_right _ hs'.le)
    field_simp [hs'.ne']
    linarith
  have debit_prod (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod) : L.prod = t * (debit L t).prod := by
    induction L generalizing t with
    | nil =>
      have ht' : t = 1 := Nat.dvd_one.mp (by simpa using ht)
      simp [ht',debit]
    | cons p ps ih =>
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have deq (a : ℕ) : debit (p::ps) a =
          (if a%p=0 then debit ps (a/p) else p::debit ps a) := rfl
      rw [List.prod_cons] at ht ⊢
      by_cases h : p ∣ t
      · obtain ⟨v,rfl⟩ := h
        have hdiv : p ∣ p*v := dvd_mul_right p v
        have hv : v ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos ht
        have hv' : (p*v)/p = v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [mul_comm p ((p*v)/p),Nat.div_mul_cancel hdiv]
        have hind : ps.prod = v*(debit ps v).prod := by apply ih <;> assumption
        rw [deq,if_pos (Nat.mod_eq_zero_of_dvd hdiv),hv',hind]
        ring
      · have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
        have hv : t ∣ ps.prod := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa [mul_comm] using ht)
        have hn : ¬ t%p = 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hind : ps.prod = t*(debit ps t).prod := by apply ih <;> assumption
        rw [deq,if_neg hn,List.prod_cons,hind]
        ring
  have mem_of_mem_debit {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t) : p ∈ L := by
    induction L generalizing t with
    | nil => simp [debit] at h
    | cons a xs ih =>
      have deq : debit (a::xs) t =
          (if t%a=0 then debit xs (t/a) else a::debit xs t) := rfl
      by_cases he : t%a=0
      · apply List.mem_cons_of_mem
        apply ih (t := t/a)
        simpa only [deq,if_pos he] using h
      · rw [deq,if_neg he,List.mem_cons] at h
        rcases h with ha | hx
        · exact List.mem_cons.mpr (Or.inl ha)
        · exact List.mem_cons_of_mem _ (ih (t := t) hx)
  have rounded_upper {k d : ℕ} (hd : 0 < d) :
      (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
    have hpos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    apply (div_le_div_iff₀ (by exact_mod_cast hd) hpos).mpr
    have hnat : k*scale ≤ d*rounded k d := by
      unfold rounded
      have h1 := Nat.div_add_mod (k*scale+d-1) d
      have h2 := Nat.mod_lt (k*scale+d-1) hd
      omega
    exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _))
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  have lowerWalk_hit (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p) :
      v.foldl (lowerStep L p) a ≤ r.1 := by
    induction v generalizing a with
    | nil => simp at hr
    | cons h v ih =>
      rcases List.mem_cons.mp hr with hr | hr
      · subst h
        apply (lowerWalk_top L p v (lowerStep L p a r)).trans
        simpa only [lowerStep,if_pos e] using min_le_right a r.1
      · exact ih (lowerStep L p a h) hr
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 := lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  have lowerWalk_floor (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1) : b ≤ v.foldl (lowerStep L p) a := by
    induction v generalizing a with
    | nil => exact ha
    | cons h v ih =>
      apply ih (lowerStep L p a h)
      · by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
        · simpa only [lowerStep,if_pos e] using le_min ha (hv h List.mem_cons_self)
        · simpa only [lowerStep,if_neg e] using ha
      · exact fun r hr => hv r (List.mem_cons_of_mem _ hr)
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p := lowerWalk_floor L p v _ _ (by omega) hv
  have prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
    induction L with
    | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | cons d ds ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
          (hL d List.mem_cons_self)).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)
  have find_donor (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t) :
      ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
    induction v with
    | nil =>
      obtain ⟨p,hm,_⟩ := hd
      simp at hm
    | cons p ps ih =>
      by_cases e : p ∣ t
      · refine ⟨p,List.mem_cons_self,e,?_⟩
        simp [List.find?,Nat.mod_eq_zero_of_dvd e]
      · obtain ⟨d,hd,he⟩ := hd
        rcases List.mem_cons.mp hd with h | h
        · subst d
          exact (e he).elim
        · obtain ⟨s,hm,hs,hf⟩ := ih ⟨d,h,he⟩
          refine ⟨s,List.mem_cons_of_mem _ hm,hs,?_⟩
          have hz : ¬ t%p = 0 := fun hh => e (Nat.dvd_of_mod_eq_zero hh)
          have hb : (t % p == 0) = false := by simpa using hz
          simpa only [List.find?,hb] using hf
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
  have divisor_sublist {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod) :
      ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
    induction L generalizing d with
    | nil =>
      have hone : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      exact ⟨[], .slnil, rfl, by simp [subProducts]⟩
    | cons p ps ih =>
      have hp : Nat.Prime p := hprime p (by simp)
      have hps : ∀ r ∈ ps, Nat.Prime r := fun r hr => hprime r (by simp [hr])
      change d ∣ p * ps.prod at hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        obtain ⟨S,hS,hprod,hrow⟩ :=
          ih hps (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
        refine ⟨p :: S, ?_, by simpa [hprod], ?_⟩
        · first | exact .cons_cons p hS | exact .cons₂ p hS
        · change p * e ∈ subProducts ps ++ (subProducts ps).map (p * ·)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hrow,rfl⟩))
      · have hd' : d ∣ ps.prod :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        obtain ⟨S,hS,hprod,hrow⟩ := ih hps hd'
        refine ⟨S,.cons p hS,hprod,?_⟩
        change d ∈ subProducts ps ++ (subProducts ps).map (p * ·)
        exact List.mem_append.mpr (Or.inl hrow)
  have exponent_in_row {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N) :
      ∃ j ∈ List.range 7, start N t + j = b := by
    have hquot : N / t < 2 ^ b := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hstart_eq : start N t = Nat.log 2 (N / t) + 1 := by
      dsimp only [start]
      rw [Nat.log2_eq_log_two, max_eq_right (by omega)]
    have hstart_le : start N t ≤ b := by
      rw [hstart_eq]
      by_cases hz : N / t = 0
      · simpa [hz] using hb
      · have := Nat.log_lt_of_lt_pow hz hquot
        omega
    have hfirst : N < 2 ^ start N t * t := by
      apply (Nat.div_lt_iff_lt_mul ht).mp
      rw [hstart_eq]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hlast : b < start N t + 7 := by
      by_contra! h
      have hbig := Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hscale : 2 ^ (start N t + 7) * t = 128 * (2 ^ start N t * t) := by
        rw [pow_add]
        ring
      rw [hscale, ← heq] at hbig
      omega
    refine ⟨b - start N t, List.mem_range.mpr (by omega), by omega⟩
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : trialPrimes.any (proper q) = false :=
      List.any_eq_false.mpr (fun d _ h => Bool.false_ne_true ((proper_prime hq d).symm.trans h))
    simp only [screen,decide_eq_true he,hany,extra_sound q hq,Bool.not_false,Bool.and_self]
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ row N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [row, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    try dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    exact List.mem_flatMap.mpr ⟨_,ht,
      mem_row_of_form hp hb hform hlo hhi (screen_prime (hR q hq).1 he)⟩
  have subProduct_closed {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L) : P t := by
    induction L generalizing t with
    | nil =>
      have he : t = 1 := by simpa [subProducts] using ht
      simpa only [he] using hone
    | cons p L ih =>
      have htail : ∀ r ∈ L, P r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
      change t ∈ subProducts L ++ (subProducts L).map (p * ·) at ht
      rcases List.mem_append.mp ht with hx | hx
      · exact ih htail hx
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hmul p u (hL p (by simp)) (ih htail hu)
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [row] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      try dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
  have hits_canonical {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L) :
      h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
    obtain ⟨_,_,ht,_,hform⟩ := hits_spec (fun p hp => (hL p hp).1.pos) hh
    have hn : ¬ 2 ∣ h.2.1 := subProduct_closed (by decide : ¬ 2 ∣ (1:ℕ))
      (fun _ _ => Nat.prime_two.not_dvd_mul)
      (fun p hp hd => (hL p hp).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL p hp).1).mp hd).symm) ht
    have ht0 : h.2.1 ≠ 0 := fun hz => hn (by simp [hz])
    have hv : (h.1+1).factorization 2 = h.2.2 := by
      rw [hform, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h.2.2) ?_,hv.symm⟩
    calc 2^h.2.2*h.2.1 = h.1+1 := hform.symm
         _ = 2^h.2.2*oddPart h.1 := by
           rw [← hv]
           exact (Nat.ordProj_mul_ordCompl_eq_self (h.1+1) 2).symm
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := ha.factorization
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]
  have ledger_sum (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D) :
      (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := inc a (by simp)
      have hr : ∀ p ∈ L, p ∈ D := fun p h => inc p (by simp [h])
      have atom (p : ℕ) : (a :: L).count p * w p =
          (if p = a then w a else 0) + L.count p * w p := by
        by_cases h : p = a
        · subst p
          simp [List.count_cons, Nat.add_mul, Nat.add_comm]
        · simp [List.count_cons, h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun p _ => atom p), Finset.sum_add_distrib, ih hr]
      simp [ha]
  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) (show 1 ≤ v.count q from hc)
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)
  have atom_bound {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
      mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmq
    calc
      mass q ≤ 2 / ((m : ℚ)-1) := by
        dsimp only [mass]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat] using
          (rounded_upper (k:=2) (d:=m-1) (by omega))
  have pure_cost {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)) :
      ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
    let E := Q.filter (fun q => q ≤ 64*N)
    let j := (64*N+1).log2
    have hj : 1 ≤ j := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by decide)
      simpa using (show 2 ≤ 64*N+1 by omega)
    have hprev : 2^j ≤ 64*N+1 := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hE : ∀ q ∈ E, 2 ≤ q := fun q hq => hN.trans (hfloor q (Finset.mem_filter.mp hq).1)
    have hs := mersenne_interval_tail Q E hj hprev hfloor hpow hE
      (fun q hq _ hhi => Finset.mem_filter.mpr ⟨hq,hhi⟩)
    let w := fun q : ℕ => rounded 2 (q-1)
    have hcnt := covered_sum E ((row N 1).map (fun t : Hit => t.1)) w
      (fun q hq => coverage q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hsumNat : (∑ q ∈ E, w q) ≤ ((row N 1).map (fun r => rounded 2 (r.1-1))).sum := by
      simpa [w, List.map_map, Function.comp_def] using hcnt
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hlo : ∑ q ∈ E, mass q ≤
        (((row N 1).map (fun r => rounded 2 (r.1-1))).sum : ℚ)/scale := calc
      _ ≤ ∑ q ∈ E, (w q : ℚ)/scale :=
        Finset.sum_le_sum (fun q hq => atom_bound (hE q hq) le_rfl)
      _ = ((∑ q ∈ E, w q : ℕ) : ℚ)/scale := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsumNat) hscale.le
    have htp : 2 < tailPower N := by
      change 2 < 2^(j+1)
      have : (2:ℕ)^2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htail : 4 / ((2:ℚ)^(j+1)-2) ≤ (rounded 4 (tailPower N-2) : ℚ)/scale := by
      have h := rounded_upper (k:=4) (d:=tailPower N-2) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ tailPower N)] at h
      simpa only [tailPower, j, Nat.cast_pow, Nat.cast_ofNat] using h
    calc
      _ ≤ (∑ q ∈ E, mass q) + 4 / ((2:ℚ)^(j+1)-2) := hs
      _ ≤ _ := add_le_add hlo htail
      _ = (mersenneCost N : ℚ)/scale := by simp only [mersenneCost, Nat.cast_add, add_div]
  have node_mass {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q) :
      (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
    classical
    let P := (roots R).filter (fun q => oddPart q = 1)
    let M := (roots R).filter (fun q => ¬oddPart q = 1)
    let v := hits N L
    let donor := fun q => label L (oddPart q)
    let w := fun p => rounded 2 (lower N L v p-1)
    have hpL : ∀ p ∈ L, Nat.Prime p := fun p hp => (hL p hp).1
    have hD := ledger_pos hpL
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hqm (q : ℕ) (hq : q ∈ roots R) :
        q ∈ R ∧ ∀ r ∈ R, ¬r ∣ q+1 := Finset.mem_filter.mp hq
    have hform (q : ℕ) (hq : q ∈ roots R) :=
      root_form hcap hR (hqm q hq).1 (hqm q hq).2
    have hPow (q : ℕ) (hq : q ∈ P) : q+1 = 2^(q+1).factorization 2 := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have h : q+1 = 2^(q+1).factorization 2 * oddPart q := (hform q hr).2.2
      simpa only [ho,mul_one] using h
    have pure : ∑ q ∈ P, mass q ≤ (mersenneCost N : ℚ)/scale := by
      apply pure_cost P hN (fun q hq => hfloor q (hqm q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨_,hPow q hq⟩)
      intro q hq hH
      have hr := (Finset.mem_filter.mp hq).1
      have hm := (hqm q hr).1
      apply List.mem_map.mpr
      refine ⟨⟨q,1,(q+1).factorization 2⟩,?_,rfl⟩
      exact mem_row_of_form (by decide) (hform q hr).1 (by simpa using hPow q hq)
        (hfloor q hm) hH (screen_prime (hR q hm).1 (helig q hm))
    have hlabel (q : ℕ) (hq : q ∈ M) : donor q ∈ L ∧ donor q ∣ oddPart q := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      exact label_dvd_mem ho (hform q hr).2.1 hpL
    have hMsub : M ⊆ R := fun q hq => (hqm q (Finset.mem_filter.mp hq).1).1
    have count (p : ℕ) (hp : p ∈ L.toFinset) :
        (M.filter (fun q => donor q = p)).card ≤ L.count p := by
      let T := M.filter (fun q => donor q = p)
      have ht : T ⊆ R := fun q hq => hMsub (Finset.mem_filter.mp hq).1
      have hroots : ∀ q ∈ T, ∀ r ∈ R, ¬r ∣ q+1 :=
        fun q hq => (hqm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      have hch : ∀ q ∈ T, p ∣ oddPart q := by
        intro q hq
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
        simpa only [←hd] using (hlabel q hm).2
      have hk := charge_card hcap hD.ne' (hpL p (List.mem_toFinset.mp hp))
        (fun r hr => (hR r hr).1) ht hroots hch
      simpa only [ledger_count L hpL] using hk
    have hv : ∀ r ∈ v, N ≤ r.1 := fun r hr =>
      (hits_spec (fun p hp => (hpL p hp).pos) hr).1
    have hmixed (q : ℕ) (hq : q ∈ M) : mass q ≤ (w (donor q) : ℚ)/scale := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have hm := hqm q hr
      have hle : lower N L v (donor q) ≤ q := by
        by_cases h : q ≤ 64*N
        · have hit := root_mem_hits hcap hR hpL hm.1 hm.2 (helig q hm.1) (hfloor q hm.1) h
          exact lower_le_hit hit ho
        · exact (lower_le_cap N L v (donor q)).trans (by omega)
      exact atom_bound (hN.trans (lower_range (donor q) hv)) hle
    have hm := charge_bound M L.toFinset donor (fun p => L.count p)
      (fun p => (w p : ℚ)/scale) (fun q hq => List.mem_toFinset.mpr (hlabel q hq).1)
      count (fun _ _ => div_nonneg (by positivity) hscale.le) hmixed
    have heq : (∑ p ∈ L.toFinset, (L.count p : ℚ) * ((w p : ℚ)/scale)) =
        ((L.map w).sum : ℚ)/scale := by
      rw [← ledger_sum L.toFinset w L (fun p hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [heq] at hm
    have hs := Finset.sum_filter_add_sum_filter_not (roots R) (fun q => oddPart q = 1) mass
    change (∑ q ∈ P, mass q) + (∑ q ∈ M, mass q) = _ at hs
    rw [←hs]
    calc
      _ ≤ (mersenneCost N : ℚ)/scale + ((L.map w).sum : ℚ)/scale := add_le_add pure hm
      _ = _ := by
        change _ = ((mersenneCost N + (L.map w).sum : ℕ) : ℚ)/scale
        have hs : ((mersenneCost N + (L.map w).sum : ℕ) : ℚ) =
            (mersenneCost N : ℚ) + ((L.map w).sum : ℚ) := Nat.cast_add _ _
        exact (add_div (mersenneCost N : ℚ) ((L.map w).sum : ℚ) (scale : ℚ)).symm.trans
          (congrArg (fun x : ℚ => x/(scale : ℚ)) hs.symm)
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
  have foldPick_sources {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r) : r ∈ v ∨ x = some r := by
    induction v generalizing x with
    | nil => exact Or.inr he
    | cons h v ih =>
      rcases ih (x := pick x h) he with hr | hr
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases pick_sources hr with hr | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl hr))
        · exact Or.inr hx
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  have accZero (s : St) : accepted 0 s = false := rfl
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  have accepted_sound (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w) :
      ∀ fuel s, accepted fuel s = true → ¬P s := by
    intro fuel
    induction fuel with
    | zero => intro s h; simp only [accZero, Bool.false_eq_true] at h
    | succ n ih =>
      intro s h hs
      have hm := move s hs
      rw [accSucc] at h
      cases he : step s with
      | inl flag => simpa only [he] using hm
      | inr rest =>
        cases rest with
        | inl v =>
          exact ih v (by simpa only [he] using h) (by simpa only [he] using hm)
        | inr c =>
          rcases c with ⟨r,v,w⟩
          have both : accepted n v = true ∧ accepted n w = true := by
            simpa only [he,Bool.and_eq_true] using h
          rcases (show P v ∨ P w by simpa only [he] using hm) with hv | hw
          · exact ih v both.1 hv
          · exact ih w both.2 hw
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      3 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  have first_le_residual {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  have empty_window {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  have first_is_root {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : ∀ r ∈ R, ¬r ∣ v.1+1 := by
    have hfloor := first_le_residual M hf
    have hodd := (M.2.2.1 v.1 hq).1.eq_two_or_odd.resolve_left (M.2.2.1 v.1 hq).2
    have heven : 2 ∣ v.1+1 := by omega
    intro r hr hd
    have hrp := M.2.2.1 r hr
    have hc : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hrp.1).mpr hrp.2.symm
    have hdbl := Nat.le_of_dvd (by omega : 0 < v.1+1) (hc.mul_dvd_of_dvd_of_dvd heven hd)
    have H := hfloor r hr
    have hp := hrp.1.two_le
    omega
  have present_model {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : Model (take s v) (R.erase v.1) := by
    have hhit := firstHit_mem hf
    have hfloor := first_le_residual M hf
    have hcan := hits_canonical M.2.2.2.1 hhit
    obtain ⟨hlo,_,_,_,hform⟩ := hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) hhit
    have ht : 0 < v.2.1 := by
      rw [hcan.1]
      exact Nat.ordCompl_pos 2 (by omega : v.1+1 ≠ 0)
    have hdiv : v.2.1 ∣ s.2.1.prod := by
      rw [hcan.1]
      exact root_dvd M.2.1 (fun p hp => (M.2.2.1 p hp).1) hq (first_is_root M hf hq)
    have hsplit := debit_prod s.2.1 v.2.1 (fun p hp => (M.2.2.2.1 p hp).1) hdiv
    have E := take_interval M.1 hq ht hform hsplit
    have C := take_root M.2.1 hq (D' := (debit s.2.1 v.2.1).prod)
      (hsplit.trans (congrArg (fun t => t * (debit s.2.1 v.2.1).prod) hcan.1))
    have old {p : ℕ} (hp : p ∈ R.erase v.1) : p ∈ R := Finset.mem_of_mem_erase hp
    have hcredit {p : ℕ} (hp : p ∈ (take s v).2.1) :
        p ∈ s.2.1 ∨ p = v.1 := by
      rcases List.mem_append.mp hp with hd | hq'
      · exact Or.inl (mem_of_mem_debit hd)
      · exact Or.inr (List.mem_singleton.mp hq')
    refine ⟨?_,?_,(fun p hp => M.2.2.1 p (old hp)),?_,?_,
      (fun p hp => M.2.2.2.2.2.1 p (old hp)),?_,?_,
      (fun r hr p hp q hq' => M.2.2.2.2.2.2.2.2 r (old hr) p (old hp) q (old hq'))⟩
    · simpa [take,List.prod_append] using E
    · simpa [take,List.prod_append] using C
    · intro p hp
      rcases hcredit hp with hold | rfl
      · exact M.2.2.2.1 p hold
      · exact M.2.2.1 _ hq
    · intro p hp hrem
      rcases hcredit hp with hold | heq
      · exact M.2.2.2.2.1 p hold (old hrem)
      · exact (Finset.ne_of_mem_erase hrem) heq
    · intro p hp
      have hn := hfloor p (old hp)
      have hne := Finset.ne_of_mem_erase hp
      change v.1+1 ≤ p
      omega
    · have hc := cutoff_six M
      change 3 ≤ v.1+1
      omega
  have fork_model {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
    by_cases hq : v.1 ∈ R
    · exact Or.inr (present_model M hf hq)
    · left
      apply skip_model M
      · intro p hp
        have hle := first_le_residual M hf p hp
        have hne : p ≠ v.1 := by rintro rfl; exact hq hp
        omega
      · have hc := cutoff_six M
        have hlo := (hits_spec (fun p hp => (M.2.2.2.1 p hp).1.pos) (firstHit_mem hf)).1
        omega
  have step_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
    have habove : ¬high (den s) ≤ lin s.2.2 := not_le_of_gt (state_head M.1)
    by_cases hd : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true
    · have hs : step s = .inl false := by simp only [step,if_neg habove,if_pos hd]
      simpa only [hs] using hdef hd
    · cases hf : firstHit (hits (cutoff s) s.2.1) with
      | none =>
        have hs : step s = .inr (.inl (skip s (64*cutoff s))) := by simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using jump_model M hf
      | some v =>
        have hs : step s = .inr (.inr (v,skip s v.1,take s v)) := by
          simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using fork_model M hf
  have move (s : St)
      (hs : ∃ R : Finset ℕ, Model s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro hdv
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      have hn : lin s.2.2*scale < low s.2.1.prod*(scale-totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) := of_decide_eq_true hdv
      have hspos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
      obtain ⟨hscale,hchk⟩ := checked_below (by decide : 0 < scale) hn
      exact Core19181Reflection.reject_node M.2.2.1 M.2.2.2.2.2.2.2.2 (by positivity)
        (lower_gain M.1 (donor_pos M) (fun p hp => (M.2.2.1 p hp).1.pos)) hmass
        ((div_lt_one hspos).mpr (by exact_mod_cast hscale)) hchk)
    cases he : step s with
    | inl _ => simpa only [he] using sem
    | inr right =>
      cases right with
      | inl v => exact ⟨R, by simpa only [he] using sem⟩
      | inr branch =>
        obtain ⟨h,v,w⟩ := branch
        have alt : Model v R ∨ Model w (R.erase h.1) := by simpa only [he] using sem
        exact alt.elim (fun hv => Or.inl ⟨R,hv⟩) (fun hw => Or.inr ⟨R.erase h.1,hw⟩)
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
  have unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
      (capacity : Capacity R D) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hR p hp q hq hd he
    by_contra hne
    have hprime := (hr r hR).1
    have h2 : ¬2 ∣ r := fun h =>
      (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
    have hsub : ({p,q} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rwa [Finset.mem_singleton.mp hx]
    have hpair : oddPart p*oddPart q ∣ ∏ v ∈ R,oddPart v := by
      have h := Finset.prod_dvd_prod_of_subset _ _ oddPart hsub
      simpa only [Finset.prod_pair hne] using h
    have rr : r*r ∣ D*∏ v ∈ R,v :=
      ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
        (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
    rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
    have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
    rcases hprime.dvd_mul.mp leftover with h | h
    · exact (hr r hR).2.2 h
    · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
      exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
  have root_interval {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
      (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
      (u : (lin 0:ℚ)*gain R < (high D:ℚ)) : invariant 0 D R := by
    have pos : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have l' := mul_le_mul_of_nonneg_right l pos.le
    have u' := mul_lt_mul_of_pos_right u pos
    rw [mul_assoc,gain_cross hp] at l' u'
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using l'
    · apply (Nat.cast_lt (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using u'
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/65) ≤ gain R)
      (hhi : gain R < target) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by simp [initialL]
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      norm_num [low,lin,coefficient,initialL,target] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      norm_num [high,lin,coefficient,initialL,target] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root

end SixthScaleNoFiveThirteen

namespace SixthScaleNoFiveThirteen
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
/-- The neutral Graham support missing both initial primes has gain below 128/65. -/
theorem gap {R : Finset ℕ} (hp : ∀q∈R,q.Prime ∧ q≠2) (h5 : 5∉R) (h13 : 13∉R)
    (cap : (∏q∈R,ordCompl[2](q+1)) ∣ ∏q∈R,q)
    (lo : (128/65:ℚ) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ)))<2) : False := by
  apply sound (fun _ => true) (fun _ _ => rfl) _ hp
  · intro q hq he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact h5 hq
    · exact h13 ((Finset.mem_singleton.mp h) ▸ hq)
  · simpa using cap
  · norm_num at lo ⊢
    exact lo
  · exact hi
  · exact ⟨20,by decide +kernel⟩
end SixthScaleNoFiveThirteen


namespace GeneralEvenSeed
open FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega
/-- At every even binary scale, a neutral cyclotomic index either uses 3 or
has odd radical parity and uses the first Mersenne prime at its own scale. -/
theorem abundant_or_window {h d : ℕ} (hh : 6≤h) (eh : Even h) (od : Odd d) (gt : 1<d)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (gainT : (∏ q∈T,(1+1/(q:ℚ)))<2)
    (bal : ((cyclotomic d ℤ).eval (-(2:ℤ)^h)).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T) :
    (128/65:ℚ) ≤ (∏ q∈T,(1+1/(q:ℚ))) ∨ (μ (radical d)= -1 ∧ let G := ∏ q∈T,(1+1/(q:ℚ))
      let X := (2:ℚ)^(h*(d/radical d))
      1+11/(12*X)≤G ∧ G<1+1/X) := by
  let N : ℕ := 2^h
  have hN : 4≤N := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤h)
  have h4 : (4:ℚ)≤N := by exact_mod_cast hN
  let m := radical d
  let u := d/m
  have sq : Squarefree m := squarefree_radical
  have um : u*m=d := Nat.div_mul_cancel radical_dvd_self
  have m1 : 1< m := Nat.one_lt_radical_iff.mpr gt
  have om : Odd m := (Nat.odd_mul.mp (um ▸ od)).2
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have supp (p : ℕ) (pp : p.Prime) (pu : p∣u) : p∣m := by
    have hd := pu.trans (dvd_mul_right u m)
    rw [um] at hd
    have pm := Nat.mem_primeFactors.mpr ⟨pp,hd,od.pos.ne'⟩
    rw [←Nat.primeFactors_radical d] at pm
    exact Nat.dvd_of_mem_primeFactors pm
  let w := 1/(N:ℚ)^u
  let C := ∏ i∈m.divisors.erase 1,(1+w^i)^(μ (m/i))
  have wp : 0<w := by dsimp [w]; positivity
  have w4 : w≤1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact h4.trans (le_self_pow₀ (by linarith : (1:ℚ)≤(N:ℚ)) ou.pos.ne')
  have pos : 0<C := Finset.prod_pos fun i _ => zpow_pos (by positivity) _
  have normalized := OddCycloNormal.normalize_at (b:=N^u) om (by positivity)
  rw [←Finset.mul_prod_erase m.divisors
    (fun i => (1+(1/((N^u:ℕ):ℚ))^i)^(μ (m/i))) (Nat.mem_divisors.mpr ⟨one_dvd _,om.pos.ne'⟩)] at normalized
  have poly : ((cyclotomic d ℤ).eval (-(N:ℤ))).natAbs =
      ((cyclotomic m ℤ).eval (-((N^u:ℕ):ℤ))).natAbs := by
    rw [←um,←OddCycloNormal.expand_supported ou.pos.ne' supp,expand_eval,ou.neg_pow]
    push_cast
    rfl
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_one,Nat.div_one] at normalized
  change _ = ((N:ℚ)^u)^m.totient*((1+w)^(μ m)*C) at normalized
  simp only [Nat.cast_pow,Nat.cast_ofNat] at poly
  rw [←poly] at normalized
  let P := (h*u*m.totient : ℕ)
  have power : ((N:ℚ)^u)^m.totient=(2:ℚ)^((P:ℕ):ℤ) := by
    rw [zpow_natCast]
    dsimp only [P,N]
    push_cast
    rw [pow_mul,pow_mul]
  rw [power] at normalized
  have bal' : ((cyclotomic d ℤ).eval (-(N:ℤ))).natAbs*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat,Nat.add_comm 1] using bal

  by_cases parity : μ m=1
  · left
    rw [parity,zpow_one] at normalized
    have evenBounds := (FixedCoreMobiusFour.windows wp w4 m1 om sq).1 parity
    change 1 < (1+w)*C ∧ (1+w)*C < 1+w at evenBounds
    let V := (1+w)*C
    let G := ∏ q∈T,(1+1/(q:ℚ))
    have oneG : 1≤G := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
    have vp : 1<V := evenBounds.1
    have vv : V<1+w := evenBounds.2
    have highN : 64≤N := Nat.pow_le_pow_right (by decide : 0<2) hh
    have h64 : (64:ℚ)≤N := by exact_mod_cast highN
    have wy : w ≤ 1/64 := one_div_le_one_div_of_le (by norm_num)
      (h64.trans (le_self_pow₀ (by linarith : (1:ℚ)≤(N:ℚ)) ou.pos.ne'))
    obtain ⟨k,eq⟩ := OddNormalizedPaths.normalized_dyadic hp bal' normalized
    change V*G=(2:ℚ)^k at eq
    have h1 : 1<V*G := vp.trans_le (le_mul_of_one_le_right (by linarith) oneG)
    have h2 : 2≤V*G := by
      by_contra! less
      have := OddNormalizedPaths.dyadic_between eq (by linarith) less
      linarith
    have gain : 2 < (65/64:ℚ)*G := h2.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by linarith : 0<G))
    change (128/65:ℚ)≤G
    linarith
  have neg := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq)).resolve_left parity
  have bound := (FixedCoreMobiusFour.windows wp w4 m1 om sq).2 neg
  change 1/2<C/(1+w) ∧ C/(1+w)<1 ∧ 1+11*w/12≤(1+w)/C ∧ (1+w)/C<1+w at bound
  let G := ∏q∈T,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
  have gp : 0<G := by linarith
  rw [neg,zpow_neg_one] at normalized
  obtain ⟨k,hk⟩ := OddNormalizedPaths.normalized_dyadic hp bal' normalized
  have ratio : (1+w)⁻¹*C=C/(1+w) := by ring
  rw [ratio] at hk
  change (C/(1+w))*G=(2:ℚ)^k at hk
  have vg : C/(1+w)*G=1 := OddNormalizedPaths.dyadic_between hk
    (bound.1.trans_le (le_mul_of_one_le_right (by positivity) g1))
    ((mul_lt_mul_of_pos_right bound.2.1 gp).trans (by simpa only [one_mul] using gainT))
  have gg : G=(1+w)/C := by
    apply (eq_div_iff pos.ne').mpr
    field_simp at vg
    linarith [vg]
  have scale : w=1/(2:ℚ)^(h*u) := by dsimp only [w,N]; push_cast; rw [pow_mul]
  right
  refine ⟨neg,?_,?_⟩
  · change _ ≤ G
    calc 1+11/(12*(2:ℚ)^(h*u))=1+11*w/12 := by rw [scale]; ring
         _ ≤ G := by rw [gg]; exact bound.2.2.1
  · change G < 1+1/(2:ℚ)^(h*u)
    rw [←scale,gg]; exact bound.2.2.2

/-- Beyond any odd multiple of six whose half is divisible by three, a
neutral group of odd radical parity would require incompatible Mersenne exponents. -/
theorem sixth_abundant {t d : ℕ} (ot : Odd t) (thr : 3∣t) (od : Odd d) (gt : 1<d)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (gainT : (∏ q∈T,(1+1/(q:ℚ)))<2)
    (bal : ((cyclotomic d ℤ).eval (-(2:ℤ)^(2*t))).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T) :
    (128/65:ℚ)≤∏ q∈T,(1+1/(q:ℚ)) := by
  have tt : 6≤2*t := by have := Nat.le_of_dvd ot.pos thr; omega
  rcases abundant_or_window tt (even_two.mul_right t) od gt hp gainT bal with h|h
  · exact h
  obtain ⟨_,lo,hi⟩ := h
  let u := d/radical d
  have um : u*radical d=d := Nat.div_mul_cancel radical_dvd_self
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have big : 1<t*u := by
    have t3 := Nat.le_of_dvd ot.pos thr
    exact (show 1<t by omega).trans_le (Nat.le_mul_of_pos_right _ ou.pos)
  have power : (2:ℚ)^(2*t*u)=4^(t*u) := by rw [Nat.mul_assoc,pow_mul];norm_num
  change 1+11/(12*(2:ℚ)^(2*t*u))≤_ at lo
  change _<1+1/(2:ℚ)^(2*t*u) at hi
  rw [power] at lo hi
  have hb : ((cyclotomic d ℤ).eval (-(2:ℤ)^(2*t))).natAbs*(∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [Nat.add_comm 1] using bal
  have res := (ScaleTwoSecondRoot.two_roots (ot.mul ou) big hp hb lo hi).2.2
  have dv : 3∣t*u := thr.trans (dvd_mul_right _ _)
  omega


end GeneralEvenSeed

namespace GeneralEvenSeed
open FixedCoreOddLayers UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega

/-- Count specified cyclotomic divisor groups after reserving the initial
seed N+1 and the odd part of the core supply. -/
theorem shifted_credits {N b c C Z : ℕ} {S I : Finset ℕ} (credits : Finset ℕ) (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (bal : C*(N^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S)
    (reserve : ∀ {A d : ℕ} {T : Finset ℕ}, T⊆S → (N+1)*C∣A → d∣c →
      A*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T=d*(fun S : Finset ℕ => ∏ q∈S,q) T → Z∣d*(fun S : Finset ℕ => ∏ q∈S,q) T)
    (indices : I⊆b.divisors.erase 1)
    (neutral : ∀ i∈I, ∀ T⊆S, (∀q∈T, ¬q∣Z) →
      ((Polynomial.cyclotomic i ℤ).eval (-(N:ℤ))).natAbs * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = (fun S : Finset ℕ => ∏ q∈S,q) T → ∃ q∈credits,q∈T) :
    I.card ≤ Ω (c / c.gcd Z) + (credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣Z)).card := by
  classical
  let F (i:ℕ) := ((Polynomial.cyclotomic i ℤ).eval (-(N:ℤ))).natAbs
  let J := b.divisors \ I
  have inc : I ⊆ b.divisors := indices.trans (Finset.erase_subset _ _)
  have base : 1 ∈ J := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,ob.pos.ne'⟩,?_⟩
    intro hm
    exact (Finset.mem_erase.mp (indices hm)).1 rfl
  have f1 : F 1=N+1 := by
    simp only [F,Polynomial.cyclotomic_one,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one]
    rw [show -(N:ℤ)-1 = -((N+1:ℕ):ℤ) by push_cast;ring]
    rw [Int.natAbs_neg]; rfl
  let K := C * ∏ i∈J,F i
  have tK : (N+1)*C ∣ K := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem F base
    refine ⟨u,?_⟩
    change C * (∏ i∈J,F i) = _
    rw [hu,f1]; ring
  have product : ∏ i∈b.divisors,F i=N^b+1 := OddCycloNormal.product_abs ob N
  have bal2 : K*(∏ i ∈ I,F i)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
    rw [←bal,←product]
    dsimp only [K,J]
    rw [mul_assoc C,Finset.prod_sdiff inc]
  obtain ⟨T,R,d,e,dis,cover,hde,et,er⟩ := NinthRouting.split_support S hS bal2
  have st : T⊆S := cover ▸ Finset.subset_union_left
  have sr : R⊆S := cover ▸ Finset.subset_union_right
  have he : e≠0 := fun h => hc (by simpa [h] using hde.symm)
  have hd : d∣c := ⟨e,hde.symm⟩
  have seed_dvd : Z ∣ d*(fun S : Finset ℕ => ∏ q∈S,q) T := reserve st tK hd et
  have used {p:ℕ} (pp : p.Prime) (div : p∣Z) : p∉R := by
    intro hr
    rcases pp.dvd_mul.mp (div.trans seed_dvd) with dh|ph
    · exact outside p (sr hr) (dh.trans hd)
    · obtain ⟨q,hq,hqp⟩ := (pp.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp ph
      have eq := (Nat.prime_dvd_prime_iff_eq pp (hS q (st hq)).1).mp hqp
      exact Finset.disjoint_left.mp dis (eq ▸ hq) hr
  let L := I.toList.map F
  have lp : L.prod=∏ i∈I,F i := I.prod_map_toList F
  have cnt := ScaleTwoAllocation.finite_budget credits L R e he (fun q hq => hS q (sr hq))
    (by simpa only [lp] using er)
    (by
      intro A hA V hV
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp hA
      subst A
      exact neutral i (Finset.mem_toList.mp hi) V (hV.trans sr) (fun q hv dv => used (hS q (sr (hV hv))).1 dv (hV hv)))
  let g := c.gcd Z
  have cp : g.Coprime ((fun S : Finset ℕ => ∏ q∈S,q) T) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    ((hS q (st hq)).1.coprime_iff_not_dvd.mpr (fun z => outside q (st hq) (z.trans (Nat.gcd_dvd_left _ _)))).symm)
  have gd : g∣d := cp.dvd_of_dvd_mul_right ((Nat.gcd_dvd_right c Z).trans seed_dvd)
  obtain ⟨f,hf⟩ := gd
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have quo : c/g=f*e := by rw [←hde,hf,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
  have fn : f≠0 := fun h => hc (by simpa [hf,h] using hde.symm)
  change I.card ≤ Ω (c/g)+_
  rw [quo,ArithmeticFunction.cardFactors_mul fn he]
  simp only [L,List.length_map,Finset.length_toList] at cnt
  have sub : credits ∩ R ⊆ credits.filter (fun q => q.Prime ∧ ¬q∣c ∧ ¬q∣Z) := by
    intro q hq
    obtain ⟨cr,qr⟩ := Finset.mem_inter.mp hq
    have pp := (hS q (sr qr)).1
    exact Finset.mem_filter.mpr ⟨cr,pp,outside q (sr qr),fun h => used pp h qr⟩
  have le := Finset.card_le_card sub
  omega

end GeneralEvenSeed

namespace GeneralEvenSeed
open FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

/-- The initial factor already contains both 5 and 13 throughout this class. -/
theorem base65 {t : ℕ} (ot : Odd t) (thr : 3∣t) : 65∣2^(2*t)+1 := by
  obtain ⟨v,rfl⟩ := thr
  have ov := (Nat.odd_mul.mp ot).2
  rw [←Nat.mul_assoc,pow_mul]
  rw [show (65:ℕ)=2^(2*3)+1 by decide]
  simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (2^(2*3):ℕ) 1

/-- Reserve the odd shifts of the two compulsory primes as well as the initial factor. -/
theorem reserve65 {Y A c d : ℕ} {T S : Finset ℕ}
    (f5 : 5∣Y) (f13 : 13∣Y) (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S)
    (sub : T⊆S) (supply : Y∣A) (dc : d∣c)
    (eq : A*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T = d*(fun S : Finset ℕ => ∏ q∈S,q) T) :
    Y*((if 5∣c then 1 else 3)*(if 13∣c then 1 else 7))∣d*(fun S : Finset ℕ => ∏ q∈S,q) T := by
  have inside {p : ℕ} (pr : p.Prime) (seed : p∣Y) (out : ¬p∣c) : p∈T := by
    have rd := (((seed.trans supply).trans (dvd_mul_right A ((fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T))).trans (dvd_of_eq eq))
    rcases pr.dvd_mul.mp rd with pd|pd
    · exact (out (pd.trans dc)).elim
    · obtain ⟨q,hq,dq⟩ := (pr.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp pd
      have e := (Nat.prime_dvd_prime_iff_eq pr (hp q (sub hq)).1).mp dq
      exact e ▸ hq
  have op (p : ℕ) (h : p∈T) : ordCompl[2](1+p)∣(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T :=
    Finset.dvd_prod_of_mem (fun q:ℕ => ordCompl[2](1+q)) h
  have s3 : (if 5∣c then 1 else 3)∣(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T := by
    split_ifs with h
    · exact one_dvd _
    · rw [←show ordCompl[2](1+5)=3 by decide +kernel]
      exact op 5 (inside (by decide) f5 h)
  have s7 : (if 13∣c then 1 else 7)∣(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T := by
    split_ifs with h
    · exact one_dvd _
    · rw [←show ordCompl[2](1+13)=7 by decide +kernel]
      exact op 13 (inside (by decide) f13 h)
  have cop : (if 5∣c then 1 else 3).Coprime (if 13∣c then 1 else 7) := by
    split_ifs <;> decide
  rw [←eq]
  exact Nat.mul_dvd_mul supply (cop.mul_dvd_of_dvd_of_dvd s3 s7)

end GeneralEvenSeed

namespace GeneralEvenSeed
open FixedCoreOddLayers UniqueFactorizationMonoid Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

/-- Count all odd remaining divisor indices after reserving the compulsory shifts. -/
theorem sixth_all_balance {t b c C : ℕ} {S : Finset ℕ} (ot : Odd t) (thr : 3∣t) (ob : Odd b)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀q∈S,¬q∣c)
    (gainS : (∏q∈S,(1+1/(q:ℚ)))<2)
    (bal : C*((2^(2*t))^b+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    let Y := (2^(2*t)+1)*C
    let Z := Y*((if 5∣c then 1 else 3)*(if 13∣c then 1 else 7))
    b.divisors.card-1 ≤ Ω (c/c.gcd Z) := by
  classical
  intro Y Z
  let I := b.divisors.erase 1
  have f65 : 65∣Y := (base65 ot thr).trans (dvd_mul_right _ _)
  have f5 := (by decide : 5∣65).trans f65
  have f13 := (by decide : 13∣65).trans f65
  have f5Z : 5∣Z := f5.trans (dvd_mul_right _ _)
  have cnt : I.card=b.divisors.card-1 := Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd b,ob.pos.ne'⟩)
  have f13Z : 13∣Z := f13.trans (dvd_mul_right _ _)
  have cap := shifted_credits (N:=2^(2*t)) (Z:=Z) (I:=I) ∅ ob hc hS outside bal
    (fun sub supply dc eq => reserve65 f5 f13 hS sub supply dc eq)
    (by rfl) (by
      intro d hd T hT available eq
      have db : d∣b := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have od := ob.of_dvd_nat db
      have gt : 1<d := by have := (Finset.mem_erase.mp hd).1;have := od.pos;omega
      have hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T := fun q hq => hS q (hT hq)
      have gainT := lt_of_le_of_lt
        (Finset.prod_le_prod_of_subset_of_one_le hT (fun q _ => (NinthRouting.gain_one_le q).trans' (by norm_num))
          (fun q _ _ => NinthRouting.gain_one_le q)) gainS
      have lo := sixth_abundant ot thr od gt hp gainT (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using eq)
      have hcap : (∏q∈T,ordCompl[2](q+1)) ∣ ∏q∈T,q := by
        simp only [Nat.add_comm _ 1]
        change (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T ∣ (fun S : Finset ℕ => ∏ q∈S,q) T
        rw [←eq]
        exact dvd_mul_left _ _
      exact (SixthScaleNoFiveThirteen.gap hp (fun h => available _ h f5Z)
        (fun h => available _ h f13Z) hcap lo gainT).elim)
  simpa only [cnt,Finset.filter_empty,Finset.card_empty,add_zero] using cap

/-- The sixth-scale bound for a unitary-perfect integer, including both forced shifts. -/
theorem sixth_all_at_perfect {n t b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ot : Odd t) (thr : 3∣t) (ob : Odd b) (height : n.factorization 2=2*t*b) :
    let c := (fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n
    let Y := (2^(2*t)+1)*(fun n : ℕ => ordCompl[2] n) ((fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) c)
    let Z := Y*((if 5∣c then 1 else 3)*(if 13∣c then 1 else 7))
    b.divisors.card-1 ≤ Ω (c/c.gcd Z) := by
  obtain ⟨hc,_,S,_,hp,hb,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd ((fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n) at hc
  change ∀ q∈S,q.Prime ∧ ¬q∣2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n at hp
  change (fun b : ℕ => ∏ q∈b.primeFactors,(1+q^b.factorization q)) (2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,(1+q)) S = 2*(2^n.factorization 2*(fun n : ℕ => ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p) n)*(fun S : Finset ℕ => ∏ q∈S,q) S at hb
  have ha : 0<n.factorization 2 := by rw [height];exact Nat.mul_pos (Nat.mul_pos (by decide) ot.pos) ob.pos
  obtain ⟨hS,hout,hB,hd⟩ := normalize ha hc hc.pos.ne' hp hb
  rw [height,pow_mul] at hd
  exact sixth_all_balance ot thr ob hc.pos.ne' hS hout hB hd

end GeneralEvenSeed


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2
open scoped ArithmeticFunction.Omega

/-- The even exponent classes outside six modulo twelve. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀p∈c.primeFactors,2≤c.factorization p) →
    {a : ℕ | let z := 2^a*c
             let U := ∏ q∈z.primeFactors,(1+q^z.factorization q)
             (Even a ∧ (c=3^7*139^2 → 4∣a)) ∧ a%12≠6 ∧ 5≤a ∧
               ∃ S : Finset ℕ,4≤S.card ∧ S⊆Finset.Icc 3 U ∧
                 (∀p∈S,p.Prime ∧ ¬p∣z) ∧ U*(∏p∈S,(1+p))=(2*z)*∏p∈S,p}.Finite

/-- At six modulo twelve every eligible factorization must satisfy the
full divisor bound after reserving the base and its forced shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀p∈c.primeFactors,2≤c.factorization p) →
    {a : ℕ | let z := 2^a*c
             let U := ∏q∈z.primeFactors,(1+q^z.factorization q)
             (Even a ∧ (c=3^7*139^2 → 4∣a)) ∧ a%12=6 ∧
               (∀t b : ℕ, Odd t → 3∣t → Odd b → a=2*t*b →
                 let Y := (2^(2*t)+1)*ordCompl[2](∏q∈c.primeFactors,(1+q^c.factorization q))
                 let Z := Y*((if 5∣c then 1 else 3)*(if 13∣c then 1 else 7))
                 b.divisors.card-1 ≤ Ω (c/c.gcd Z)) ∧ 5≤a ∧
               ∃ S : Finset ℕ,4≤S.card ∧ S⊆Finset.Icc 3 U ∧
                 (∀p∈S,p.Prime ∧ ¬p∣z) ∧ U*(∏p∈S,(1+p))=(2*z)*∏p∈S,p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9.H1 := by
  intro others sixth c oc powerful
  apply ((others c oc powerful).union (sixth c oc powerful)).subset
  rintro a ⟨prior,ha,full⟩
  by_cases cls : a%12=6
  · right
    refine ⟨prior,cls,?_,ha,full⟩
    intro t b ot thr ob e
    obtain ⟨S,_,_,hp,eq⟩ := full
    obtain ⟨hS,hout,hB,hd⟩ := FixedCoreOddLayers.normalize (by omega : 0<a) oc oc.pos.ne' hp eq
    rw [e,pow_mul] at hd
    exact GeneralEvenSeed.sixth_all_balance ot thr ob oc.pos.ne' hS hout hB hd
  · exact Or.inl ⟨prior,cls,ha,full⟩
end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2
