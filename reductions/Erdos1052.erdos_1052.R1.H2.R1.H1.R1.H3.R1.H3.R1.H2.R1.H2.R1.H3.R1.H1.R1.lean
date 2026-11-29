import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Two prime patterns in high cubic layers. Credit: @AlfredMelson #54264;
@CataP97 #52004 and @cbastean #47405 for the valuation viewpoint;
@adammcarter for inherited source-product helpers; @drdedge #49716
for related cubic-layer accounting against a varying core. Public
#19978.H1 research supplies the checked Mathlib LTE bridge. This reduction
separates two genuine high-layer prime patterns; it asserts no bound. -/

namespace Cubic54264Prelude
/- Source: OddPrimeValuation -/
/- Valuation transfer for an odd prime dividing `2^a + 1`.
The proof applies Mathlib's odd-prime LTE to the common exponent
`(2*a)*(p-1)` in two ways, and then cancels the prime-to-p factors.
-/

namespace OddPrimeValuation

/-- The fixed Fermat seed is divisible by every odd prime. -/
theorem dvd_fermat_seed {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p ∣ 2^(p-1)-1 := by
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp
    (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr hp2)))

/-- The Fermat seed has positive p-adic valuation. -/
theorem fermat_seed_factorization_pos {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    0 < (2^(p-1)-1).factorization p := by
  have hpow : 1 < (2:ℕ)^(p-1) :=
    Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num)
  exact hp.factorization_pos_of_dvd (by omega) (dvd_fermat_seed hp hodd)

theorem odd_prime_pow_add_one_factorization {p a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a) (hd : p ∣ 2^a+1) :
    (2^a+1).factorization p =
      (2^(p-1)-1).factorization p + a.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hpbase (b : ℕ) : ¬p ∣ 2^b := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpow : 1 < 2^a := Nat.one_lt_pow ha.ne' (by norm_num)
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have h2a : 0 < 2*a := by omega
  have hdouble : 2^(2*a)-1 = (2^a-1)*(2^a+1) := by
    rw [Nat.mul_comm 2 a, pow_mul]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^a),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ (2^a)^2)]
  have hnotminus : ¬p ∣ 2^a-1 := by
    intro hm
    have hsub := Nat.dvd_sub hd hm
    have heq : (2^a+1)-(2^a-1) = 2 := by omega
    exact hp2 (heq ▸ hsub)
  have hdouble_dvd : p ∣ 2^(2*a)-1 := by
    rw [hdouble]
    exact dvd_mul_of_dvd_right hd _
  have hfermat := dvd_fermat_seed hp hodd
  have hpm_not : ¬p ∣ p-1 := by
    intro h
    have := Nat.le_of_dvd hpm h
    omega
  have hfirst := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow h2a.ne' (by norm_num) : 1 < 2^(2*a))
    hdouble_dvd (hpbase (2*a)) hpm.ne'
  have hsecond := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow hpm.ne' (by norm_num) : 1 < 2^(p-1))
    hfermat (hpbase (p-1)) h2a.ne'
  have hsame : (2^(2*a))^(p-1) = (2^(p-1))^(2*a) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2*a)]
  have hvalbase : padicValNat p (2^(2*a)-1) = padicValNat p (2^a+1) := by
    rw [hdouble, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnotminus, zero_add]
  have hvalexp : padicValNat p (2*a) = padicValNat p a := by
    rw [padicValNat.mul (by norm_num) ha.ne', padicValNat.eq_zero_of_not_dvd hp2,
      zero_add]
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hpm_not, add_zero] at hfirst hsecond
  rw [hsame, hvalbase] at hfirst
  rw [hvalexp] at hsecond
  simpa only [Nat.factorization_def _ hp] using hfirst.symm.trans hsecond


end OddPrimeValuation

/- Source: CubicLayer -/
/- The cubic layers in the 16-based tower are pairwise separated from the preceding seed. -/
namespace RepeatedSeventeenTower

theorem base_as_sixteen (j : ℕ) : (fun j : ℕ => (2^(4*3^j) : ℕ)) j = 16^(3^j) := by
  change 2^(4*3^j) = 16^(3^j)
  rw [pow_mul]
  norm_num

theorem base_mod_three (j : ℕ) : (fun j : ℕ => (2^(4*3^j) : ℕ)) j ≡ 1 [MOD 3] := by
  rw [base_as_sixteen]
  simpa only [one_pow] using (show 16 ≡ 1 [MOD 3] from by decide).pow (3^j)

theorem next_base (j : ℕ) : (fun j : ℕ => (2^(4*3^j) : ℕ)) (j+1) = ((fun j : ℕ => (2^(4*3^j) : ℕ)) j)^3 := by
  rw [base_as_sixteen,base_as_sixteen,pow_succ,pow_mul]

/-- Multiplying the preceding seed by this (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) gives the entire next seed. -/
theorem layer_product (j : ℕ) : ((fun j : ℕ => (2^(4*3^j) : ℕ)) j+1)*(fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j = (fun j : ℕ => (2^(4*3^j) : ℕ)) (j+1)+1 := by
  have pos : 0 < (fun j : ℕ => (2^(4*3^j) : ℕ)) j := by change 0 < 2^(4*3^j); positivity
  have le : (fun j : ℕ => (2^(4*3^j) : ℕ)) j ≤ ((fun j : ℕ => (2^(4*3^j) : ℕ)) j)^2 := by nlinarith
  rw [next_base]
  nlinarith [Nat.sub_add_cancel le]

theorem layer_pos (j : ℕ) : 0 < (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j := Nat.succ_pos _

/-- Primes of a (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) do not belong to the preceding seed. A common prime
would have to divide three, whereas the preceding seed is two modulo three. -/
theorem layer_coprime (j : ℕ) : ((fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j).Coprime ((fun j : ℕ => (2^(4*3^j) : ℕ)) j+1) := by
  apply Nat.coprime_of_dvd
  intro p pr dl db
  have pos : 0 < (fun j : ℕ => (2^(4*3^j) : ℕ)) j := by change 0 < 2^(4*3^j); positivity
  have le : (fun j : ℕ => (2^(4*3^j) : ℕ)) j ≤ ((fun j : ℕ => (2^(4*3^j) : ℕ)) j)^2 := by nlinarith
  have X : (2 : ZMod p)^(4*3^j) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr db
    push_cast at h
    linear_combination h
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dl
  change (((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ) : ZMod p) = 0 at h
  push_cast [Nat.cast_sub le] at h
  rw [X] at h
  have dp : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by push_cast; linear_combination h)
  have p3 := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp dp
  subst p
  have mod := base_mod_three j
  change (fun j : ℕ => (2^(4*3^j) : ℕ)) j % 3 = 1 at mod
  omega

end RepeatedSeventeenTower

/- Source: CubicLayerPrimes.layer_prime_data -/
/- Prime divisors of a cubic (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) have simultaneous dyadic and triadic
congruences. The order and quadratic-residue arguments use @AlfredMelson's
public helpers in #54264. -/
namespace RepeatedSeventeenTower
open Finset

theorem layer_prime_data {j p : ℕ} (pr : p.Prime) (dl : p ∣ (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j) :
    p ∣ (fun j : ℕ => (2^(4*3^j) : ℕ)) (j+1)+1 ∧ ¬p ∣ (fun j : ℕ => (2^(4*3^j) : ℕ)) j+1 ∧ p ≠ 2 ∧ 16 * 3^(j+1) ∣ p-1 := by
  have next : p ∣ (fun j : ℕ => (2^(4*3^j) : ℕ)) (j+1)+1 := by
    rw [←layer_product]
    exact dvd_mul_of_dvd_right dl _
  have old : ¬p ∣ (fun j : ℕ => (2^(4*3^j) : ℕ)) j+1 := pr.coprime_iff_not_dvd.mp ((layer_coprime j).of_dvd_left dl)
  have odd : Odd ((fun j : ℕ => (2^(4*3^j) : ℕ)) (j+1)+1) := by
    have exponent : 4*3^(j+1) ≠ 0 := by positivity
    obtain ⟨t,ht⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero exponent
    change Odd (2^(4*3^(j+1))+1)
    exact Nat.odd_iff.mpr (by omega)
  have ne : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat next
  have p3 : 3^(j+1) ∣ p-1 := by
    rw [base_as_sixteen] at next old
    exact CommonBinaryPrime.order_certificate (by decide : Nat.Prime 3) (by decide) pr next old
  have p2 : 16 ∣ p-1 :=
    NinthGrowth.extra_two (k:=2) pr ne (by decide) (dvd_mul_right 4 _) next
  have cop : Nat.Coprime 16 (3^(j+1)) := (show Nat.Coprime 16 3 by decide).pow_right _
  exact ⟨next,old,ne,cop.mul_dvd_of_dvd_of_dvd p2 p3⟩


end RepeatedSeventeenTower

/- Source: DepthTotient.tower_dvd_source -/
namespace RepeatedSeventeenTower
theorem tower_dvd_source {a k : ℕ} (ha : a%8=4) (d : 3^k ∣ a) :
    (fun j : ℕ => (2^(4*3^j) : ℕ)) k+1 ∣ 2^a+1 := by
  apply BinaryPairCutoff.odd_lift ha
  have qa : a = (a/4)*4 := by omega
  have co : Nat.Coprime (3^k) 4 := (show Nat.Coprime 3 4 by decide).pow_left k
  exact co.dvd_of_dvd_mul_right (qa ▸ d)


end RepeatedSeventeenTower

/- Source: CubicCongruence -/
/- Exact normalized residue for the cubic shell in the #54264 three-power
branch. The polynomial recurrence gives a positive coefficient congruent to2
modulo3; it does not assert a cutoff on any physical prime. -/
namespace CubicShell

/-- The (fun j : ℕ => (2^(4*3^j) : ℕ)) has leading three-adic coefficient2 at depth j+1. -/
theorem base_normal_form (j : ℕ) :
    ∃ u : ℕ, 2^(4*3^j) = 1+3^(j+1)*(3*u+2) := by
  have h (j : ℕ) : ∃ u : ℕ, 16^(3^j) = 1+3^(j+1)*(3*u+2) := by
    induction j with
    | zero => exact ⟨1,by norm_num⟩
    | succ j ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u+3^j*(3*u+2)^2+(3^j)^2*(3*u+2)^3,?_⟩
      rw [pow_succ (3:ℕ) j,pow_mul,hu]
      simp only [pow_succ]
      ring
  simpa only [pow_mul,show (2:ℕ)^4=16 from rfl] using h j

/-- The shell minus one has the same leading coefficient2. -/
theorem shell_normal_form (j : ℕ) :
    ∃ u : ℕ, (2^(4*3^j))^2-2^(4*3^j)+1-1 = 3^(j+1)*(3*u+2) := by
  obtain ⟨u,hu⟩ := base_normal_form j
  refine ⟨u+3^j*(3*u+2)^2,?_⟩
  rw [hu]
  simp only [Nat.add_sub_cancel]
  have he : (1+3^(j+1)*(3*u+2))^2 =
      (1+3^(j+1)*(3*u+2))+3^(j+1)*(3*(u+3^j*(3*u+2)^2)+2) := by
    simp only [pow_succ]
    ring
  rw [he,Nat.add_sub_cancel_left]

/-- After dividing by the exact three-power, the remainder is2 modulo3. -/
theorem shell_normalized_mod_three (j : ℕ) :
    (((2^(4*3^j))^2-2^(4*3^j)+1-1)/3^(j+1))%3 = 2 := by
  obtain ⟨u,hu⟩ := shell_normal_form j
  rw [hu,Nat.mul_div_right _ (pow_pos (by decide : 0 < (3:ℕ)) _)]
  omega

end CubicShell

/- Source: SquarefreeResidueAlternative -/
/- A normalized residue-two squarefree product requires either one
residue-two quotient or two distinct residue-one quotients. The modulus
must be divisible by3 so all cross terms vanish at the next three-adic
level. This is an arithmetic conditional, not a physical cutoff. -/
namespace CubicShell
open Finset
open scoped Classical

/-- Cross terms in a product of `1+m*q` contribute multiples of3 after division by m. -/
theorem product_normal_form (S : Finset ℕ) (q : ℕ → ℕ) {m : ℕ} (hm : 3 ∣ m) :
    ∃ u : ℕ, (∏ p ∈ S, (1+m*q p)) = 1+m*((∑ p ∈ S, q p)+3*u) := by
  obtain ⟨r,rfl⟩ := hm
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+r*q p*((∑ p ∈ S,q p)+3*u),?_⟩
    rw [prod_insert hp,sum_insert hp,hu]
    ring

/-- Normalized residue of the product is the sum of normalized factor residues. -/
theorem product_normalized_residue (S : Finset ℕ) (q : ℕ → ℕ) {m : ℕ}
    (hmpos : 0 < m) (hm : 3 ∣ m) :
    (((∏ p ∈ S, (1+m*q p))-1)/m)%3 = (∑ p ∈ S,q p)%3 := by
  obtain ⟨u,hu⟩ := product_normal_form S q hm
  rw [hu,Nat.add_sub_cancel_left,Nat.mul_div_right _ hmpos]
  omega

/-- A sum congruent to2 needs a residue2 summand or two distinct residue1 summands. -/
theorem sum_residue_two_alternative (S : Finset ℕ) (q : ℕ → ℕ)
    (hres : (∑ p ∈ S,q p)%3=2) :
    (∃ p ∈ S,q p%3=2) ∨
      ∃ p ∈ S, ∃ r ∈ S,p ≠ r ∧ q p%3=1 ∧ q r%3=1 := by
  by_cases htwo : ∃ p ∈ S,q p%3=2
  · exact Or.inl htwo
  right
  have hsmall (p : ℕ) (hp : p ∈ S) : q p%3 ≤ 1 := by
    have hn : q p%3 ≠ 2 := fun h => htwo ⟨p,hp,h⟩
    omega
  have hsum : 2 ≤ ∑ p ∈ S,q p%3 := by
    have he := sum_nat_mod S 3 q
    omega
  obtain ⟨p,hp,hpos⟩ := sum_pos_iff.mp (by omega : 0 < ∑ p ∈ S,q p%3)
  have hpone : q p%3=1 := by have := hsmall p hp; omega
  by_cases hother : ∃ r ∈ S,r ≠ p ∧ q r%3=1
  · obtain ⟨r,hr,hne,hrone⟩ := hother
    exact ⟨p,hp,r,hr,hne.symm,hpone,hrone⟩
  have heq : (∑ r ∈ S,q r%3) = q p%3 := by
    apply sum_eq_single_of_mem p hp
    intro r hr hne
    have hn : q r%3 ≠ 1 := fun h => hother ⟨r,hr,hne,h⟩
    have := hsmall r hr
    omega
  omega

/-- Squarefree factorization turns the preceding finite-product statement into
an alternative among distinct prime divisors of the actual integer L. -/
theorem squarefree_shell_alternative {L m : ℕ}
    (hL : 0 < L) (hsq : Squarefree L) (hmpos : 0 < m) (hm : 3 ∣ m)
    (hlower : ∀ p : ℕ,p.Prime → p ∣ L → m ∣ p-1)
    (hres : ((L-1)/m)%3=2) :
    (∃ p : ℕ,p.Prime ∧ p ∣ L ∧ ((p-1)/m)%3=2) ∨
    ∃ p r : ℕ,p.Prime ∧ r.Prime ∧ p ∣ L ∧ r ∣ L ∧ p ≠ r ∧
      ((p-1)/m)%3=1 ∧ ((r-1)/m)%3=1 := by
  have hmem (p : ℕ) : p ∈ L.primeFactors ↔ p.Prime ∧ p ∣ L := by
    constructor
    · intro hp
      exact ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩
    · intro hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1,hp.2,hL.ne'⟩
  have hpform (p : ℕ) (hp : p ∈ L.primeFactors) : p = 1+m*((p-1)/m) := by
    obtain ⟨pr,hd⟩ := (hmem p).mp hp
    have he := Nat.mul_div_cancel' (hlower p pr hd)
    have := pr.one_lt
    omega
  have hprod : L = ∏ p ∈ L.primeFactors, (1+m*((p-1)/m)) := calc
    L = ∏ p ∈ L.primeFactors,p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ = _ := prod_congr rfl hpform
  have he := product_normalized_residue L.primeFactors (fun p => (p-1)/m) hmpos hm
  rw [← hprod] at he
  have hsum : (∑ p ∈ L.primeFactors,(p-1)/m)%3=2 := he.symm.trans hres
  rcases sum_residue_two_alternative L.primeFactors (fun p => (p-1)/m) hsum with h | h
  · obtain ⟨p,hp,hr⟩ := h
    exact Or.inl ⟨p,((hmem p).mp hp).1,((hmem p).mp hp).2,hr⟩
  · obtain ⟨p,hp,r,hr,hne,hp1,hr1⟩ := h
    exact Or.inr ⟨p,r,((hmem p).mp hp).1,((hmem r).mp hr).1,
      ((hmem p).mp hp).2,((hmem r).mp hr).2,hne,hp1,hr1⟩

end CubicShell

/- Source: HighSeedPrime -/
/-
Physical high binary-seed primes for the #54264 branch.

The source-product and two-source square argument are inherited from
@adammcarter's canonical three-ledger reduction.  The cutoff application follows
@AlfredMelson's `BinaryPairCutoff.pair_bound` in #54264.  The exponent/Fermat-seed
conclusion uses the separate Mathlib-LTE module `OddPrimeValuation`.
Only positivity of the binary exponent is needed; the final wrapper specializes
the actual branch condition `a % 8 = 4`.
-/

namespace BinaryHighPrime

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src two_src le_fact_of_sq)

/-- A binary-seed prime above the repeated-seed cutoff has valuation one in both
the source and the unitary perfect number.  It has no other component source. -/
theorem high_seed_prime {n a B p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : a = padicValNat 2 n)
    (ha0 : 0 < a)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (cap : ∀ q ∈ S, q ∣ 2 ^ a + 1 → q ≤ B)
    (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hlarge : B < p) :
    n.factorization p = 1 ∧ (2 ^ a + 1).factorization p = 1 ∧
      ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧
      (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ¬ p ∣ ∏ z ∈ n.primeFactors.erase 2, (1 + z ^ n.factorization z) := by
  have hna : n.factorization 2 = a := (fact2_eq n).trans ha.symm
  have h2 : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0.ne'
    have h := Nat.dvd_sub hd hpow
    norm_num at h
  have hsrc : p ∣ 1 + 2 ^ n.factorization 2 := by simpa [hna, add_comm] using hd
  have hpn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2)
    (dvd_two_mul_of_src hn h2 hsrc)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hnotS : p ∉ S := fun h => (not_le_of_gt hlarge) (cap p h hd)
  have hnval : n.factorization p = 1 := by
    have hlo := fact_pos hmem
    have hhi : ¬ 2 ≤ n.factorization p := by
      intro h
      exact hnotS ((hS p).mpr ⟨hp, hp2,
        (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have hseedval : (2 ^ a + 1).factorization p = 1 := by
    have hlo := (hp.dvd_iff_one_le_factorization (by positivity : 2 ^ a + 1 ≠ 0)).mp hd
    have hhi : ¬ 2 ≤ (2 ^ a + 1).factorization p := by
      intro h
      have hsquare : p * p ∣ 1 + 2 ^ n.factorization 2 := by
        simpa [hna, sq, add_comm] using
          (hp.pow_dvd_iff_le_factorization (by positivity : 2 ^ a + 1 ≠ 0)).mpr h
      have hbad := le_fact_of_sq hn.2.ne' hp hp2 (dvd_two_mul_of_src hn h2 hsquare)
      omega
    omega
  have hlt := OddPrimeValuation.odd_prime_pow_add_one_factorization hp hp2 ha0 hd
  have hfermat := OddPrimeValuation.fermat_seed_factorization_pos hp hp2
  have hnotexp : ¬ p ∣ a := by
    intro h
    have := (hp.dvd_iff_one_le_factorization ha0.ne').mp h
    omega
  have hnotWieferich : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    intro h
    have hpos : 0 < 2 ^ (p - 1) - 1 := by
      have := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num : 1 < (2 : ℕ))
      omega
    have := (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    omega
  have hother : ∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z := by
    intro z hz hfeed
    obtain ⟨hz2, hzn⟩ := Finset.mem_erase.mp hz
    have hbad := le_fact_of_sq hn.2.ne' hp hp2
      (two_src hn h2 hzn hz2.symm hsrc hfeed)
    omega
  refine ⟨hnval, hseedval, hnotexp, hnotWieferich, hother, ?_⟩
  intro hprod
  obtain ⟨z, hz, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
  exact hother z hz hd

/-- The high-prime package in the literal congruence branch of #54264.H1. -/
theorem high_seed_prime_of_mod_eight {n a B p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : a = padicValNat 2 n)
    (ha8 : a % 8 = 4)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (cap : ∀ q ∈ S, q ∣ 2 ^ a + 1 → q ≤ B)
    (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hlarge : B < p) :
    n.factorization p = 1 ∧ (2 ^ a + 1).factorization p = 1 ∧
      ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧
      (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ¬ p ∣ ∏ z ∈ n.primeFactors.erase 2, (1 + z ^ n.factorization z) :=
  high_seed_prime hn ha (by omega) hS cap hp hd hlarge

end BinaryHighPrime

/- Source: PhysicalLayer -/
/- The cutoff forces every prime of a sufficiently high cubic (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) to occur
simply in both the source and the actual unitary perfect number. Its precise
ternary residue gives an alternative between two different prime patterns. -/
namespace RepeatedSeventeenTower
open Finset

theorem high_prime_data {n a B j p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^(j+1) ∣ a) (high : B ≤ 16*3^(j+1)) (pr : p.Prime) (dl : p ∣ (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j) :
    (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j (((p-1)/3^(j+1))%3) p := by
  obtain ⟨next,_,_,order⟩ := layer_prime_data pr dl
  have le : 16*3^(j+1) ≤ p-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) order
  have big : B < p := by omega
  obtain ⟨one,seed,nonindex,nw,_,_⟩ := BinaryHighPrime.high_seed_prime_of_mod_eight
    hn eq ha hs cap pr (next.trans (tower_dvd_source ha idx)) big
  exact ⟨pr,dl,big,order,rfl,one,seed,nonindex,nw⟩

theorem high_squarefree {n a B j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^(j+1) ∣ a) (high : B ≤ 16*3^(j+1)) : Squarefree ((fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j) := by
  have dv : (fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j ∣ 2^a+1 := by
    apply dvd_trans _ (tower_dvd_source ha idx)
    rw [←layer_product]
    exact dvd_mul_left _ _
  have le := (Nat.factorization_le_iff_dvd (layer_pos j).ne' (Nat.succ_ne_zero _)).mpr dv
  apply (Nat.squarefree_iff_factorization_le_one (layer_pos j).ne').mpr
  intro p
  by_cases h : p ∈ ((fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j).primeFactors
  · have data := high_prime_data hn eq ha hs cap idx high
      (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
    have one := data.2.2.2.2.2.2.1
    exact (le p).trans one.le
  · have zero : ((fun j : ℕ => ((2^(4*3^j))^2-2^(4*3^j)+1 : ℕ)) j).factorization p = 0 := Finsupp.notMem_support_iff.mp h
    omega

/-- Above B exactly one of the two alternatives is needed. Values of the
normalized residue are taken modulo three. -/
theorem physical_alternative {n a B j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^(j+1) ∣ a) (high : B ≤ 16*3^(j+1)) :
    (∃ p, (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j 2 p) ∨
    ((¬∃ p, (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j 2 p) ∧
      ∃ p r, p ≠ r ∧ (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j 1 p ∧ (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j 1 r) := by
  by_cases existsTwo : ∃ p, (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j 2 p
  · exact Or.inl existsTwo
  refine Or.inr ⟨existsTwo,?_⟩
  have alt := CubicShell.squarefree_shell_alternative (layer_pos j) (high_squarefree hn eq ha hs cap idx high)
    (pow_pos (by decide : 0 < (3:ℕ)) (j+1)) (dvd_pow_self 3 (Nat.succ_ne_zero j))
    (fun p pr dl => (dvd_mul_left (3^(j+1)) 16).trans (layer_prime_data pr dl).2.2.2)
    (CubicShell.shell_normalized_mod_three j)
  rcases alt with ⟨p,pr,d,v⟩ | ⟨p,r,pr,rr,d,e,ne,v,u⟩
  · exact (existsTwo ⟨p,(by simpa only [v] using high_prime_data hn eq ha hs cap idx high pr d)⟩).elim
  · exact ⟨p,r,ne,(by simpa only [v] using high_prime_data hn eq ha hs cap idx high pr d),
      (by simpa only [u] using high_prime_data hn eq ha hs cap idx high rr e)⟩

end RepeatedSeventeenTower

end Cubic54264Prelude

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ j : ℕ, 3^(j+1) ∣ a → B≤16*3^(j+1) →
    (∃ p, (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j 2 p) → 3^(j+1)≤M

def H2 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ j : ℕ, 3^(j+1) ∣ a → B≤16*3^(j+1) →
    let P := (fun n a B j c p : ℕ => p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧ B<p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧ n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1) n a B j
    (¬∃ p, P 2 p) → (∃ p r,p≠r ∧ P 1 p ∧ P 1 r) → 3^(j+1)≤M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro hOne hPair B
  obtain ⟨M₁,hOne⟩ := hOne B
  obtain ⟨M₂,hPair⟩ := hPair B
  refine ⟨max B (max M₁ M₂),?_⟩
  intro n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs k hk idx
  cases k with
  | zero => omega
  | succ j =>
    by_cases high : B≤16*3^(j+1)
    · rcases Cubic54264Prelude.RepeatedSeventeenTower.physical_alternative
        hn eq ha hs cap idx high with h | ⟨hno,hpair⟩
      · have := hOne n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs j idx high h
        omega
      · have := hPair n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs j idx high hno hpair
        omega
    · have low : 3^(j+1)≤B := by omega
      exact low.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
