import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Three prime-depth patterns in high residue-one layers. Credits:
@AlfredMelson #54264 supplies the prime-power framework and order helpers;
@CataP97 #52004 and @cbastean #47405 supply the valuation viewpoint;
@adammcarter supplies inherited source-product helpers; @drdedge #49716
has related cubic-layer accounting. Public #19978.H1 research supplies
the checked Mathlib LTE bridge. This reduction isolates three disjoint
ordinary/Wieferich depth cases; none of their uniform bounds is asserted. -/
namespace Residue54264Prelude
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

/-- A square divisor comes either from the exponent or from the fixed Fermat seed. -/
theorem square_dvd_pow_add_one_iff {p a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a) (hd : p ∣ 2^a+1) :
    p^2 ∣ 2^a+1 ↔ p ∣ a ∨ p^2 ∣ 2^(p-1)-1 := by
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hseed : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow hpm.ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hseedpos := fermat_seed_factorization_pos hp hodd
  rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a)),
    hp.dvd_iff_one_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hseed,
    odd_prime_pow_add_one_factorization hp hodd ha hd]
  omega

end OddPrimeValuation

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

/- Source: PrimitiveOrder -/
/- Prime-power cyclotomic layers of base 16. The shell congruence, order
certificate, and strengthened dyadic divisibility are reused from @AlfredMelson's
canonical #54264. Frobenius excludes the old denominator at every prime other
than 17; hence every prime divisor of the layer is primitive at this depth. -/
namespace PrimitiveOrder54264

/-- Frobenius makes the old denominator congruent to 17 modulo p. -/
theorem index_not_dvd_old {p : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (j : ℕ) :
    ¬p ∣ 16^(p^j)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have h := (ZMod.natCast_eq_zero_iff (16^(p^j)+1) p).mpr hd
  push_cast at h
  rw [ZMod.pow_card_pow] at h
  have h17 : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp (by norm_num at h ⊢; exact h)
  exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17)

/-- All layer primes are new, with the full prime-power and dyadic order bound. -/
theorem prime_layer_order {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (hr : r.Prime)
    (hd : r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1)) :
    16*p^(j+1) ∣ r-1 ∧ ¬r ∣ 16^(p^j)+1 := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  obtain ⟨Q,hQ,rule⟩ := CommonBinaryPrime.shell (x:=16^(p^j)) ho
  have hfull : 16^(p^(j+1))+1=(16^(p^j)+1)*Q := by
    simpa only [pow_succ, pow_mul] using hQ
  have heq : (16^(p^(j+1))+1)/(16^(p^j)+1)=Q := by
    rw [hfull]
    simp
  have hrQ : r ∣ Q := heq ▸ hd
  have hnew : ¬r ∣ 16^(p^j)+1 := by
    intro hold
    have hpr : r ∣ p := Nat.dvd_of_mod_eq_zero
      ((rule r hold).symm.trans (Nat.mod_eq_zero_of_dvd hrQ))
    have he : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hpr
    exact index_not_dvd_old hp hp17 j (he ▸ hold)
  have hrfull : r ∣ 16^(p^(j+1))+1 := by
    rw [hfull]
    exact dvd_mul_of_dvd_right hrQ _
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    have hn : p^(j+1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpow : 2 ∣ 16^(p^(j+1)) := dvd_pow (by decide) hn
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hpow).mp hrfull)
  have hord := CommonBinaryPrime.order_certificate hp ho hr hrfull hnew
  have hbinary : r ∣ 2^(4*p^(j+1))+1 := by
    simpa only [pow_mul, show (2:ℕ)^4=16 by decide] using hrfull
  have hdyadic : 16 ∣ r-1 := by
    exact NinthGrowth.extra_two (k:=2) hr hr2 (by omega)
      (by exact dvd_mul_right 4 (p^(j+1))) hbinary
  have hcop : Nat.Coprime 16 (p^(j+1)) := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
    exact h2p.pow_left 4 |>.pow_right (j+1)
  exact ⟨hcop.mul_dvd_of_dvd_of_dvd hdyadic hord,hnew⟩

/-- The residue-one hypothesis excludes both exceptional index primes. -/
theorem residue_one_prime_layer_order {p r : ℕ} (hp : p.Prime) (h3 : p%3=1)
    (j : ℕ) (hr : r.Prime)
    (hd : r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1)) :
    16*p^(j+1) ∣ r-1 ∧ ¬r ∣ 16^(p^j)+1 :=
  prime_layer_order hp (by omega) (by omega) j hr hd

end PrimitiveOrder54264

/- Source: ResidueOnePhysical -/
/- Physical consequences for residue-one prime-power layers in #54264.H2.
The primitive order comes from the canonical @AlfredMelson helpers. The actual
source valuation and exclusivity use BinaryHighPrime, based on @adammcarter's
source-product argument and the #52004/#47405 valuation research. A terminal
residue-two bound excludes those prime divisors above the cutoff. -/
namespace ResidueOnePhysical
open scoped BigOperators

/-- Exact multiplication for the natural quotient defining a layer. -/
theorem layer_product {p : ℕ} (ho : Odd p) (j : ℕ) :
    ((16:ℕ)^(p^j)+1)*((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)) = ((16:ℕ)^(p^j))^p+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow ((16:ℕ)^(p^j)) 1

theorem layer_pos {p : ℕ} (ho : Odd p) (j : ℕ) :
    0 < (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := layer_product ho j
  rw [hz, mul_zero] at h
  exact (Nat.succ_ne_zero _) h.symm

/-- Coprimality removes the dyadic factor before the canonical odd lift. -/
theorem layer_dvd_source {a p j : ℕ} (ha : a%8=4) (hp : p.Prime)
    (h3 : p%3=1) (idx : p^(j+1) ∣ a) :
    (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) ∣ 2^a+1 := by
  have hp2 : p ≠ 2 := by omega
  have ho : Odd p := hp.odd_of_ne_two hp2
  have h4 : 4 ∣ a := by omega
  have hcop : Nat.Coprime (p^(j+1)) 4 := by
    have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact h2.pow_left (j+1) |>.pow_right 2
  have hi : p^(j+1) ∣ a/4 := (Nat.dvd_div_iff_mul_dvd h4).mpr
    (by simpa only [Nat.mul_comm] using hcop.mul_dvd_of_dvd_of_dvd idx h4)
  have hnext : (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) ∣ 2^(4*p^(j+1))+1 := by
    have hd : (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) ∣ ((16:ℕ)^(p^j))^p+1 :=
      (dvd_mul_left _ ((16:ℕ)^(p^j)+1)).trans (layer_product ho j).dvd
    simpa only [pow_mul, show (2:ℕ)^4=16 by decide, pow_succ] using hd
  exact hnext.trans (BinaryPairCutoff.odd_lift ha hi)

/-- Above the cutoff every layer prime is simple, primitive, and has no other
component source; its order gains the terminal residue-one factor of three. -/
theorem high_prime_data {n a B p j r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (haeq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (cap : ∀ t∈S, t ∣ 2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t ∣ 2^a+1 → t≤B)
    (hp : p.Prime) (h3 : p%3=1) (idx : p^(j+1) ∣ a)
    (high : B ≤ 16*p^(j+1)) (hr : r.Prime)
    (dl : r ∣ (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)) :
    B<r ∧ 48*p^(j+1) ∣ r-1 ∧ ¬r ∣ (16:ℕ)^(p^j)+1 ∧ r%12=1 ∧
      n.factorization r=1 ∧ (2^a+1).factorization r=1 ∧
      ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r=1 ∧
      ¬r ∣ a ∧ ¬r^2 ∣ 2^(r-1)-1 ∧
      (∀ z∈n.primeFactors.erase 2, ¬r ∣ 1+z^n.factorization z) ∧
      ¬r ∣ ∏ z∈n.primeFactors.erase 2, (1+z^n.factorization z) := by
  have dl' : r ∣ ((16:ℕ)^(p^(j+1))+1)/((16:ℕ)^(p^j)+1) := by
    simpa only [pow_succ, pow_mul] using dl
  obtain ⟨ord,old⟩ := PrimitiveOrder54264.residue_one_prime_layer_order hp h3 j hr dl'
  have lo := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) ord
  have big : B<r := lt_of_le_of_lt (high.trans lo) (Nat.sub_lt hr.pos (by decide))
  have ls := layer_dvd_source ha hp h3 idx
  have src : r ∣ 2^a+1 := dl.trans ls
  obtain ⟨nv,sv,ni,nw,other,prod⟩ := BinaryHighPrime.high_seed_prime_of_mod_eight
    hn haeq ha hs cap hr src big
  have d16 : 16 ∣ r-1 := (dvd_mul_right 16 _).trans ord
  have r3 : r%3=1 := by
    have nz : r%3 ≠ 0 := by
      intro hz
      have eq : 3=r := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
        (Nat.dvd_of_mod_eq_zero hz)
      omega
    have nt : r%3 ≠ 2 := fun h => (not_le_of_gt big) (term r hr h src)
    omega
  have c3 : Nat.Coprime 3 (16*p^(j+1)) := by
    have hcp : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    exact (by decide : Nat.Coprime 3 16).mul_right (hcp.pow_right _)
  have ord48 : 48*p^(j+1) ∣ r-1 := by
    convert c3.mul_dvd_of_dvd_of_dvd (by omega : 3 ∣ r-1) ord using 1
    ring
  have r12 : r%12=1 := by
    have : (r-1)%16=0 := Nat.mod_eq_zero_of_dvd d16
    omega
  have lpos := layer_pos (hp.odd_of_ne_two (by omega : p≠2)) j
  have lv : ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r=1 := by
    have lower := (hr.dvd_iff_one_le_factorization lpos.ne').mp dl
    have upper := (Nat.factorization_le_iff_dvd lpos.ne' (Nat.succ_ne_zero _)).mpr ls r
    change ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r ≤ (2^a+1).factorization r at upper
    exact le_antisymm (upper.trans sv.le) lower
  exact ⟨big,ord48,old,r12,nv,sv,lv,ni,nw,other,prod⟩

/-- All prime multiplicities in a high layer are at most one. -/
theorem high_squarefree {n a B p j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (haeq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (cap : ∀ t∈S, t ∣ 2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t ∣ 2^a+1 → t≤B)
    (hp : p.Prime) (h3 : p%3=1) (idx : p^(j+1) ∣ a)
    (high : B ≤ 16*p^(j+1)) :
    Squarefree ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)) := by
  have lpos := layer_pos (hp.odd_of_ne_two (by omega : p≠2)) j
  apply (Nat.squarefree_iff_factorization_le_one lpos.ne').mpr
  intro r
  by_cases hm : r ∈ ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).primeFactors
  · obtain ⟨_,_,_,_,_,_,lv,_⟩ := high_prime_data hn haeq ha hs cap term hp h3 idx high
      (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)
    exact lv.le
  · have hz : ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r=0 :=
      Finsupp.notMem_support_iff.mp hm
    omega

end ResidueOnePhysical

/- Source: PrimeLayerValuation -/
/- Exact valuation of a 16-based prime-power layer minus one.
This generalizes the cubic-shell calculation in the #54264 context. The exact
odd-prime LTE API and Fermat seed divisibility are reused from OddPrimeValuation;
the Frobenius denominator observation was independently checked by qa_a402459.
No unitary-perfect-number hypothesis or uniform cutoff is asserted. -/
namespace PrimeLayerValuation

/-- Frobenius reduces the denominator to17 modulo the tower prime. -/
theorem denominator_not_dvd {p : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (j : ℕ) :
    ¬p ∣ 16^(p^j)+1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have hm := (ZMod.natCast_eq_zero_iff (16^(p^j)+1) p).mpr hd
  push_cast at hm
  rw [ZMod.pow_card_pow] at hm
  have h17d : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp (by norm_num at hm ⊢; exact hm)
  exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h17d)

/-- Exact natural-number identity behind the valuation calculation. -/
theorem layer_sub_one_identity {X p : ℕ} (hX : 1 < X) (hp : Odd p) (hp1 : 1 < p) :
    (X+1)*((X^p+1)/(X+1)-1) = X*(X^(p-1)-1) := by
  have hd : X+1 ∣ X^p+1 := by simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow X 1
  have hmul : (X+1)*((X^p+1)/(X+1)) = X^p+1 := Nat.mul_div_cancel' hd
  have hpow : X^p = X*X^(p-1) := by
    rw [←pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have he : 1 < X^(p-1) := Nat.one_lt_pow (by omega) hX
  have hlarge : X+1 ≤ X^p+1 := by rw [hpow]; nlinarith
  have hL : 1 ≤ (X^p+1)/(X+1) := Nat.div_pos hlarge (by omega)
  nlinarith [Nat.sub_add_cancel hL, Nat.sub_add_cancel (by omega : 1 ≤ X^(p-1))]

/-- The exact layer-minus-one valuation, including possible Wieferich excess
in the fixed Fermat seed. -/
theorem layer_sub_one_factorization {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (j : ℕ) :
    (((16^(p^j))^p+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j := by
  have : Fact p.Prime := ⟨hp⟩
  let X : ℕ := 16^(p^j)
  have hpodd := hp.odd_of_ne_two hp2
  have hx : 1 < X := Nat.one_lt_pow (pow_ne_zero j hp.ne_zero) (by norm_num)
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hA : 1 < X^(p-1) := Nat.one_lt_pow hpm.ne' hx
  have hden : ¬p ∣ X+1 := denominator_not_dvd hp hp17 j
  have hpbase : ¬p ∣ 2 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hXunit : ¬p ∣ X := by
    intro h
    have h16 := hp.dvd_of_dvd_pow h
    have htwo := hp.dvd_of_dvd_pow (show p ∣ 2^4 by simpa using h16)
    exact hpbase htwo
  have hid := layer_sub_one_identity hx hpodd hp.one_lt
  have hL : (X^p+1)/(X+1)-1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hid
    have : 0 < X*(X^(p-1)-1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hval := congrArg (padicValNat p) hid
  rw [padicValNat.mul (by omega) hL, padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd hden, padicValNat.eq_zero_of_not_dvd hXunit,
    zero_add, zero_add] at hval
  have hLTE := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow hpm.ne' (by norm_num : 1 < (2:ℕ)))
    (OddPrimeValuation.dvd_fermat_seed hp hp2)
    (fun h => hpbase (hp.dvd_of_dvd_pow h))
    (mul_ne_zero (by decide : (4:ℕ) ≠ 0) (pow_ne_zero j hp.ne_zero))
  have heq : X^(p-1) = (2^(p-1))^(4*p^j) := by
    dsimp [X]
    rw [show (16:ℕ)=2^4 by norm_num, ←pow_mul, ←pow_mul, ←pow_mul]
    congr 1
    ring
  have hfour : ¬p ∣ 4 := by
    intro h
    exact hpbase (hp.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h))
  have hexp : padicValNat p (4*p^j) = j := by
    rw [padicValNat.mul (by decide) (pow_ne_zero j hp.ne_zero),
      padicValNat.eq_zero_of_not_dvd hfour, padicValNat.prime_pow, zero_add]
  simp only [one_pow, hexp] at hLTE
  change (((X^p+1)/(X+1)-1).factorization p) = _
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, hval, heq, hLTE]

/-- The exact #54264.H2 congruence excludes the two exceptional primes. -/
theorem layer_sub_one_factorization_of_mod_three {p : ℕ} (hp : p.Prime)
    (hp3 : p%3 = 1) (j : ℕ) :
    (((16^(p^j))^p+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j :=
  layer_sub_one_factorization hp (by omega) (by omega) j

/-- Equivalent consecutive-level form, matching the primitive-order interface. -/
theorem tower_layer_sub_one_factorization {p : ℕ} (hp : p.Prime)
    (hp3 : p%3 = 1) (j : ℕ) :
    ((16^(p^(j+1))+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j := by
  simpa only [pow_succ, pow_mul] using layer_sub_one_factorization_of_mod_three hp hp3 j

end PrimeLayerValuation

/- Source: SingleException -/
/- A squarefree product congruent to one cannot have exactly one prime
factor failing that congruence.  This holds for every natural modulus. -/
namespace ResidueOneLayers
open Finset

theorem cast_one_iff {x m : ℕ} (hx : 1 ≤ x) :
    (x : ZMod m) = 1 ↔ m ∣ x-1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx, Nat.cast_one, sub_eq_zero]

theorem squarefree_no_single_exception {L m : ℕ} (pos : 0 < L)
    (sq : Squarefree L) (deep : m ∣ L-1) :
    (∀ r ∈ L.primeFactors, m ∣ r-1) ∨
    ∃ r ∈ L.primeFactors, ∃ s ∈ L.primeFactors,
      r ≠ s ∧ ¬ m ∣ r-1 ∧ ¬ m ∣ s-1 := by
  classical
  by_cases all : ∀ r ∈ L.primeFactors, m ∣ r-1
  · exact Or.inl all
  push Not at all
  obtain ⟨r,hr,bad⟩ := all
  by_contra! no
  have rest : (∏ s ∈ L.primeFactors.erase r, (s : ZMod m)) = 1 := by
    apply prod_eq_one
    intro s hs
    obtain ⟨ne,mem⟩ := mem_erase.mp hs
    apply (cast_one_iff (Nat.prime_of_mem_primeFactors mem).one_le).mpr
    exact no.2 r hr s mem ne.symm bad
  have total : (L : ZMod m) = r := calc
    (L : ZMod m) = ((∏ s ∈ L.primeFactors, s : ℕ) : ZMod m) := by
      rw [Nat.prod_primeFactors_of_squarefree sq]
    _ = ∏ s ∈ L.primeFactors, (s : ZMod m) := by push_cast; rfl
    _ = r := by rw [← mul_prod_erase _ _ hr, rest, mul_one]
  exact bad ((cast_one_iff (Nat.prime_of_mem_primeFactors hr).one_le).mp
    (total.symm.trans ((cast_one_iff pos).mpr deep)))

end ResidueOneLayers

/- Source: CubicShell.exists_prime_not_one_mod -/
/- Exact three-adic depth of the cubic shell in @AlfredMelson's #54264
three-power branch. The prior argument supplies divisibility; these lemmas
record the exact depth and extract a prime at that depth when every shell
prime satisfies the lower congruence. No physical cutoff is asserted. -/
namespace CubicShell
open Finset
open scoped Classical

/-- A nontrivial congruence of a number is detected at one of its prime factors. -/
theorem exists_prime_not_one_mod {N d : ℕ} (hN : N ≠ 0) (hnot : ¬d ∣ N-1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ¬d ∣ p-1 := by
  by_contra! h
  have hm : (N : ZMod d) = 1 := calc
    (N : ZMod d) = ((∏ p ∈ N.primeFactors, p^N.factorization p : ℕ) : ZMod d) :=
      congrArg (fun n : ℕ => (n : ZMod d)) (Nat.prod_primeFactors_pow_factorization hN)
    _ = ∏ p ∈ N.primeFactors, (p : ZMod d)^N.factorization p := by push_cast; rfl
    _ = 1 := by
      apply prod_eq_one
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have he := (ZMod.natCast_eq_zero_iff (p-1) d).mpr
        (h p pr (Nat.dvd_of_mem_primeFactors hp))
      rw [Nat.cast_sub pr.one_le, Nat.cast_one] at he
      rw [sub_eq_zero.mp he,one_pow]
  apply hnot
  apply (ZMod.natCast_eq_zero_iff (N-1) d).mp
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN),Nat.cast_one,hm,sub_self]


end CubicShell

/- Source: LayerDepthCases -/
/- Ordinary versus Wieferich depth in the #54264 prime-power layers.
The exact valuation is supplied by PrimeLayerValuation, all-prime lower depth
by PrimitiveOrder54264 (using @AlfredMelson's canonical order helpers), and the
squarefree no-single-exception argument by ResidueOneLayers.SingleException.
The conclusion remains arithmetic; no physical cutoff is asserted. -/
namespace PrimeLayerDepthCases

/-- Every odd-prime layer at this base is greater than one. -/
theorem layer_gt_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    1 < (16^(p^(j+1))+1)/(16^(p^j)+1) := by
  let X : ℕ := 16^(p^j)
  have hx : 1 < X := Nat.one_lt_pow (pow_ne_zero j hp.ne_zero) (by norm_num)
  have hxp : 1 < X^(p-1) := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' hx
  have hid := PrimeLayerValuation.layer_sub_one_identity hx (hp.odd_of_ne_two hp2) hp.one_lt
  have hpos : 0 < (X+1)*((X^p+1)/(X+1)-1) := by
    rw [hid]
    exact Nat.mul_pos (by omega) (by omega)
  have hL : 1 < (X^p+1)/(X+1) := by
    by_contra hn
    have hz : (X^p+1)/(X+1)-1 = 0 := by omega
    simp [hz] at hpos
  simpa only [X, pow_succ, pow_mul] using hL

private theorem exact_layer_valuation {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (j : ℕ) :
    ((16^(p^(j+1))+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j := by
  simpa only [pow_succ, pow_mul] using
    PrimeLayerValuation.layer_sub_one_factorization hp hp2 hp17 j

/-- An ordinary index prime forces a prime factor at exactly depth j+1. -/
theorem ordinary_layer_depth {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (ordinary : ¬p^2 ∣ 2^(p-1)-1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) ∧
      p^(j+1) ∣ r-1 ∧ ¬p^(j+2) ∣ r-1 ∧ (r-1).factorization p=j+1 := by
  let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
  have hL : 1 < L := layer_gt_one hp hp2 j
  have hF : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hbasepos := OddPrimeValuation.fermat_seed_factorization_pos hp hp2
  have hbasehi : ¬2 ≤ (2^(p-1)-1).factorization p :=
    fun h => ordinary ((hp.pow_dvd_iff_le_factorization hF).mpr h)
  have hone : (2^(p-1)-1).factorization p=1 := by omega
  have hval : (L-1).factorization p=j+1 := by
    have h : (L-1).factorization p = (2^(p-1)-1).factorization p+j :=
      exact_layer_valuation hp hp2 hp17 j
    omega
  have hnot : ¬p^(j+2) ∣ L-1 := by
    intro h
    have := (hp.pow_dvd_iff_le_factorization (by omega : L-1 ≠ 0)).mp h
    omega
  obtain ⟨r,hr,hrL,hrnot⟩ := CubicShell.exists_prime_not_one_mod (by omega : L ≠ 0) hnot
  have hfull := (PrimitiveOrder54264.prime_layer_order hp hp2 hp17 j hr hrL).1
  have hlo : p^(j+1) ∣ r-1 := (dvd_mul_left (p^(j+1)) 16).trans hfull
  have hr0 : r-1 ≠ 0 := by have := hr.two_le; omega
  have hlow := (hp.pow_dvd_iff_le_factorization hr0).mp hlo
  have hhigh : ¬j+2 ≤ (r-1).factorization p :=
    fun h => hrnot ((hp.pow_dvd_iff_le_factorization hr0).mpr h)
  exact ⟨r,hr,hrL,hlo,hrnot,by omega⟩

/-- In a squarefree layer for a Wieferich index, shallow prime factors cannot
occur singly: either all factors are deeper, or two distinct ones have exact
minimal depth. -/
theorem wieferich_squarefree_layer_depth {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (wieferich : p^2 ∣ 2^(p-1)-1)
    (squarefree : Squarefree ((16^(p^(j+1))+1)/(16^(p^j)+1))) :
    (∀ r : ℕ, r.Prime → r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) → p^(j+2) ∣ r-1) ∨
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
      r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) ∧
      s ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) ∧ r ≠ s ∧
      (r-1).factorization p=j+1 ∧ (s-1).factorization p=j+1 := by
  let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
  have hL : 1 < L := layer_gt_one hp hp2 j
  have hF : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hbase := (hp.pow_dvd_iff_le_factorization hF).mp wieferich
  have hval : (L-1).factorization p = (2^(p-1)-1).factorization p+j :=
    exact_layer_valuation hp hp2 hp17 j
  have hdeep : p^(j+2) ∣ L-1 :=
    (hp.pow_dvd_iff_le_factorization (by omega : L-1 ≠ 0)).mpr (by omega)
  rcases ResidueOneLayers.squarefree_no_single_exception (by omega : 0 < L)
    squarefree hdeep with hall | htwo
  · exact Or.inl fun r hr hd => hall r (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)
  · obtain ⟨r,hr,s,hs,hne,hrnot,hsnot⟩ := htwo
    have rdata := Nat.mem_primeFactors.mp hr
    have sdata := Nat.mem_primeFactors.mp hs
    have exact_depth (v : ℕ) (hv : v.Prime) (hd : v ∣ L)
        (hnot : ¬p^(j+2) ∣ v-1) : (v-1).factorization p=j+1 := by
      have hfull := (PrimitiveOrder54264.prime_layer_order hp hp2 hp17 j hv hd).1
      have hlo : p^(j+1) ∣ v-1 := (dvd_mul_left (p^(j+1)) 16).trans hfull
      have hv0 : v-1 ≠ 0 := by have := hv.two_le; omega
      have hlow := (hp.pow_dvd_iff_le_factorization hv0).mp hlo
      have hhigh : ¬j+2 ≤ (v-1).factorization p :=
        fun h => hnot ((hp.pow_dvd_iff_le_factorization hv0).mpr h)
      omega
    exact Or.inr ⟨r,s,rdata.1,sdata.1,rdata.2.1,sdata.2.1,hne,
      exact_depth r rdata.1 rdata.2.1 hrnot,exact_depth s sdata.1 sdata.2.1 hsnot⟩

end PrimeLayerDepthCases

/- Source: OddSuccessors -/
/- For any finite set of simple primes congruent to one modulo four in
the binary seed, their odd successor factors occur jointly with the whole
binary seed in the odd part of the unitary perfect number. -/
namespace ResidueOneLayers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)


theorem successor_data {r d : ℕ} (hr : 1 < r) (con : 48*d ∣ r-1) :
    24*d ∣ (r+1)/2-1 ∧ Odd ((r+1)/2) ∧ (r+1)/2 < r := by
  obtain ⟨k,hk⟩ := con
  rw [Nat.mul_assoc] at hk
  have h : r = 1 + 48*(d*k) := by omega
  refine ⟨⟨k, ?_⟩, ⟨12*(d*k), ?_⟩, by omega⟩
  · rw [Nat.mul_assoc]
    omega
  · omega

theorem joint_odd_successors {n a : ℕ} {T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : 0<a)
    (sub : T ⊆ n.primeFactors.erase 2)
    (simple : ∀ r∈T, n.factorization r = 1)
    (odd : ∀ r∈T, Odd ((r+1)/2)) :
    (2^a+1)*(fun T : Finset ℕ => ∏ r ∈ T, ((r+1)/2 : ℕ)) T ∣ n / 2^a := by
  have two : n.factorization 2 = a := (fact2_eq n).trans eq.symm
  have dp : 2^a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr two.ge
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(dvd_pow_self 2 ha.ne').trans dp,hn.2.ne'⟩
  let f := fun r : ℕ => 1+r^n.factorization r
  have half : (fun T : Finset ℕ => ∏ r ∈ T, ((r+1)/2 : ℕ)) T ∣ ∏ r∈T, f r := by
    dsimp only
    apply prod_dvd_prod_of_dvd
    intro r hr
    simp only [f,simple r hr,pow_one]
    rw [add_comm]
    apply Nat.div_dvd_of_dvd
    have pr := Nat.prime_of_mem_primeFactors (mem_erase.mp (sub hr)).2
    have ro := pr.odd_of_ne_two (mem_erase.mp (sub hr)).1
    exact Nat.dvd_iff_mod_eq_zero.mpr (by have := Nat.odd_iff.mp ro; omega)
  have whole : (2^a+1)*(fun T : Finset ℕ => ∏ r ∈ T, ((r+1)/2 : ℕ)) T ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← mul_prod_erase _ _ mem]
    have e : f 2 = 2^a+1 := by simp [f,two,add_comm]
    change (2^a+1)*(fun T : Finset ℕ => ∏ r ∈ T, ((r+1)/2 : ℕ)) T ∣ f 2 * ∏ r∈n.primeFactors.erase 2, f r
    rw [e]
    exact mul_dvd_mul_left _ (half.trans (prod_dvd_prod_of_subset _ _ f sub))
  have so : (2^a+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    have := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 ha.ne')
    omega))
  have co := so.mul_left (Nat.coprime_prod_left_iff.mpr (fun r hr => (odd r hr).coprime_two_right))
  have parts := (co.pow_right a).mul_dvd_of_dvd_of_dvd (co.dvd_of_dvd_mul_left whole) dp
  apply (Nat.dvd_div_iff_mul_dvd dp).mpr
  rwa [mul_comm] at parts

end ResidueOneLayers

end Residue54264Prelude

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
    ∀ p j : ℕ, p.Prime → p%3=1 → p^(j+1)∣a → B≤16*p^(j+1) →
    let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
    Squarefree L →
    (∀ r, r.Prime → r∣L → 48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1) →
    (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a →
    ¬p^2∣2^(p-1)-1 → (∃ r, r.Prime ∧ r∣L ∧ (r-1).factorization p=j+1) → p^(j+1)≤M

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
    ∀ p j : ℕ, p.Prime → p%3=1 → p^(j+1)∣a → B≤16*p^(j+1) →
    let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
    Squarefree L →
    (∀ r, r.Prime → r∣L → 48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1) →
    (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a →
    p^2∣2^(p-1)-1 → (∀ r, r.Prime → r∣L → p^(j+2)∣r-1) → p^(j+1)≤M

def H3 : Prop :=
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
    ∀ p j : ℕ, p.Prime → p%3=1 → p^(j+1)∣a → B≤16*p^(j+1) →
    let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
    Squarefree L →
    (∀ r, r.Prime → r∣L → 48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1) →
    (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a →
    p^2∣2^(p-1)-1 → (∃ r s, r.Prime ∧ s.Prime ∧ r∣L ∧ s∣L ∧ r≠s ∧ (r-1).factorization p=j+1 ∧ (s-1).factorization p=j+1) → p^(j+1)≤M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hOrd hDeep hPair B
  obtain ⟨M₁,hOrd⟩ := hOrd B
  obtain ⟨M₂,hDeep⟩ := hDeep B
  obtain ⟨M₃,hPair⟩ := hPair B
  refine ⟨max B (max M₁ (max M₂ M₃)),?_⟩
  intro n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs p k hp hp3 hk idx
  cases k with
  | zero => omega
  | succ j =>
    by_cases high : B≤16*p^(j+1)
    · have term : ∀ r, r.Prime → r%3=2 → r∣2^a+1 → r≤B := by
        obtain ⟨t,_,_,_,_,ht,hmax⟩ := terminal
        exact fun r hr hr3 hd => (hmax r hr hr3 hd).trans ht
      let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
      have sq : Squarefree L := by
        simpa only [L,pow_succ,pow_mul] using
          Residue54264Prelude.ResidueOnePhysical.high_squarefree hn eq ha hs cap term hp hp3 idx high
      have data (r : ℕ) (hr : r.Prime) (hd : r∣L) :
          48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1 := by
        have hd' : r∣((16^(p^j))^p+1)/(16^(p^j)+1) := by
          simpa only [L,pow_succ,pow_mul] using hd
        obtain ⟨_,ord,_,_,nv,sv,_⟩ :=
          Residue54264Prelude.ResidueOnePhysical.high_prime_data hn eq ha hs cap term hp hp3 idx high hr hd'
        exact ⟨ord,nv,sv⟩
      have sub : L.primeFactors ⊆ n.primeFactors.erase 2 := by
        intro r hm
        have hr := Nat.prime_of_mem_primeFactors hm
        obtain ⟨ord,nv,_⟩ := data r hr (Nat.dvd_of_mem_primeFactors hm)
        have r2 : r≠2 := by intro he; rw [he] at ord; norm_num at ord
        refine Finset.mem_erase.mpr ⟨r2, Nat.mem_primeFactors.mpr ⟨hr,?_,hn.2.ne'⟩⟩
        exact (hr.dvd_iff_one_le_factorization hn.2.ne').mpr nv.ge
      have simple : ∀ r∈L.primeFactors, n.factorization r=1 :=
        fun r hr => (data r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)).2.1
      have odd : ∀ r∈L.primeFactors, Odd ((r+1)/2) := by
        intro r hr
        exact (Residue54264Prelude.ResidueOneLayers.successor_data
          (Nat.prime_of_mem_primeFactors hr).one_lt
          (data r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)).1).2.1
      have joint : (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a :=
        Residue54264Prelude.ResidueOneLayers.joint_odd_successors hn eq (by omega) sub simple odd
      by_cases wieferich : p^2∣2^(p-1)-1
      · rcases Residue54264Prelude.PrimeLayerDepthCases.wieferich_squarefree_layer_depth
          hp (by omega) (by omega) j wieferich sq with deep | pair
        · have := hDeep n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs p j hp hp3 idx high sq data joint wieferich deep
          omega
        · have := hPair n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs p j hp hp3 idx high sq data joint wieferich pair
          omega
      · obtain ⟨r,hr,hd,_,_,depth⟩ :=
          Residue54264Prelude.PrimeLayerDepthCases.ordinary_layer_depth hp (by omega) (by omega) j wieferich
        have := hOrd n a q hn eq S hs hc h3 ha h17 hB he17 hd17 hd241 hqS hq17 hq3 hodd hfive huniq hsrc cap common terminal prior17 pairs p j hp hp3 idx high sq data joint wieferich ⟨r,hr,hd,depth⟩
        omega
    · have low : p^(j+1)≤B := by omega
      exact low.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
