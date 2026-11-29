import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
For a positive exponent a, the cyclotomic factors of 1 + 2^a have indices d dividing
2a but not a. We count the indices at which the cyclotomic value shares a prime with
the product of the primes dividing n exactly once. Within each index we count only
primes for which 2 has exact order d. For example, when a = 18 the indices are
4, 12 and 36, and both 37 and 109 have order 36.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3

open Polynomial

/-- Bound the number of cyclotomic factors meeting the exponent-one part of n. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let s := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
    (((2 * a).divisors \ a.divisors).filter fun d =>
      ¬ Nat.Coprime ((cyclotomic d ℤ).eval 2).natAbs s).card ≤ K

/-- Bound the number of simple prime divisors of n with a single prescribed order. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ,
    d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
    (n.primeFactors.filter fun p =>
      n.factorization p = 1 ∧ orderOf (2 : ZMod p) = d).card ≤ L

lemma seed_prime_order {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hseed : p ∣ 1 + 2 ^ a) :
    orderOf (2 : ZMod p) ∈ (2 * a).divisors \ a.divisors := by
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hseed
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hd : orderOf (2 : ZMod p) ∣ 2 * a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [two_mul, pow_add, hneg]
    simp
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, ?_⟩
  intro hm
  have hone := orderOf_dvd_iff_pow_eq_one.mp (Nat.mem_divisors.mp hm).1
  have htwo : (2 : ZMod p) = 0 := by linear_combination hz - hone
  have hpdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv)

lemma dvd_cyclotomic_at_order {p : ℕ} (hp : p.Prime)
    (hd : 0 < orderOf (2 : ZMod p)) :
    p ∣ ((cyclotomic (orderOf (2 : ZMod p)) ℤ).eval 2).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have hroot : (cyclotomic d (ZMod p)).eval 2 = 0 :=
    (IsPrimitiveRoot.orderOf (2 : ZMod p)).isRoot_cyclotomic hd
  have hcast := cyclotomic.eval_apply (2 : ℤ) d (Int.castRingHom (ZMod p))
  simp only [map_ofNat, Int.coe_castRingHom] at hcast
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hcast.symm.trans hroot)
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨L * K, fun n hn ha => ?_⟩
  let a := n.factorization 2
  let simple := n.primeFactors.filter (fun p => n.factorization p = 1)
  let active := ((2 * a).divisors \ a.divisors).filter fun d =>
    ¬ Nat.Coprime ((cyclotomic d ℤ).eval 2).natAbs (∏ p ∈ simple, p)
  let seeds := n.primeFactors.filter (fun p =>
    p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ a)
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  have maps : ∀ p ∈ seeds, ord p ∈ active := by
    intro p hp
    obtain ⟨hpn, hp2, hsimple, hseed⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hm := seed_prime_order hprime hp2 ha hseed
    have hpos := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hm).1
    refine Finset.mem_filter.mpr ⟨hm, fun hcop => hprime.not_dvd_one ?_⟩
    rw [← hcop.gcd_eq_one]
    apply Nat.dvd_gcd (dvd_cyclotomic_at_order hprime hpos)
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hpn, hsimple⟩ : p ∈ simple)
  have fibers : ∀ d ∈ active, (seeds.filter (fun p => ord p = d)).card ≤ L := by
    intro d hd
    obtain ⟨hd2a, hda⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1
    apply le_trans _ (hL n hn d (Nat.mem_divisors.mp hd2a).1
      (fun h => hda (Nat.mem_divisors.mpr ⟨h, by dsimp [a]; omega⟩)))
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, _, he, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpn, he, ho⟩
  exact (Finset.card_le_mul_card_image_of_maps_to maps L fibers).trans
    (Nat.mul_le_mul_left L (hK n hn))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3
