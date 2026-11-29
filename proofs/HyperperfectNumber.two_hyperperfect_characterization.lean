import FormalConjectures.Wikipedia.HyperperfectNumber
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-! Verification of Alexander Violette's four-prime-factor example, recorded in
OEIS A007593. The auxiliary Lucas certificates use binary exponentiation. -/

namespace OMA.Hyper

lemma an {R : Type*} [Monoid R] (a : R) (n : ℕ) : a ^ n = npowBinRec n a := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

lemma ae (p a : ℕ) (factors : List ℕ)
    (primes : ∀ q ∈ factors, Nat.Prime q) (prod : factors.prod = p-1 := by decide)
    (full : npowBinRec (p-1) (a : ZMod p) = 1 := by decide)
    (parts : ∀ q ∈ factors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1 := by decide) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [an]
  · intro q hq hd
    rw [← prod] at hd
    obtain ⟨r,hr,hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp hqr
    subst r
    rw [an]
    exact parts q hr

lemma af : Nat.Prime 129140227 :=
  ae _ 5 [2, 3, 3, 19, 107, 3529] (by norm_num)

lemma al : Nat.Prime 12211 :=
  ae _ 2 [2, 3, 5, 11, 37] (by norm_num)

lemma ah : Nat.Prime 22346131 :=
  ae _ 2 [2, 3, 5, 61, 12211] (by norm_num [al])

lemma ab : Nat.Prime 256572153302107 :=
  ae _ 2 [2, 3, 991, 1931, 22346131] (by norm_num [ah])

lemma aj : Nat.Prime 894301 :=
  ae _ 2 [2, 2, 3, 5, 5, 11, 271] (by norm_num)

lemma ak : Nat.Prime 11047 :=
  ae _ 3 [2, 3, 7, 263] (by norm_num)

lemma ac : Nat.Prime 137002507849 :=
  ae _ 29 [2, 2, 2, 3, 3, 23, 11047, 7489] (by norm_num [ak])

lemma ag : Nat.Prime 14029501 :=
  ae _ 7 [2, 2, 3, 5, 5, 5, 47, 199] (by norm_num)

lemma ad : Nat.Prime 153174091919 :=
  ae _ 7 [2, 53, 103, 14029501] (by norm_num [ag])

set_option maxRecDepth 16000 in
lemma aa : Nat.Prime 225205396855537107298933866373 :=
  ae _ 2 [2, 2, 3, 894301, 137002507849, 153174091919] (by norm_num [aj, ac, ad])

def ao : ℕ := 3^16 * 129140227 * 256572153302107 * 225205396855537107298933866373

lemma am {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = 1+p := by
  rw [hp.divisors]
  simp [Ne.symm hp.ne_one]

set_option maxRecDepth 16000 in
lemma ai : HyperperfectNumber.IsHyperperfect 2 ao := by
  have hs : ∑ d ∈ ao.divisors, d = 481815972342169646750532492006321534970028262796740230327456 := by
    unfold ao
    rw [Nat.Coprime.sum_divisors_mul (by decide : (3^16 * 129140227 * 256572153302107).Coprime 225205396855537107298933866373),
      Nat.Coprime.sum_divisors_mul (by decide : (3^16 * 129140227).Coprime 256572153302107),
      Nat.Coprime.sum_divisors_mul (by decide : (3^16).Coprime 129140227),
      am af, am ab, am aa,
      Nat.sum_divisors_prime_pow Nat.prime_three]
    decide
  have finish (n z : ℕ) (hn : n = 321210648228113097833688328004214356646685508531160153551637)
      (hz : z + n = 481815972342169646750532492006321534970028262796740230327456) : n = 1 + 2 * (z - 1) := by omega
  exact ⟨by decide, by decide, finish ao _ (by decide)
    ((Nat.sum_divisors_eq_sum_properDivisors_add_self (n := ao)).symm.trans hs)⟩

end OMA.Hyper

open OMA.Hyper

theorem OMA.solution : type_of% @HyperperfectNumber.two_hyperperfect_characterization := by
  intro h
  obtain ⟨m, _, _, he⟩ := h ao ai
  have hm : m ≤ 16 := by
    by_contra! hgt
    have hd : 3^17 ∣ ao := he ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 hgt) _
    exact (by decide : ¬ 3^17 ∣ ao) hd
  have h1 : (3 : ℕ)^m ≤ 3^16 := Nat.pow_le_pow_right (by decide) hm
  have h2 : (3 : ℕ)^(m+1) ≤ 3^17 := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := Nat.mul_le_mul h1 (show 3^(m+1)-2 ≤ 3^17 by omega)
  rw [← he] at bound
  exact (by decide : ¬ ao ≤ 3^16 * 3^17) bound
