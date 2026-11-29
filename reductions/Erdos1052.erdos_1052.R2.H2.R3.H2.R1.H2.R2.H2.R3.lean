import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
# Erdős 1052, step `R2.H2.R3.H2.R1.H2.R2.H2`: the odd part of `1 + q` is fed by `q` alone

The step bounds, uniformly in `a`, the number of high jumps `q ∈ S`: primes whose odd part
`r = ordCompl[2] (1 + q)` is again a prime of `S`, with the residue and size conditions of
the `v % 4 = 3` branch. Here `S` is a set of odd primes not dividing `b = 2 ^ a * c`, and
`u * ∏_{p ∈ S} (1 + p) = 2 b ∏_{p ∈ S} p` with `u = ∏_{p ^ e ∥ b} (1 + p ^ e)`.

* `H1` (a lemma, proved below as `h1_holds`): read the balance equation at one prime
  `r ∈ S`. On the right side `r` occurs exactly once: `r` is odd, `r ∤ b`, and the other
  factors are primes different from `r`, so `r ^ 2` does not divide it. Hence if `r ∣ 1 + q`
  for some `q ∈ S`, then `r ∤ u`, and `r ∤ 1 + p` for every other `p ∈ S`: either would put
  `r ^ 2` into the left side.
* `H2` (the remaining core): the same count with both consequences added to the filter: the
  odd part `r` of `1 + q` does not divide `u`, and `q` is the only `p ∈ S` with
  `r ∣ 1 + p`. So each counted `r` is fed by its own `q` and not by `b`.

The glue applies `H1` with `r = ordCompl[2] (1 + q)`, which divides `1 + q`, and shows that
the added conditions remove no counted prime.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R3

/-- In the balance equation, a prime of `S` dividing some `1 + q` divides no other factor. -/
def H1 : Prop :=
  ∀ (b u : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) → (∀ p ∈ S, 3 ≤ p) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ q ∈ S, ∀ r ∈ S, r ∣ 1 + q → ¬ r ∣ u ∧ ∀ p ∈ S, p ≠ q → ¬ r ∣ 1 + p

/-- The high-jump count with `r ∤ u` and the uniqueness of `q` added to the filter. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q ∧
        ¬ r ∣ u ∧ (∀ p ∈ S, p ≠ q → ¬ r ∣ 1 + p))).card ≤ K

/-- The balance equation read at one prime of `S`, proved. -/
theorem h1_holds : H1 := by
  intro b u S hS h3 hbal q hq r hr hrq
  have hrp : r.Prime := (hS r hr).1
  have hnot : ¬ r * r ∣ (2 * b) * (∏ p ∈ S, p) := by
    rw [← Finset.mul_prod_erase S (fun p => p) hr]
    intro h
    have h' : r ∣ (2 * b) * (∏ p ∈ S.erase r, p) := by
      have e : (2 * b) * (r * ∏ p ∈ S.erase r, p) = r * ((2 * b) * ∏ p ∈ S.erase r, p) := by
        ring
      rw [e] at h
      exact (Nat.mul_dvd_mul_iff_left hrp.pos).mp h
    rcases (Nat.Prime.dvd_mul hrp).mp h' with h2b | hP
    · rcases (Nat.Prime.dvd_mul hrp).mp h2b with h2 | hb
      · have := Nat.le_of_dvd (by norm_num) h2
        have := h3 r hr
        omega
      · exact (hS r hr).2 hb
    · obtain ⟨p, hp, hrp'⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp hP
      exact (Finset.ne_of_mem_erase hp)
        ((Nat.prime_dvd_prime_iff_eq hrp (hS p (Finset.mem_of_mem_erase hp)).1).mp hrp').symm
  rw [← hbal] at hnot
  have hsplit : (1 + q) * ∏ x ∈ S.erase q, (1 + x) = ∏ x ∈ S, (1 + x) :=
    Finset.mul_prod_erase S (fun p => 1 + p) hq
  refine ⟨fun hu => hnot ?_, fun p hp hpq hrp1 => hnot ?_⟩
  · rw [← hsplit]
    exact mul_dvd_mul hu (dvd_mul_of_dvd_left hrq _)
  · have hsplit2 : (1 + p) * ∏ x ∈ (S.erase q).erase p, (1 + x) = ∏ x ∈ S.erase q, (1 + x) :=
      Finset.mul_prod_erase (S.erase q) (fun p => 1 + p) (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    rw [← hsplit, ← hsplit2]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hrq (dvd_mul_of_dvd_left hrp1 _)) u

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u ha hS4 hSsub hpS hbal
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q ∧
        ¬ r ∣ u ∧ (∀ p ∈ S, p ≠ q → ¬ r ∣ 1 + p)) := by
    intro q hq
    obtain ⟨hqS, hrS, h128, hv4, hr3, hq3, hr5, hv7, hr13, hq1663⟩ := Finset.mem_filter.mp hq
    obtain ⟨hu, huniq⟩ := h1 b u S hpS (fun p hp => (Finset.mem_Icc.mp (hSsub hp)).1) hbal
      q hqS _ hrS (Nat.ordCompl_dvd _ 2)
    exact Finset.mem_filter.mpr
      ⟨hqS, hrS, h128, hv4, hr3, hq3, hr5, hv7, hr13, hq1663, hu, huniq⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R3
