import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity

/-! Squarefree binary sources: a prime other than the repeated prime cannot divide
both the binary exponent and the binary source. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H1_R1

/-- For an odd prime dividing the exponent, divisibility of a sum of powers
by that prime lifts to divisibility by its square. -/
theorem sq_dvd_of_dvd_exponent {x a r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hra : r ∣ a) (hd : r ∣ 1 + x ^ a) : r ^ 2 ∣ 1 + x ^ a := by
  obtain ⟨b, rfl⟩ := hra
  rw [mul_comm r b, pow_mul] at hd ⊢
  let y := x ^ b
  change r ∣ 1 + y ^ r at hd
  change r ^ 2 ∣ 1 + y ^ r
  haveI : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff (1 + y ^ r) r).mpr hd
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hy : r ∣ 1 + y := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
  obtain ⟨k, hk⟩ := hy
  have hk' : (1 : ℤ) + y = (r : ℤ) * k := by exact_mod_cast hk
  have hy' : (y : ℤ) = -1 + (r : ℤ) * k := by linarith
  have ho : (-1 : ℤ) ^ r = -1 := (hr.odd_of_ne_two hr2).neg_one_pow
  have hbin := sq_dvd_add_pow_sub_sub ((r : ℤ) * k) (-1 : ℤ) r
  rw [← hy', ho] at hbin
  have hsq : (r : ℤ) ^ 2 ∣ ((r : ℤ) * k) ^ 2 := by
    rw [mul_pow]
    exact dvd_mul_right _ _
  have ht : (r : ℤ) ^ 2 ∣ (-1 : ℤ) ^ (r - 1) * ((r : ℤ) * k) * r := by
    refine ⟨(-1 : ℤ) ^ (r - 1) * k, ?_⟩
    ring
  have hres := (hsq.trans hbin).add ht
  have hEq : (y : ℤ) ^ r - (-1 : ℤ) ^ (r - 1) * ((r : ℤ) * k) * r - (-1) +
      (-1 : ℤ) ^ (r - 1) * ((r : ℤ) * k) * r = 1 + (y : ℤ) ^ r := by ring
  have hcast : (r : ℤ) ^ 2 ∣ 1 + (y : ℤ) ^ r := hEq ▸ hres
  exact_mod_cast hcast

open Finset

-- The branch in which the repeated prime does not divide the binary source.
def H1 : Prop := ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (q % 3 = 2 → Even a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (¬ q ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ a → ¬ r ∣ 1 + 2 ^ a) →
      (S.filter (fun p => p ∣ 1 + 2 ^ a)).card ≤ K

-- The branch in which the repeated prime divides the binary source.
def H2 : Prop := ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a →
      (q % 3 = 2 → Even a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card → S ⊆ Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (q ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ a → r ∣ 1 + 2 ^ a → r = q) →
      (S.filter (fun p => p ∣ 1 + 2 ^ a)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 q e hq hq2 he ho hdiv hsquare
  obtain ⟨K1, hK1⟩ := h1 q e hq hq2 he ho hdiv hsquare
  obtain ⟨K2, hK2⟩ := h2 q e hq hq2 he ho hdiv hsquare
  refine ⟨max K1 K2, ?_⟩
  intro a S ha hpar hs hcop hc hsub hp hb hqsrc hbal
  have hcommon (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hra : r ∣ a)
      (hrb : r ∣ 1 + 2 ^ a) : r = q := by
    by_contra hne
    exact hs r hr hr2 hne (sq_dvd_of_dvd_exponent hr hr2 hra hrb)
  by_cases hqb : q ∣ 1 + 2 ^ a
  · exact (hK2 a S ha hpar hs hcop hc hsub hp hb hqsrc hbal hqb hcommon).trans (le_max_right _ _)
  · have hnone (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hra : r ∣ a) : ¬ r ∣ 1 + 2 ^ a := by
      intro hrb
      rw [hcommon r hr hr2 hra hrb] at hrb
      exact hqb hrb
    exact (hK1 a S ha hpar hs hcop hc hsub hp hb hqsrc hbal hqb hnone).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H1_R1
