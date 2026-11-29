import OMAReductions.R_oeis_a085758_R1
import Mathlib

/-!
# Step H1 of oeis-a085758.R1

If `36 ∣ x` and `49 ∤ x`, then `x` is not the only solution of `φ(y) = φ(x)`. Write `x = 6t`; then
`2 ∣ t` and `3 ∣ t`, so `φ(6t) = 6 φ(t)`. If `7 ∤ t`, then `φ(7t) = 6 φ(t)` as well, so `y = 7t`
works. If `7 ∣ t`, write `x = 7s` with `7 ∤ s` (as `49 ∤ x`); then `6 ∣ s`, so
`φ(6s) = 6 φ(s) = φ(7s)` and `y = 6s` works.
-/

namespace OMATotient36

/-- `φ(6t) = 6 φ(t)` when `6 ∣ t`. -/
theorem totient_six_mul {t : ℕ} (h2 : 2 ∣ t) (h3 : 3 ∣ t) : Nat.totient (6 * t) = 6 * Nat.totient t := by
  have e : 6 * t = 2 * (3 * t) := by ring
  rw [e, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right h2 3),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
  ring

/-- `φ(7t) = 6 φ(t)` when `7 ∤ t`. -/
theorem totient_seven_mul {t : ℕ} (h7 : ¬ 7 ∣ t) : Nat.totient (7 * t) = 6 * Nat.totient t := by
  have hp : Nat.Prime 7 := by norm_num
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 h7), Nat.totient_prime hp]

end OMATotient36

theorem OMA.solution : OMA.R_oeis_a085758_R1.H1 := by
  intro m x hx hφ h36 h49
  have h6 : 6 ∣ x := (show 6 ∣ 36 by norm_num).trans h36
  obtain ⟨t, rfl⟩ := h6
  have ht2 : 2 ∣ t := by omega
  have ht3 : 3 ∣ t := by omega
  have ht0 : 0 < t := by omega
  by_cases h7 : 7 ∣ t
  · -- `x = 7s` with `7 ∤ s`
    obtain ⟨u, rfl⟩ := h7
    have hu7 : ¬ 7 ∣ 6 * u := by
      intro h
      apply h49
      obtain ⟨v, hv⟩ := h
      exact ⟨v, by omega⟩
    have hu2 : 2 ∣ u := by omega
    have hu3 : 3 ∣ u := by omega
    refine ⟨6 * (6 * u), by omega, ?_, by omega⟩
    rw [← hφ, OMATotient36.totient_six_mul (t := 6 * u) (by omega) (by omega),
      show 6 * (7 * u) = 7 * (6 * u) by ring, OMATotient36.totient_seven_mul hu7]
  · refine ⟨7 * t, by omega, ?_, by omega⟩
    rw [← hφ, OMATotient36.totient_seven_mul h7, OMATotient36.totient_six_mul ht2 ht3]
