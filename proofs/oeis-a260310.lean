import OMAStatements.S_oeis_a260310
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-!
Disproof of `oeis-a260310`: the composite number `x = 320320 = 2^6 * 5 * 7 * 11 * 13` and
the prime `y = 323707` form a valid balanced pair (`IsPair 320320 323707`), yet `¬ 6 ∣ 320320`.
-/

namespace OeisA260310Disproof

open OMA.S_oeis_a260310

private lemma prime_323707 : Nat.Prime 323707 := by norm_num

private lemma primeFactors_320320 : (320320 : ℕ).primeFactors = {2, 5, 7, 11, 13} := by
  have h1 : (320320 : ℕ) = 2 ^ 6 * 5 * 7 * 11 * 13 := by norm_num
  rw [h1]
  rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide)]
  decide

private lemma S_320320 : S 320320 = 38 := by
  unfold S
  rw [primeFactors_320320]
  decide

private lemma T_320320 : T 320320 = 323744 := by
  unfold T
  rw [primeFactors_320320]
  decide

private lemma S_323707 : S 323707 = 323707 := by
  unfold S
  rw [prime_323707.primeFactors]
  simp

private lemma T_323707 : T 323707 = 1 := by
  unfold T
  rw [prime_323707.primeFactors]
  simp

end OeisA260310Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260310.main) := by
  open OMA.S_oeis_a260310 OeisA260310Disproof in
  intro h
  have hpair : IsPair 320320 323707 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [S_320320, S_323707, T_320320, T_323707]
    · rw [S_320320, S_323707]; decide
    · rw [S_323707, T_323707]; decide
  have h6 : 6 ∣ 320320 := h 320320 323707 hpair (by decide) (by norm_num)
  omega
