import OMAStatements.S_oeis_a226036

/-!
# Disproof of OEIS A226036 Conjecture

The OEIS A226036 comment conjectures that under `f(n) = sum_{d in digits_10(n)} d^d`
(with `0^0 = 1`), the trajectory of every number converges to a single number.

We disprove this conjecture with the explicit 3-cycle:
* `f(3418) = 3^3 + 4^4 + 1^1 + 8^8 = 16777500`,
* `f(16777500) = 1^1 + 6^6 + 3 * 7^7 + 5^5 + 2 * 0^0 = 2520413`,
* `f(2520413) = 2^2 + 5^5 + 2^2 + 0^0 + 4^4 + 1^1 + 3^3 = 3418`.

Hence `f^[3 * m] 3418 = 3418` while `f^[3 * m + 1] 3418 = 16777500 ≠ 3418`,
so the trajectory starting from `3418` is never eventually constant.
-/

namespace OMA.A226036Disproof

open OMA.S_oeis_a226036

private lemma step1 : digitSelfPowSum 3418 = 16777500 := by decide

private lemma step2 : digitSelfPowSum 16777500 = 2520413 := by decide

private lemma step3 : digitSelfPowSum 2520413 = 3418 := by decide

private lemma iter_three_mul (m : ℕ) : digitSelfPowSum^[3 * m] 3418 = 3418 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, Function.iterate_add_apply]
    have h3 : digitSelfPowSum^[3] 3418 = 3418 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step1, step2, step3]
    rw [h3, ih]

theorem main_disproof :
    ¬ (∀ n : ℕ, ∃ c N : ℕ, ∀ k ≥ N, digitSelfPowSum^[k] n = c) := by
  intro h
  rcases h 3418 with ⟨c, N, hc⟩
  have h0 : digitSelfPowSum^[3 * N] 3418 = c := hc (3 * N) (by omega)
  have h1 : digitSelfPowSum^[3 * N + 1] 3418 = c := hc (3 * N + 1) (by omega)
  rw [iter_three_mul N] at h0
  rw [Function.iterate_succ_apply', iter_three_mul N, step1] at h1
  omega

end OMA.A226036Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a226036.main) :=
  OMA.A226036Disproof.main_disproof
