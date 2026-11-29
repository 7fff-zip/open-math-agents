import OMAStatements.S_oeis_a080693
import Mathlib

-- The counterexample 68 is from the accepted disproof in PR #14417.
-- Factoring the remainder leaves only the choices of p and q to enumerate.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080693.main) := by
  intro h
  obtain ⟨p, q, r, s, hp, hq, hr, hs, he⟩ := h 68 (by decide)
  have hp' : p < 6 := by
    by_contra! hge
    have hpow : 6 ^ 2 ≤ p ^ 2 := by gcongr
    have := Nat.mul_le_mul hpow hq.two_le
    omega
  have hq' : q < 18 := by
    have hpow : 2 ^ 2 ≤ p ^ 2 := by gcongr; exact hp.two_le
    have := Nat.mul_le_mul_right q hpow
    omega
  have check : ∀ p : Fin 6, p.val.Prime → ∀ q : Fin 18, q.val.Prime →
      (68 - p.val ^ 2 * q.val).primeFactorsList.length ≠ 2 := by decide +kernel
  apply check ⟨p, hp'⟩ hp ⟨q, hq'⟩ hq
  have diff : 68 - p ^ 2 * q = r * s := by omega
  simpa [diff, Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs] using
    (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq
