import OMAStatements.S_oeis_a377321
import Mathlib

/-! Proof. Apply the hypothesis to the even number `2n ≥ 8`: `2n = p + q` with distinct primes,
say `p < q`, so `k = n - p` has `n - k = p` and `n + k = q` prime. Hence the set defining
`A082467 n` is nonempty and `k = A082467 n` itself lies in it: `n - k` and `n + k` are prime,
so both have exactly one prime factor (and `k < n` since `n - k ≥ 2`). -/

open OMA.S_oeis_a377321 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377321.main := by
  intro H n hn
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := H (2 * n) (even_two_mul n) (by omega)
  have hne : ({k : ℕ | 0 < k ∧ (n - k).Prime ∧ (n + k).Prime} : Set ℕ).Nonempty := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨n - p, by omega, by rw [show n - (n - p) = p by omega]; exact hp,
        by rw [show n + (n - p) = q by omega]; exact hq⟩
    · exact ⟨n - q, by omega, by rw [show n - (n - q) = q by omega]; exact hq,
        by rw [show n + (n - q) = p by omega]; exact hp⟩
  obtain ⟨hk0, hk1, hk2⟩ := Nat.sInf_mem hne
  refine ⟨A082467 n, hk0, ?_, le_rfl, ?_⟩
  · have := hk1.two_le
    unfold A082467
    omega
  · unfold A082467
    rw [hk1.primeFactors, hk2.primeFactors]
    simp
