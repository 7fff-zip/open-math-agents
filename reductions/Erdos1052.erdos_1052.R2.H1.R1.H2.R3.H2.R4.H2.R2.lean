import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4
import Mathlib

/-!
# Erdős 1052: a repeated odd prime is supplied by the other shifts (`R2.H1.R1.H2.R3.H2.R4.H2`)

The step asks, for each fixed prime `q`, for a bound on `v_q(n)` over the unitary perfect
numbers `n` with at least four simple odd primes in which `q` divides the repeated odd part
`c = ∏_{p ∈ R} p ^ v_p(n)`.

The balance equation `∏_{r ∣ n} (1 + r ^ v_r(n)) = 2 n` gives, for odd `q`,
`v_q(n) = Σ_{r ∣ n} v_q(1 + r ^ v_r(n))`. The factor of `q` itself contributes nothing:
`q ∤ 1 + q ^ e` for `e ≥ 1`, and `1 + q ^ 0 = 2`. So the whole `q`-adic valuation of `n` is
supplied by the shifts `1 + r ^ v_r(n)` of the other primes `r ≠ q`.

* `H1` (proved here, `h1_holds`): for every unitary perfect `n` and every `q ≠ 2`,
  `v_q(n) = Σ_{r ∣ n, r ≠ q} v_q(1 + r ^ v_r(n))`.
* `H2` (the open core): the step with this identity available as a hypothesis, so a bound on
  `v_q(n)` may be obtained by bounding the `q`-adic supply of the other shifts.

Example: for `n = 146361946186458562560000 = 2^18 · 3 · 5^4 · 7 · 11 · 13 · 19 · 37 · 79 · 109 · 157 · 313`
and `q = 5`, the four factors of `5` come one each from `1 + 2^18`, `19 + 1`, `79 + 1`, `109 + 1`.
In `main`, `q ∣ c` forces `q ≠ 2` since `c` is a product of powers of odd primes.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2

/-- The `q`-adic balance with the self term removed: an odd `q` is supplied by the other shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q ≠ 2 →
    n.factorization q =
      ∑ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r).factorization q

/-- The open core: bound `v_q(n)` for a fixed prime `q ∣ c`, given that `v_q(n)` equals the
`q`-adic supply of the shifts `1 + r ^ v_r(n)` with `r ≠ q`. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → q.Prime → q ∣ c →
      n.factorization q =
        ∑ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r).factorization q →
      n.factorization q ≤ K

/-- The shift `1 + q ^ e` of a prime `q ≠ 2` is never divisible by `q`. -/
theorem self_shift_factorization {q : ℕ} (hq : q ≠ 2) (e : ℕ) :
    (1 + q ^ e).factorization q = 0 := by
  by_cases hqp : q.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, pow_zero] at hd
      have hd2 : q ∣ 2 := hd
      exact hq ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd2)
    · have hpow : q ∣ q ^ e := dvd_pow_self q h0.ne'
      have hd' : q ∣ q ^ e + 1 := by rwa [Nat.add_comm] at hd
      have h1 : q ∣ 1 := (Nat.dvd_add_right hpow).mp hd'
      exact hqp.one_lt.ne' (Nat.dvd_one.mp h1)
  · exact Nat.factorization_eq_zero_of_not_prime _ hqp

/-- Proof of `H1`: take `v_q` of the balance equation and drop the zero self term. -/
theorem h1_holds : H1 := by
  intro n hn q hq
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hsum : ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q =
      n.factorization q := by
    rw [← Nat.factorization_prod_apply (fun r _ => by positivity), hbal,
      Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add]
  have herase := Finset.sum_erase n.primeFactors
    (f := fun r => (1 + r ^ n.factorization r).factorization q) (a := q)
    (self_shift_factorization hq (n.factorization q))
  exact hsum.symm.trans herase.symm

/-- `q ∣ c` makes `q` odd, so `H1` supplies the identity that `H2` assumes. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4.H2 := by
  intro h1 h2 q
  obtain ⟨K, hK⟩ := h2 q
  refine ⟨K, fun n hn => ?_⟩
  dsimp only
  intro hS4 hqp hc
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨r, hr, hdr⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff
      (fun p => p ^ n.factorization p)).mp hc
    obtain ⟨hrf, hr2, _⟩ := Finset.mem_filter.mp hr
    exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors hrf)).mp
      (Nat.prime_two.dvd_of_dvd_pow hdr)).symm
  exact hK n hn hS4 hqp hc (h1 n hn q hq2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2
