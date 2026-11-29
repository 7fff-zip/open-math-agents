import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# Erdős 1052: the shared exponent is the simple-prime supply (`R2.H1.R1.H2.R2.H2.R1.H2`)

The step bounds `min (v_q(n), Σ_{p ∈ S} v_q(p + 1))` for a repeated odd prime `q` of a unitary
perfect number `n`, where `S` is the set of odd primes that occur in `n` to the first power.

For a prime `p ∈ S` the unitary factor `1 + p ^ v_p(n)` is `p + 1`, so `∏_{p ∈ S} (p + 1)` is a
subproduct of `∏_{r ∣ n} (1 + r ^ v_r(n)) = 2 n`. For odd `q` this gives
`Σ_{p ∈ S} v_q(p + 1) ≤ v_q(2 n) = v_q(n)`: the minimum is always attained by the `S`-supply.

* `H1` (proved here, `h1_holds`): for every unitary perfect `n` and every `q ≠ 2`,
  `Σ_{p ∈ S} v_q(p + 1) ≤ v_q(n)`. This is the `q`-adic part of the balance equation restricted to
  the simple primes.
* `H2` (the open core): the same bound, with the inequality of `H1` available as a hypothesis and
  the minimum replaced by the `S`-supply `Σ_{p ∈ S} v_q(p + 1)` (also inside the gcd hypothesis).

The inequality can be strict. For the unitary perfect number `146361946186458562560000`
(`= 2^18 · 3 · 5^4 · 7 · 11 · 13 · 19 · 37 · 79 · 109 · 157 · 313`) and `q = 5`, the simple primes
supply `5^3` (from `19 + 1`, `79 + 1`, `109 + 1`) while `v_5(n) = 4`; the missing `5` comes from
`1 + 2^18 = 5 · 52429`. So `H2` keeps the inequality as a genuine hypothesis rather than an equality.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R3

/-- The simple odd primes supply at most `v_q(n)` factors of an odd `q` (balance equation). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q ≠ 2 →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (p + 1).factorization q ≤ n.factorization q

/-- The open core: a uniform bound on the `S`-supply `Σ_{p ∈ S} v_q(p + 1)` of a repeated odd
prime `q`, given that this supply does not exceed `v_q(n)`. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      ∑ p ∈ S, (p + 1).factorization q ≤ n.factorization q →
      q ^ (∑ p ∈ S, (p + 1).factorization q) ∣ Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      ∑ p ∈ S, (p + 1).factorization q ≤ E

/-- Proof of `H1`: `∏_{p ∈ S} (p + 1)` divides `∏_{r ∣ n} (1 + r ^ v_r(n)) = 2 n`. -/
theorem h1_holds : H1 := by
  intro n hn q hq
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hS : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have hshift : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, Nat.add_comm]
  have hdvd : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) ∣
      2 * n := by
    rw [hshift, ← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS
  have h0 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hle := (Nat.factorization_le_iff_dvd h0 (by omega)).mpr hdvd q
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add] at hle
  exact hle

/-- With `H1` the minimum in the step is the `S`-supply, which `H2` bounds. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1.H2 := by
  rintro h1 ⟨E, hE⟩
  refine ⟨E, fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hq2 hsum hdvd hex
  have hle := h1 n hn q (Finset.mem_filter.mp hqR).2.1
  rw [min_eq_right hle] at hdvd ⊢
  exact hE n hn hS4 q hqR hq2 hsum hle hdvd hex

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R3
