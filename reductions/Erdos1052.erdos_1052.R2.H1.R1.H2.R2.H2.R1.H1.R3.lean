import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# Erdős 1052: where the square of a repeated prime comes from (`R2.H1.R1.H2.R2.H2.R1.H1`)

The step bounds the repeated odd primes `q` of a unitary perfect number `n` (with at least four
simple odd primes) that divide `p + 1` for a simple odd prime `p`.

Such a `q` has `v_q(n) ≥ 2`, so `q ^ 2` divides `2 n = ∏_{r ∣ n} (1 + r ^ v_r(n))`. The factor of
`q` itself is prime to `q` (`q ∤ 1 + q ^ e` for `e ≥ 1`), so `q ^ 2` divides the product of the
shifts of the other primes. A prime square dividing a product either divides one factor or the
prime divides two different factors.

* `H1` (proved here, `h1_holds`): for every unitary perfect `n` and every prime `q` with
  `v_q(n) ≥ 2`, either `q ^ 2 ∣ 1 + r ^ v_r(n)` for one prime `r ≠ q` of `n`, or `q` divides
  `1 + r ^ v_r(n)` for two different primes `r₁ ≠ r₂` of `n`, both different from `q`.
* `H2` (the open core): the step with this supplier dichotomy available as a hypothesis.

Examples: for `n = 90 = 2 · 3^2 · 5` the two factors of `3` come from `1 + 2` and `5 + 1`; for
`n = 146361946186458562560000` and `q = 5` they come from `1 + 2^18`, `19 + 1`, `79 + 1`, `109 + 1`.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R3

/-- Supplier dichotomy: the square of a repeated prime `q` of `n` comes from the shifts of the
other primes, either from one shift or from two different shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime → 2 ≤ n.factorization q →
    (∃ r ∈ n.primeFactors.erase q, q ^ 2 ∣ 1 + r ^ n.factorization r) ∨
      (∃ r₁ ∈ n.primeFactors.erase q, ∃ r₂ ∈ n.primeFactors.erase q, r₁ ≠ r₂ ∧
        q ∣ 1 + r₁ ^ n.factorization r₁ ∧ q ∣ 1 + r₂ ^ n.factorization r₂)

/-- The open core: the bound on `q`, given the supplier dichotomy of `H1`. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      ((∃ r ∈ n.primeFactors.erase q, q ^ 2 ∣ 1 + r ^ n.factorization r) ∨
        (∃ r₁ ∈ n.primeFactors.erase q, ∃ r₂ ∈ n.primeFactors.erase q, r₁ ≠ r₂ ∧
          q ∣ 1 + r₁ ^ n.factorization r₁ ∧ q ∣ 1 + r₂ ^ n.factorization r₂)) →
      q ≤ Q

/-- A prime square dividing a product divides one factor, or the prime divides two factors. -/
theorem square_sources {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime) (s : Finset α)
    (f : α → ℕ) (h : p ^ 2 ∣ ∏ q ∈ s, f q) :
    (∃ q ∈ s, p ^ 2 ∣ f q) ∨
    (∃ q ∈ s, ∃ r ∈ s, q ≠ r ∧ p ∣ f q ∧ p ∣ f r) := by
  have hd : p ∣ p ^ 2 := ⟨p, by ring⟩
  obtain ⟨q, hq, hqp⟩ := (hp.prime.dvd_finsetProd_iff f).mp (hd.trans h)
  by_cases hr : ∃ r ∈ s.erase q, p ∣ f r
  · obtain ⟨r, hr, hrp⟩ := hr
    obtain ⟨hrq, hrs⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨q, hq, r, hrs, Ne.symm hrq, hqp, hrp⟩
  · have hc : p.Coprime (∏ r ∈ s.erase q, f r) :=
      hp.coprime_iff_not_dvd.mpr (fun d => hr ((hp.prime.dvd_finsetProd_iff f).mp d))
    have hh : p ^ 2 ∣ (∏ r ∈ s.erase q, f r) * f q := by
      rwa [Finset.prod_erase_mul _ _ hq]
    exact Or.inl ⟨q, hq, (hc.pow_left 2).dvd_of_dvd_mul_left hh⟩

/-- Proof of `H1`: `q ^ 2 ∣ 2 n`, and the factor `1 + q ^ v_q(n)` is prime to `q`. -/
theorem h1_holds : H1 := by
  intro n hn q hq he
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hsq : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hpos.ne').mpr he
  have hqmem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q two_ne_zero).trans hsq, hpos.ne'⟩
  have hself : ¬ q ∣ 1 + q ^ n.factorization q := by
    intro hd
    have hpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have hd' : q ∣ q ^ n.factorization q + 1 := by rwa [Nat.add_comm] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hpow).mp hd'))
  have hcop : Nat.Coprime (q ^ 2) (1 + q ^ n.factorization q) :=
    Nat.Coprime.pow_left 2 (hq.coprime_iff_not_dvd.mpr hself)
  have hall : q ^ 2 ∣ (∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r)) *
      (1 + q ^ n.factorization q) := by
    rw [Finset.prod_erase_mul _ _ hqmem, hbal]
    exact dvd_mul_of_dvd_right hsq 2
  exact square_sources hq _ (fun r => 1 + r ^ n.factorization r)
    (hcop.dvd_of_dvd_mul_right hall)

/-- The step follows from `H2`, with the supplier dichotomy discharged by `H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1.H1 := by
  rintro h1 ⟨Q, hQ⟩
  refine ⟨Q, fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hq2 hex
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
  exact hQ n hn hS4 q hqR hq2 hex (h1 n hn q hqp hq2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R3
