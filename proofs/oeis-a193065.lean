import OMAStatements.S_oeis_a193065
import Mathlib

open OMA.S_oeis_a193065

theorem OMA.solution : type_of% @OMA.S_oeis_a193065.main := by
  rintro hP N ⟨hodd, hq⟩
  unfold IsA401382 coprimePart
  have hN1 : N ≠ 1 := by
    rintro rfl
    have h1 : ArithmeticFunction.sigma 1 1 = 1 :=
      ArithmeticFunction.isMultiplicative_sigma.map_one
    rw [h1] at hq
    norm_num [Nat.not_prime_one] at hq
  have hpos : 0 < N := hodd.pos
  have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (ArithmeticFunction.sigma 1 N) N)
  have hgN := Nat.gcd_dvd_right (ArithmeticFunction.sigma 1 N) N
  have hg0 : Nat.gcd (ArithmeticFunction.sigma 1 N) N ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ hpos).ne'
  generalize ArithmeticFunction.sigma 1 N / Nat.gcd (ArithmeticFunction.sigma 1 N) N = q
    at hq hmul
  generalize Nat.gcd (ArithmeticFunction.sigma 1 N) N = g at hmul hgN hg0
  have hqN : ¬ q ∣ N := by
    intro hqN
    have h : IsA105402 N := by
      refine ⟨hpos, fun p hp hps => ?_⟩
      rw [← hmul] at hps
      rcases (Nat.Prime.dvd_mul hp).1 hps with h | h
      · exact h.trans hgN
      · rw [(Nat.prime_dvd_prime_iff_eq hp hq).1 h]
        exact hqN
    exact Nat.not_even_iff_odd.2 hodd (hP N h hN1)
  have hs0 : g * q ≠ 0 := mul_ne_zero hg0 hq.ne_zero
  have hfil : (ArithmeticFunction.sigma 1 N).primeFactors.filter (fun p => ¬ p ∣ N) = {q} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton, ← hmul, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hps, -⟩, hpN⟩
      rcases (Nat.Prime.dvd_mul hp).1 hps with h | h
      · exact absurd (h.trans hgN) hpN
      · exact (Nat.prime_dvd_prime_iff_eq hp hq).1 h
    · rintro rfl
      exact ⟨⟨hq, dvd_mul_left _ _, hs0⟩, hqN⟩
  have hqg : ¬ q ∣ g := fun h => hqN (h.trans hgN)
  rw [hfil, Finset.prod_singleton, ← hmul, Nat.factorization_mul hg0 hq.ne_zero,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqg, hq.factorization_self,
    zero_add, pow_one]
  exact hq
