import OMAStatements.S_oeis_a105402

/-!
# Reduction of A105402 (Pomerance: terms other than 1 are even)

Let `k > 1` be an odd term. If some prime `p` occurs in `k` to an odd power `e`, then
`σ(p^e) = 1 + p + ... + p^e` is a sum of `e + 1` (an even number of) odd terms, hence even,
and by multiplicativity `2 ∣ σ(k)`; then `2` is a prime factor of `σ(k)` but not of `k`.
So every exponent of an odd term is even. The odd terms with all exponents even are split
into prime powers and the rest.
-/

namespace OMA.R_oeis_a105402_R1

open OMA.S_oeis_a105402 ArithmeticFunction Finset

/-- No odd prime power with even exponent is a term. -/
def H1 : Prop := ∀ k : ℕ, IsTerm k → Odd k → 1 < k → (∀ p, Even (k.factorization p)) →
    IsPrimePow k → False

/-- No odd non-prime-power with all exponents even is a term. -/
def H2 : Prop := ∀ k : ℕ, IsTerm k → Odd k → 1 < k → (∀ p, Even (k.factorization p)) →
    ¬ IsPrimePow k → False

theorem geom_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have : p ^ n % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [this]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a105402.main := by
  intro h1 h2 k hk hk1
  by_contra hev
  have hodd : Odd k := Nat.not_even_iff_odd.mp hev
  have hk0 : k ≠ 0 := by have := hk.1; omega
  have hk1' : 1 < k := by have := hk.1; omega
  have hexp : ∀ p, Even (k.factorization p) := by
    intro p
    by_contra hpe
    have hpo : Odd (k.factorization p) := Nat.not_even_iff_odd.mp hpe
    have hsupp : p ∈ k.factorization.support := by
      rw [Finsupp.mem_support_iff]; intro h0; rw [h0] at hpo; simp at hpo
    have hpk : p ∈ k.primeFactors := by rwa [← Nat.support_factorization]
    have hpp := (Nat.mem_primeFactors.mp hpk).1
    have hpodd : Odd p := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hpk).2.1
    have h2p : 2 ∣ sigma 1 (p ^ k.factorization p) := by
      rw [sigma_one_apply_prime_pow hpp]
      apply Nat.dvd_of_mod_eq_zero
      rw [geom_mod_two p hpodd]
      obtain ⟨t, ht⟩ := hpo
      omega
    have h2s : 2 ∣ sigma 1 k := by
      rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hk0]
      exact h2p.trans (Finset.dvd_prod_of_mem _ hsupp)
    have hs0 : sigma 1 k ≠ 0 := by
      have : k ≤ sigma 1 k := by
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self k hk0)
      omega
    have h2mem : 2 ∈ (sigma 1 k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2s, hs0⟩
    have := (Nat.mem_primeFactors.mp (hk.2 h2mem)).2.1
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  by_cases hpp : IsPrimePow k
  · exact h1 k hk hodd hk1' hexp hpp
  · exact h2 k hk hodd hk1' hexp hpp

end OMA.R_oeis_a105402_R1
