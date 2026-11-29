import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3

-- Credit: @bennybuoy

/-!
Write each exponent as `e = d * 3^k` with `d` coprime to 3. Repeatedly factoring
`x^3 + 1 = (x + 1) * (x^2 - x + 1)` splits the balance equation into two products.
The first uses only exponents coprime to 3. The second is supported only by
components whose exponents are multiples of 3. A prime other than 3 dividing
`x^2 - x + 1` sees `-x` as a nontrivial cube root of unity, so is 1 modulo 3.

Both products supply simple primes for 87360. The component 13 contributes 7
through `13 + 1`, while the component `2^6` contributes 13 through `4^2 - 4 + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

/-- Count the simple primes in the specified class supplied by the factors
    q^d + 1, where d is the part of the exponent of q coprime to 3. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let base := ∏ q ∈ n.primeFactors, (q ^ (ordCompl[3] (n.factorization q)) + 1)
    (base.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)).card ≤ B

/-- Count the simple prime divisors supplied by the sixth cyclotomic factors.
    Apart from 3, their prime divisors are all 1 modulo 3. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let layers := ∏ q ∈ n.primeFactors,
      ∏ j ∈ Finset.range ((n.factorization q).factorization 3),
        let x := (q ^ (ordCompl[3] (n.factorization q))) ^ (3 ^ j)
        x ^ 2 - x + 1
    (layers.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)).card ≤ C

lemma cube_layers (b k : ℕ) :
    b ^ (3 ^ k) + 1 = (b + 1) * ∏ j ∈ Finset.range k,
      ((b ^ (3 ^ j)) ^ 2 - b ^ (3 ^ j) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← Nat.mul_assoc, ← ih, pow_succ 3, pow_mul]
    generalize b ^ (3 ^ k) = x
    have hx : x ≤ x ^ 2 := Nat.le_self_pow (by decide) x
    zify [hx]
    ring

lemma factor_component (q e : ℕ) :
    q ^ e + 1 = (q ^ (ordCompl[3] e) + 1) *
      ∏ j ∈ Finset.range (e.factorization 3),
        let x := (q ^ (ordCompl[3] e)) ^ (3 ^ j)
        x ^ 2 - x + 1 := by
  convert cube_layers (q ^ (ordCompl[3] e)) (e.factorization 3) using 1
  rw [← pow_mul, Nat.mul_comm (ordCompl[3] e), Nat.ordProj_mul_ordCompl_eq_self]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, fun n hn => ?_⟩
  let base := ∏ q ∈ n.primeFactors, (q ^ (ordCompl[3] (n.factorization q)) + 1)
  let layers := ∏ q ∈ n.primeFactors,
    ∏ j ∈ Finset.range ((n.factorization q).factorization 3),
      let x := (q ^ (ordCompl[3] (n.factorization q))) ^ (3 ^ j)
      x ^ 2 - x + 1
  have hprod : base * layers = 2 * n := by
    unfold base layers
    rw [← Finset.prod_mul_distrib, ← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.prod_congr rfl fun q _ =>
      (factor_component q (n.factorization q)).symm.trans (Nat.add_comm _ _)
  have hne : base * layers ≠ 0 := hprod ▸ Nat.mul_ne_zero (by decide) hn.2.ne'
  let S := base.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  let T := layers.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)
      ⊆ S ∪ T := by
    intro p hp
    obtain ⟨hpn, _, he, hr⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hdvd : p ∣ base * layers := hprod ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpn) 2
    rcases hprime.dvd_mul.mp hdvd with hb | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hprime, hb, left_ne_zero_of_mul hne⟩, he, hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hprime, hc, right_ne_zero_of_mul hne⟩, he, by omega⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S T).trans
    (Nat.add_le_add (hB n hn) (hC n hn)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3
