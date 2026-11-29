import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2

/-!
For a unitary perfect number, the factors `1 + q ^ n.factorization q` multiply to
`2 * n`. An odd prime repeated in `n` therefore occurs at least twice across these
factors. A bound on the number of primes occurring twice in one factor and a bound
on the number shared by distinct factors add to give the desired uniform bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3

/-- Bound the odd primes whose square divides a single term in the unitary divisor product. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, p ^ 2 ∣ 1 + q ^ n.factorization q).card ≤ B

/-- Bound the odd primes common to two distinct terms in the unitary divisor product. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
        p ∣ Nat.gcd (1 + q ^ n.factorization q) (1 + r ^ n.factorization r)).card ≤ C

lemma square_dvd_prod_sources {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (hsq : p ^ 2 ∣ ∏ q ∈ S, f q) :
    (∃ q ∈ S, p ^ 2 ∣ f q) ∨
    (∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ Nat.gcd (f q) (f r)) := by
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff f).mp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)
  rw [← Finset.mul_prod_erase S f hq] at hsq
  by_cases hrest : p ∣ ∏ r ∈ S.erase q, f r
  · obtain ⟨r, hr, hdr⟩ := (hp.prime.dvd_finsetProd_iff f).mp hrest
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨q, hq, r, hmem, hne.symm, Nat.dvd_gcd hd hdr⟩
  · have hcop := (hp.coprime_iff_not_dvd.mpr hrest).pow_left 2
    exact Or.inl ⟨q, hq, hcop.dvd_of_dvd_mul_right hsq⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, ?_⟩
  intro n hn
  dsimp only
  intro _ _ _ _
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let A := n.primeFactors.filter fun p => p ≠ 2 ∧ ∃ q ∈ n.primeFactors, p ^ 2 ∣ f q
  let D := n.primeFactors.filter fun p => p ≠ 2 ∧
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧ p ∣ Nat.gcd (f q) (f r)
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) ⊆ A ∪ D := by
    intro p hmem
    obtain ⟨hp, hodd, he⟩ := Finset.mem_filter.mp hmem
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hsq : p ^ 2 ∣ n := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr he
    have hprod : p ^ 2 ∣ ∏ q ∈ n.primeFactors, f q := by
      change p ^ 2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)
      rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact dvd_mul_of_dvd_right hsq 2
    apply Finset.mem_union.mpr
    rcases square_dvd_prod_sources hprime n.primeFactors f hprod with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hodd, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hodd, h⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le A D).trans (Nat.add_le_add (hB n hn) (hC n hn)))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3
