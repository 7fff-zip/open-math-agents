import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3

/-! Split an imprimitive seed pair by the proper seed factor and its odd-lift cofactor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R1

/-- Both support primes occur in the same proper seed factor. Their product divides
that factor and the cofactor is coprime to the pair. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) < 2 * a →
        2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        ∀ d g : ℕ, 0 < d → d < a → d ∣ a → Odd (a / d) →
          (2 ^ d + 1) * g = 2 ^ a + 1 → ((2 ^ d + 1).gcd g) ^ 2 ∣ c →
          p * r ∣ 2 ^ d + 1 → (p * r).Coprime g → p ≤ B

/-- The smaller prime occurs in the proper seed factor and the larger prime in the
odd-lift cofactor. Neither occurs in the other factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) < 2 * a →
        2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        ∀ d g : ℕ, 0 < d → d < a → d ∣ a → Odd (a / d) →
          (2 ^ d + 1) * g = 2 ^ a + 1 → ((2 ^ d + 1).gcd g) ^ 2 ∣ c →
          p ∣ 2 ^ d + 1 → r ∣ g → ¬ p ∣ g → ¬ r ∣ 2 ^ d + 1 → p ≤ B

/-- The square of the common factor divides the core. Each support prime occurs
only once in the support product and is coprime to the core. -/
lemma seed_factor_overlap {c f g : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ c)
    (hseed : f * g ∣ c * ∏ q ∈ S, q) :
    (∀ q ∈ S, q ∣ f → ¬ q ∣ g) ∧ (f.gcd g) ^ 2 ∣ c := by
  have hsf : Squarefree (∏ q ∈ S, q) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq r hr hne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS q hq).1 (hS r hr).1).mpr hne))
      (fun q hq => (hS q hq).1.squarefree)
  have hdisjoint : ∀ q ∈ S, q ∣ f → ¬ q ∣ g := by
    intro q hq hqf hqg
    have hcop := (hS q hq).1.coprime_iff_not_dvd.mpr (hS q hq).2
    have hsq : q ^ 2 ∣ c * ∏ r ∈ S, r := by
      rw [pow_two]
      exact (mul_dvd_mul hqf hqg).trans hseed
    apply Nat.squarefree_iff_prime_squarefree.mp hsf q (hS q hq).1
    simpa only [pow_two] using (hcop.pow_left 2).dvd_of_dvd_mul_left hsq
  have hgcd : (f.gcd g).Coprime (∏ q ∈ S, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    refine ((hS q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hdisjoint q hq (h.trans (Nat.gcd_dvd_left f g))
      (h.trans (Nat.gcd_dvd_right f g))
  have hsq : (f.gcd g) ^ 2 ∣ f * g := by
    rw [pow_two]
    exact mul_dvd_mul (Nat.gcd_dvd_left f g) (Nat.gcd_dvd_right f g)
  exact ⟨hdisjoint, (hgcd.pow_left 2).dvd_of_dvd_mul_right (hsq.trans hseed)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.H2 := by
  intro hsame hsplit c hc hcore
  obtain ⟨B₁, hB₁⟩ := hsame c hc hcore
  obtain ⟨B₂, hB₂⟩ := hsplit c hc hcore
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha hcard hsub hS hbalance hfour p r hp hr hlt hpr hnp hnr ho h2p h2r hw
  obtain ⟨d, hd, hda, hodd, hpd⟩ := hw
  have hdlt := Finset.mem_range.mp hd
  have hapos : 0 < a := by omega
  have hdpos := Nat.pos_of_dvd_of_pos hda hapos
  have hfactor : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
    conv_rhs => rw [← Nat.mul_div_cancel' hda, pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1
  obtain ⟨g, hg⟩ := hfactor
  have hbudget := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility hapos hc S hbalance
  have hseed : (2 ^ d + 1) * g ∣ c * ∏ q ∈ S, q := by
    rw [← hg]
    exact (dvd_mul_right _ _).trans hbudget
  have hSc (q : ℕ) (hq : q ∈ S) : q.Prime ∧ ¬ q ∣ c :=
    ⟨(hS q hq).1, fun hqDiv => (hS q hq).2 (dvd_mul_of_dvd_right hqDiv _)⟩
  obtain ⟨hdisjoint, hgcd⟩ := seed_factor_overlap hSc hseed
  have hpg : ¬ p ∣ g := hdisjoint p hp hpd
  by_cases hrd : r ∣ 2 ^ d + 1
  · have hpair := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes (hS p hp).1 (hS r hr).1).mpr hlt.ne) hpd hrd
    have hcop : (p * r).Coprime g :=
      ((hS p hp).1.coprime_iff_not_dvd.mpr hpg).mul_left
        ((hS r hr).1.coprime_iff_not_dvd.mpr (hdisjoint r hr hrd))
    exact (hB₁ a S ha hcard hsub hS hbalance hfour p r hp hr hlt hnp hnr
      ho h2p h2r d g hdpos hdlt hda hodd hg.symm hgcd hpair hcop).trans (le_max_left _ _)
  · have hrseed : r ∣ (2 ^ d + 1) * g := by
      rw [← hg]
      exact (dvd_mul_left _ _).trans hpr
    have hrg := ((hS r hr).1.dvd_or_dvd hrseed).resolve_left hrd
    exact (hB₂ a S ha hcard hsub hS hbalance hfour p r hp hr hlt hnp hnr
      ho h2p h2r d g hdpos hdlt hda hodd hg.symm hgcd hpd hrg hpg hrd).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R1
