import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
At height four, six fixed divisors of the binary component force either a repeated
seed prime below the cutoff or new repeated components from distinct odd sources.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R2

-- Above height three, these six primes divide the binary source.
-- An even exponent forces one of them into the bounded repeated seed set.
def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n →
    a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    2 ≤ S.card → n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B →
    n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 →
    5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ n.primeFactors,
      r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ n.factorization r) →
    (∀ p ∈ S, p ∣ 2 ^ a + 1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p ^ k ∣ a →
      p ∣ 2 ^ a + 1 → 16 * p ^ k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2 ^ a + 1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a / 4 → 22129 ≤ B) ∧ (1929 ∣ a / 4 → 61729 ≤ B) ∧
      (6067 ∣ a / 4 → 291217 ≤ B) ∧ (9413 ∣ a / 4 → 903649 ≤ B)) →
    (∃ p ∈ ({241, 433, 1297, 3889, 38737, 30433969} : Finset ℕ),
      p ∈ S ∧ p ≤ B ∧ n.factorization p % 2 = 0) →
    ∀ k : ℕ, 4 ≤ k → 3 ^ k ∣ a → 3 ^ k ≤ M

-- Odd exponents make distinct seed components supply the indicated powers.
-- At most one of the repeated residue-two components can have odd exponent.
def H2 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n →
    a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    2 ≤ S.card → n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B →
    n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 →
    5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ n.primeFactors,
      r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ n.factorization r) →
    (∀ p ∈ S, p ∣ 2 ^ a + 1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p ^ k ∣ a →
      p ∣ 2 ^ a + 1 → 16 * p ^ k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2 ^ a + 1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a / 4 → 22129 ≤ B) ∧ (1929 ∣ a / 4 → 61729 ≤ B) ∧
      (6067 ∣ a / 4 → 291217 ≤ B) ∧ (9413 ∣ a / 4 → 903649 ≤ B)) →
    (∀ p ∈ ({241, 433, 1297, 3889, 38737, 30433969} : Finset ℕ), n.factorization p % 2 = 1) →
    5 ^ 2 ∣ n → 7 ^ 2 ∣ n → 11 ^ 3 ∣ n → 59 ^ 2 ∣ n →
    (∀ r ∈ ({5, 11, 59} : Finset ℕ), r ≠ q → n.factorization r % 2 = 0) →
    ∀ k : ℕ, 4 ≤ k → 3 ^ k ∣ a → 3 ^ k ≤ M

open scoped BigOperators

lemma fixed_seed_dvd {p a : ℕ} (hp : p ∣ 2 ^ 324 + 1)
    (h81 : 81 ∣ a) (hmod : a % 8 = 4) : p ∣ 2 ^ a + 1 := by
  have ha : a = 324 * (2 * (a / 648) + 1) := by omega
  conv_rhs => rw [ha, pow_mul]
  exact hp.trans (by
    simpa only [one_pow] using
      (Odd.nat_add_dvd_pow_add_pow (x := 2 ^ 324) (y := 1)
        (n := 2 * (a / 648) + 1) ⟨a / 648, by omega⟩))

lemma binary_divisor_dvd {n a d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = padicValNat 2 n) (hmod : a % 8 = 4) (hd : d ∣ 2 ^ a + 1)
    (hc : d.Coprime 2) : d ∣ n := by
  have ha' : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha.symm
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha']
    omega
  have hfactor := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) htwo
  rw [ha', add_comm 1] at hfactor
  have hd' := hd.trans hfactor
  exact hc.dvd_of_dvd_mul_left (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn ▸ hd')

lemma component_dvd {p e : ℕ} (he : e % 2 = 1) : p + 1 ∣ 1 + p ^ e := by
  have ho : Odd e := Nat.odd_iff.mpr he
  simpa only [one_pow, add_comm 1] using
    (Odd.nat_add_dvd_pow_add_pow (x := p) (y := 1) ho)

lemma pair_sources_dvd {n u v d₁ d₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : u ∈ n.primeFactors) (hv : v ∈ n.primeFactors) (huv : u ≠ v)
    (hoddU : n.factorization u % 2 = 1) (hoddV : n.factorization v % 2 = 1)
    (h₁ : d₁ ∣ u + 1) (h₂ : d₂ ∣ v + 1) (hc : (d₁ * d₂).Coprime 2) :
    d₁ * d₂ ∣ n := by
  let f := fun p => 1 + p ^ n.factorization p
  have hv' : v ∈ n.primeFactors.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
  have h₁' : d₁ ∣ f u := h₁.trans (component_dvd hoddU)
  have h₂' : d₂ ∣ ∏ p ∈ n.primeFactors.erase u, f p :=
    (h₂.trans (component_dvd hoddV)).trans (Finset.dvd_prod_of_mem f hv')
  have hprod := Nat.mul_dvd_mul h₁' h₂'
  rw [Finset.mul_prod_erase _ _ hu] at hprod
  exact hc.dvd_of_dvd_mul_left (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn ▸ hprod)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro evenBound oddBound B
  obtain ⟨Me, he⟩ := evenBound B
  obtain ⟨Mo, ho⟩ := oddBound B
  refine ⟨max 27 (max Me Mo), ?_⟩
  intro n a q hn ha S hS hcard h3 hmod h17 hB h17even h41761 h241
    hq hq17 hqmod hqodd hqexp huniq hincoming hseed hcommon hmax h17cut hcuts k hk hka
  by_cases hsmall : k ≤ 3
  · exact (show 3 ^ k ≤ 27 by
      exact Nat.pow_le_pow_right (by decide) hsmall).trans (le_max_left _ _)
  have hk4 : 4 ≤ k := by omega
  have h81 : 81 ∣ a := (Nat.pow_dvd_pow 3 hk4).trans hka
  let P : Finset ℕ := {241, 433, 1297, 3889, 38737, 30433969}
  have hprimes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime 2 ∧ p ∣ 2 ^ 324 + 1 := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, by decide, ?_⟩ <;>
      rw [show (324 : ℕ) = 108 * 3 by rfl, pow_mul] <;> decide
  by_cases hEven : ∃ p ∈ P, n.factorization p % 2 = 0
  · obtain ⟨p, hp, hpEven⟩ := hEven
    obtain ⟨hprime, hp2, hcop, hp324⟩ := hprimes p hp
    have hpSeed := fixed_seed_dvd hp324 h81 hmod
    have hpn := binary_divisor_dvd hn ha hmod hpSeed hcop
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' hpn
    have hpSq : p ^ 2 ∣ n :=
      (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
    have hpS := (hS p).mpr ⟨hprime, hp2, hpSq⟩
    have hpB := hseed p hpS hpSeed
    exact (he n a q hn ha S hS hcard h3 hmod h17 hB h17even h41761 h241 hq hq17
      hqmod hqodd hqexp huniq hincoming hseed hcommon hmax h17cut hcuts
      ⟨p, hp, hpS, hpB, hpEven⟩ k hk4 hka).trans
      ((le_max_left Me Mo).trans (le_max_right _ _))
  · have hOdd : ∀ p ∈ P, n.factorization p % 2 = 1 := by
      intro p hp
      have hne : n.factorization p % 2 ≠ 0 := fun h => hEven ⟨p, hp, h⟩
      omega
    have hmem : ∀ p ∈ P, p ∈ n.primeFactors := by
      intro p hp
      obtain ⟨hprime, _, hcop, hp324⟩ := hprimes p hp
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, binary_divisor_dvd hn ha hmod (fixed_seed_dvd hp324 h81 hmod) hcop, hn.2.ne'⟩
    have h7 : 7 ^ 2 ∣ n :=
      pair_sources_dvd (u := 433) (v := 38737) (d₁ := 7) (d₂ := 7) hn
        (hmem _ (by decide)) (hmem _ (by decide)) (by decide)
        (hOdd _ (by decide)) (hOdd _ (by decide)) (by decide) (by decide) (by decide)
    have h11 : 11 ^ 3 ∣ n :=
      pair_sources_dvd (u := 241) (v := 1297) (d₁ := 121) (d₂ := 11) hn
        (hmem _ (by decide)) (hmem _ (by decide)) (by decide)
        (hOdd _ (by decide)) (hOdd _ (by decide)) (by decide) (by decide) (by decide)
    have h5 : 5 ^ 2 ∣ n :=
      pair_sources_dvd (u := 3889) (v := 30433969) (d₁ := 5) (d₂ := 5) hn
        (hmem _ (by decide)) (hmem _ (by decide)) (by decide)
        (hOdd _ (by decide)) (hOdd _ (by decide)) (by decide) (by decide) (by decide)
    have h59 : 59 ^ 2 ∣ n :=
      pair_sources_dvd (u := 1297) (v := 30433969) (d₁ := 59) (d₂ := 59) hn
        (hmem _ (by decide)) (hmem _ (by decide)) (by decide)
        (hOdd _ (by decide)) (hOdd _ (by decide)) (by decide) (by decide) (by decide)
    have hres : ∀ r ∈ ({5, 11, 59} : Finset ℕ), r ≠ q → n.factorization r % 2 = 0 := by
      intro r hr hrq
      have classify : ∀ r : ℕ, r.Prime → r % 3 = 2 → r ∣ n → r ≠ q →
          n.factorization r % 2 = 0 := by
        intro r hp hmod hd hne
        by_contra hOdd
        exact hne (huniq r (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩) hmod (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact classify 5 (by decide) (by decide) ((dvd_pow_self 5 (by decide)).trans h5) hrq
      · exact classify 11 (by decide) (by decide) ((dvd_pow_self 11 (by decide)).trans h11) hrq
      · exact classify 59 (by decide) (by decide) ((dvd_pow_self 59 (by decide)).trans h59) hrq
    exact (ho n a q hn ha S hS hcard h3 hmod h17 hB h17even h41761 h241 hq hq17
      hqmod hqodd hqexp huniq hincoming hseed hcommon hmax h17cut hcuts
      hOdd h5 h7 h11 h59 hres k hk4 hka).trans
      ((le_max_right Me Mo).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R2
