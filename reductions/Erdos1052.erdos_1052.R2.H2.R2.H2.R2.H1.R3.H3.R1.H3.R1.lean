import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1
import Mathlib.Logic.Relation

/-!
The smaller of the two distinct primes dividing 1+q is odd, so its residue
modulo 8 is 1, 3, 5, or 7. Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1_H3_R1

private theorem odd_prime_mod_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hod : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hmod : (p % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 8)]
    exact hod
  have hlt : p % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun x y : ℕ => y ∈ S ∧ y ∣ 1+x
      let sole := fun x y : ℕ => edge x y ∧ ∀ z, edge x z → z = y
      let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ x ∈ S, Relation.ReflTransGen sole t x →
        ∀ y ∈ S, sole x y → ∀ e d : ℕ, Odd d → 3 ≤ d → d ∣ c →
          1+x = 2^e*d*y → ∀ q ∈ S, Relation.ReflTransGen dyadic y q →
            ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q → min p r % 8 = 1 → min p r ≤ B
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun x y : ℕ => y ∈ S ∧ y ∣ 1+x
      let sole := fun x y : ℕ => edge x y ∧ ∀ z, edge x z → z = y
      let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ x ∈ S, Relation.ReflTransGen sole t x →
        ∀ y ∈ S, sole x y → ∀ e d : ℕ, Odd d → 3 ≤ d → d ∣ c →
          1+x = 2^e*d*y → ∀ q ∈ S, Relation.ReflTransGen dyadic y q →
            ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q → min p r % 8 = 3 → min p r ≤ B
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun x y : ℕ => y ∈ S ∧ y ∣ 1+x
      let sole := fun x y : ℕ => edge x y ∧ ∀ z, edge x z → z = y
      let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ x ∈ S, Relation.ReflTransGen sole t x →
        ∀ y ∈ S, sole x y → ∀ e d : ℕ, Odd d → 3 ≤ d → d ∣ c →
          1+x = 2^e*d*y → ∀ q ∈ S, Relation.ReflTransGen dyadic y q →
            ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q → min p r % 8 = 5 → min p r ≤ B
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun x y : ℕ => y ∈ S ∧ y ∣ 1+x
      let sole := fun x y : ℕ => edge x y ∧ ∀ z, edge x z → z = y
      let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ x ∈ S, Relation.ReflTransGen sole t x →
        ∀ y ∈ S, sole x y → ∀ e d : ℕ, Odd d → 3 ≤ d → d ∣ c →
          1+x = 2^e*d*y → ∀ q ∈ S, Relation.ReflTransGen dyadic y q →
            ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q → min p r % 8 = 7 → min p r ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1.H3 := by
  intro hH1 hH2 hH3 hH4 c hc hpow
  obtain ⟨B1, h1⟩ := hH1 c hc hpow
  obtain ⟨B2, h2⟩ := hH2 c hc hpow
  obtain ⟨B3, h3⟩ := hH3 c hc hpow
  obtain ⟨B4, h4⟩ := hH4 c hc hpow
  refine ⟨max B1 (max B2 (max B3 B4)), ?_⟩
  intro a S b u ha hcard hsub hprime hbal edge sole dyadic
  intro t ht htdiv x hxmem hx y hymem hy e d hod hd3 hdc heq q hqmem hq p hpS r hrS hne hdiv
  have hpP : p.Prime := (hprime p hpS).1
  have hrP : r.Prime := (hprime r hrS).1
  have h2b : 2 ∣ b := (dvd_pow (dvd_refl 2) (by omega : a ≠ 0)).mul_right c
  have hp2 : p ≠ 2 := by
    intro h
    exact (hprime p hpS).2 (by rwa [h])
  have hr2 : r ≠ 2 := by
    intro h
    exact (hprime r hrS).2 (by rwa [h])
  have hminP : (min p r).Prime := by
    rcases le_total p r with hle | hle
    · simpa [min_eq_left hle] using hpP
    · simpa [min_eq_right hle] using hrP
  have hmin2 : min p r ≠ 2 := by
    intro h
    rcases le_total p r with hle | hle
    · exact hp2 (min_eq_left hle ▸ h)
    · exact hr2 (min_eq_right hle ▸ h)
  rcases odd_prime_mod_eight hminP hmin2 with h | h | h | h
  · exact (h1 a S ha hcard hsub hprime hbal t ht htdiv x hxmem hx y hymem hy e d hod hd3 hdc heq
      q hqmem hq p hpS r hrS hne hdiv h).trans (le_max_left _ _)
  · exact (h2 a S ha hcard hsub hprime hbal t ht htdiv x hxmem hx y hymem hy e d hod hd3 hdc heq
      q hqmem hq p hpS r hrS hne hdiv h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 a S ha hcard hsub hprime hbal t ht htdiv x hxmem hx y hymem hy e d hod hd3 hdc heq
      q hqmem hq p hpS r hrS hne hdiv h).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (h4 a S ha hcard hsub hprime hbal t ht htdiv x hxmem hx y hymem hy e d hod hd3 hdc heq
      q hqmem hq p hpS r hrS hne hdiv h).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1_H3_R1
