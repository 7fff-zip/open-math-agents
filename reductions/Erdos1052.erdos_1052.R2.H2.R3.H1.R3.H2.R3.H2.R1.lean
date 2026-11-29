import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3
import Mathlib

/-!
H1 says that the exponent of two in q+1 is injective on any finite set
where q+1 has odd part one: that exponent reconstructs q+1 as a power of two.
H2 bounds the number of distinct such exponents among the certified Mersenne
descendants of each seed. Main applies H1 to identify this image cardinality
with the vertex cardinality. All support, balance, reachability and largest
ancestor conditions are retained. The uniform arithmetic bound remains open.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ q ∈ S, ordCompl[2] (1 + q) = 1) →
    Set.InjOn (fun q => (1 + q).factorization 2) (S : Set ℕ)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 →
        ((S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧
          ∀ t ∈ S, reaches t q → t ≤ r)).image (fun q => (1 + q).factorization 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H2 := by
  intro encoding core c hc hpower
  obtain ⟨K, hK⟩ := core c hc hpower
  refine ⟨K, ?_⟩
  intro a S b u ha hsize hinter support balance reaches r hr hseed
  let M := S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧
          ∀ t ∈ S, reaches t q → t ≤ r)
  have hinj : Set.InjOn (fun q => (1 + q).factorization 2) (M : Set ℕ) :=
    encoding M (fun q hq => (Finset.mem_filter.mp hq).2.1)
  have hcard : (M.image (fun q => (1 + q).factorization 2)).card = M.card :=
    Finset.card_image_of_injOn hinj
  change M.card ≤ K
  rw [← hcard]
  exact hK a S ha hsize hinter support balance r hr hseed

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1
