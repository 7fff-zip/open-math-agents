import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1
import Mathlib

/-! A joint weighted bound for both exponents of a unitary perfect number.
Jared Whalen (@CodeWhale44) initiated this AI-assisted work. Codex derived and
formalized the additional valuation term. The underlying disjoint cyclotomic
supplier bound is by @jacklarmer (#43535), the 257 case by @AlbertYe2 (#61699),
and the unitary-product balance used here is due to @adammcarter.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H2_R1
open Nat Finset

-- Count the powers of two contributed by every simple prime outside the
-- common progression of the two cyclotomic components at the same time.
def H1 : Prop :=
  ∀ n z v : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → 7 ≤ z →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    Even (n.factorization z) → 2^v ∣ padicValNat 2 n → 2^v ∣ n.factorization z →
    ∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization z →
      m.divisors.card + k.divisors.card +
        (∑ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ z ∧ ¬2^(v+1) ∣ q-1),
          padicValNat 2 (p+1)) ≤
        padicValNat 2 n + (if z ∣ 2^(padicValNat 2 n)+1 then 1 else 0)

-- Bound the binary exponent in the 257 branch after charging every simple
-- prime outside 1 modulo 16 at its exact successor valuation.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 257 →
      m.divisors.card + k.divisors.card +
        (∑ p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 257 ∧ ¬16 ∣ q-1),
          padicValNat 2 (p+1)) ≤ padicValNat 2 n + 1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1.H2 := by
  rintro hweight ⟨A,hA⟩
  refine ⟨A,?_⟩
  intro n hn hu he ha _
  apply hA n hn hu he ha
  intro m k hm hma hk hke
  have heven : Even (n.factorization 257) := ⟨n.factorization 257 / 2, by omega⟩
  have d₁ : 8 ∣ padicValNat 2 n := by omega
  have d₂ : 8 ∣ n.factorization 257 := by omega
  have b := hweight n 257 3 hn (by norm_num) (by decide) hu heven d₁ d₂ m k hm hma hk hke
  have c : (if 257 ∣ 2^(padicValNat 2 n)+1 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  exact b.trans (Nat.add_le_add_left c _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H2_R1
