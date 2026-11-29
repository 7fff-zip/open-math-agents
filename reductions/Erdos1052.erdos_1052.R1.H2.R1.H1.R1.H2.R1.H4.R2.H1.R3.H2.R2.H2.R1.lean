import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2
import Mathlib.NumberTheory.Primorial

-- Credit: @tctx. The canonical supply tree uses the unitary balance of
-- @adammcarter and adapts the ordinary descendants of @VestigeClub.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R1

/-- Bounding the smaller prime in every pair at the source and at reachable
shifts gives an effective bound for the prime index. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) → ∀ l : ℕ, l.Prime → l∣padicValNat 2 n/8 →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
    let F := (256^l+1)/257
    (∀ r∈P, ∀ q∈P, r∣F → q∣F → r<q → r≤K) →
    (∀ u∈P, u∣F → ∀ p : ℕ,
      Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) u p →
      ∀ r∈P, ∀ q∈P, r∣p+1 → q∣p+1 → r<q → r≤K) →
    8*l≤3*(257^(n.factorization 257)*primorial K)*(257^(n.factorization 257)*primorial K)

/-- For bounded repeat exponent, bound the smaller of any two ordinary
prime factors of the prime-index quotient. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) →
    n.factorization 257≤E → ∀ l : ℕ, l.Prime → l∣padicValNat 2 n/8 →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
    let F := (256^l+1)/257
    ∀ r∈P, ∀ q∈P, r∣F → q∣F → r<q → r≤K

/-- For bounded repeat exponent, bound the smaller of any two ordinary
factors of a shift reachable from a root of the prime-index quotient. -/
def H3 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) →
    n.factorization 257≤E → ∀ l : ℕ, l.Prime → l∣padicValNat 2 n/8 →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
    let F := (256^l+1)/257
    ∀ u∈P, u∣F → ∀ p : ℕ,
      Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) u p →
      ∀ r∈P, ∀ q∈P, r∣p+1 → q∣p+1 → r<q → r≤K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2.H2 := by
  intro quantitative sources shifts E
  obtain ⟨A,ha⟩ := sources E
  obtain ⟨B,hb⟩ := shifts E
  let K := max A B
  let T := 257^E*primorial K
  refine ⟨3*T*T,?_⟩
  intro n hn sole ha16 even he l hl dl
  have source := ha n hn sole ha16 even he l hl dl
  have shift := hb n hn sole ha16 even he l hl dl
  have bound := quantitative K n hn sole ha16 even l hl dl
    (fun r hr q hq dr dq lt => (source r hr q hq dr dq lt).trans (le_max_left _ _))
    (fun u hu du p path r hr q hq dr dq lt =>
      (shift u hu du p path r hr q hq dr dq lt).trans (le_max_right _ _))
  have cmp : 257^(n.factorization 257)*primorial K≤T :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
  exact Nat.le_trans (by omega : l≤8*l) (Nat.le_trans bound (Nat.mul_le_mul (Nat.mul_le_mul_left 3 cmp) cmp))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R1
