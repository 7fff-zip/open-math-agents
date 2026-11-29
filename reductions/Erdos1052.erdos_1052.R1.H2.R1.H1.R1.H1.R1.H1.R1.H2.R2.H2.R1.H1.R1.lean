import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! For the residual balance with odd core 73359, isolate the small odd
divisors of the binary exponent. After removing the forced primes for
each seed, only the odd core 143 remains. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ a : ℕ, Odd a → 262 ≤ a → (¬27∣a ∧ ¬121∣a ∧ ¬169∣a) →
    ∀ Q : Finset ℕ, (∀ q∈Q, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547} : Finset ℕ)) →
    (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q) →
    a.divisors.card≤6 ∧ ¬9∣a ∧ ¬11∣a ∧ ¬13∣a

def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a → a.divisors.card ≤ 6 → ¬9∣a → ¬11∣a → ¬13∣a → ¬5 ∣ 2^a+1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a % (2*d) ≠ d) →
    (a % 2 = 1 → (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1) →
      (2^a+1)*131072*∏ p ∈ Q,(p+1) = 2^(a+1)*73359*∏ p ∈ Q,p → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Even a → ¬5 ∣ 2^a+1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a % (2*d) ≠ d) →
    (a % 2 = 1 → (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1) →
      (2^a+1)*131072*∏ p ∈ Q,(p+1) = 2^(a+1)*73359*∏ p ∈ Q,p → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  rintro structureH ⟨A,odds⟩ ⟨B,evens⟩
  refine ⟨max A B,?_⟩
  intro a large five sieve shifts cap Q good bal
  rcases Nat.even_or_odd a with even|odd
  · exact (evens a large even five sieve shifts cap Q good bal).trans (le_max_right ..)
  have mod2 := Nat.odd_iff.mp odd
  have n27 := sieve 27 (by decide) (by decide) (by decide)
  have n121 := sieve 121 (by decide) (by decide) (by decide)
  have n169 := sieve 169 (by decide) (by decide) (by decide)
  have avoid : ¬27∣a ∧ ¬121∣a ∧ ¬169∣a := by omega
  obtain ⟨count,n9,n11,n13⟩ := structureH a odd large avoid Q (fun q m => ⟨(good q m).1,(good q m).2.1⟩) bal
  exact (odds a large odd count n9 n11 n13 five sieve shifts cap Q good bal).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
