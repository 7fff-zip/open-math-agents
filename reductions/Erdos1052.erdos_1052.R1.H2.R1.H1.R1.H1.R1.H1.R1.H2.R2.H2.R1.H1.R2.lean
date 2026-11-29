import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! Large proper divisors and the residual odd core 73359.
Every composite odd exponent is bounded once the first hypothesis holds.
The second hypothesis deals with even exponents and primes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2
open Finset

def H1 : Prop :=
  ∀ a b : ℕ, Odd a → 257 < b → b ∣ a →
    ∀ Q : Finset ℕ, (∀ q∈Q, q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547} : Finset ℕ)) →
    (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q) → a=b

def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → (Even a ∨ a.Prime) → ¬5 ∣ 2^a+1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a % (2*d) ≠ d) →
    (a % 2 = 1 → (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1) →
      (2^a+1)*131072*∏ p ∈ Q,(p+1) = 2^(a+1)*73359*∏ p ∈ Q,p → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  rintro divisor ⟨A,bound⟩
  refine ⟨max A (257*257),?_⟩
  intro a large five sieve shifts cap Q good eq
  by_cases special : Even a ∨ a.Prime
  · exact (bound a large special five sieve shifts cap Q good eq).trans (le_max_left ..)
  have odd := Nat.not_even_iff_odd.mp (fun he => special (Or.inl he))
  obtain ⟨x,y,lx,ly,xy⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤a)).mp
    (fun hp => special (Or.inr hp))
  have limit (b : ℕ) (ba : b∣a) (lt : b<a) : b≤257 := by
    by_contra! big
    exact lt.ne' (divisor a b odd big ba Q (fun q m => ⟨(good q m).1,(good q m).2.1⟩) eq)
  have ux := limit x (xy ▸ dvd_mul_right x y) lx
  have uy := limit y (xy ▸ dvd_mul_left y x) ly
  exact (xy ▸ Nat.mul_le_mul ux uy).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2
