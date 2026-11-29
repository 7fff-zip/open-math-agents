import Mathlib

/-!
# Common primitive prime divisors of power differences

Source: https://mathoverflow.net/questions/91420
Credit: @marcusbuffett

For fixed p and n, the candidate primes divide p^n−1. For each candidate with p of order n, the two answers give explicit lists of residue classes for q modulo that prime.
-/

namespace OMA.S_mo_91420

def Primitive (ℓ n : ℕ) (a : ℕ → ℤ) : Prop :=
  (ℓ : ℤ) ∣ a n ∧ ∀ k, k < n → 0 < k → ¬ (ℓ : ℤ) ∣ a k

def Classes (p q ℓ n shift : ℕ) : Prop :=
  orderOf (p : ZMod ℓ) = n ∧ ∃ j < n, j.Coprime n ∧ (p : ZMod ℓ) ^ (j + shift) = q

theorem main :
    ∀ p q n : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q → 3 ≤ n →
      ∀ ℓ : ℕ, ℓ.Prime →
      ((Primitive ℓ n (fun k => (p : ℤ)^k - 1) ∧
        Primitive ℓ n (fun k => (q : ℤ)^k - 1)) ↔ Classes p q ℓ n 0) ∧
      ((Primitive ℓ n (fun k => (p : ℤ)^k - 1) ∧
        Primitive ℓ n (fun k => (p : ℤ)^k - (q : ℤ)^k)) ↔ Classes p q ℓ n 1) := by sorry

end OMA.S_mo_91420
