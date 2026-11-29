import Mathlib

/-!
# OEIS A365179: orders of automorphism groups of finite groups, prime-power conjecture

Source: https://oeis.org/A365179

Credit: @max-otc

The sequence is a(1) = 2, and for n ≥ 2, a(n) = p^6 if p ≡ 2 (mod 3), and p^7 if p = 3 or p ≡ 1 (mod 3), where p = prime(n). The offset is 1.
The statement is the conjunction of Conjecture 1 (for n ≥ 1) and Conjecture 2 (for n ≥ 2).
Conjecture 1: a(n) is the least power p^k with k ≥ 1 such that some finite nontrivial group has an automorphism group of order p^k.
Conjecture 2: if |Aut(G)| = a(n) then |G| = a(n)/p, and for p ≡ 2 (mod 3) such G is unique up to isomorphism.
Groups range over Type (universe 0).
-/

namespace OMA.S_oeis_a365179

/-- The sequence A365179 with offset 1, where prime(n) is `Nat.nth Nat.Prime (n-1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 2
  else if Nat.nth Nat.Prime (n - 1) % 3 = 2 then (Nat.nth Nat.Prime (n - 1)) ^ 6
  else (Nat.nth Nat.Prime (n - 1)) ^ 7

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∃ (G : Type) (_ : Group G) (_ : Finite G), Nontrivial G ∧ Nat.card (MulAut G) = a n) ∧
      ∀ k : ℕ, 1 ≤ k → (Nat.nth Nat.Prime (n - 1)) ^ k < a n →
        ¬ ∃ (G : Type) (_ : Group G) (_ : Finite G), Nontrivial G ∧
          Nat.card (MulAut G) = (Nat.nth Nat.Prime (n - 1)) ^ k) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ (G : Type) [Group G] [Finite G], Nat.card (MulAut G) = a n →
        Nat.card G = a n / Nat.nth Nat.Prime (n - 1)) ∧
      (Nat.nth Nat.Prime (n - 1) % 3 = 2 →
        ∀ (G H : Type) [Group G] [Finite G] [Group H] [Finite H],
          Nat.card (MulAut G) = a n → Nat.card (MulAut H) = a n →
          Nonempty (G ≃* H))) := by
  sorry

end OMA.S_oeis_a365179
