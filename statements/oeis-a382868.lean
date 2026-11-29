import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Insert

/-!
# Sycamore's greedy permutation and its ordered primes
Source: https://oeis.org/A382868 (David James Sycamore, April 2025)
Credit: @NOELOO6

Start at 1,2. Among the prime factors of the latest term that do
not divide its predecessor, use the least whenever one exists.
Otherwise allow any prime factor of the latest term. Select the least
unused positive multiple of an allowed prime. The state keeps all used
terms and the last two. The theorem asserts injectivity, occurrence of
exactly the positive integers, and increasing order of prime terms.
-/
namespace OMA.S_oeis_a382868
open Finset
noncomputable section

def newPrime (y x p : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ ¬p ∣ y

/-- If the difference of prime-factor sets is empty, every prime divisor is eligible. -/
def allowed (y x p : ℕ) : Prop :=
  p.Prime ∧ p ∣ x ∧ ∀ q, newPrime y x q → newPrime y x p ∧ p ≤ q

def candidate (s : Finset ℕ) (y x m : ℕ) : Prop :=
  1 < m ∧ m ∉ s ∧ ∃ p, allowed y x p ∧ p ∣ m

open Classical in
def pick (s : Finset ℕ) (y x : ℕ) : ℕ :=
  if h : ∃ m, candidate s y x m then Nat.find h else 0

/-- After n transitions the state holds the used numbers and the last two terms. -/
def state : ℕ → Finset ℕ × ℕ × ℕ
  | 0 => ({1,2},1,2)
  | n+1 =>
    let z := state n
    let m := pick z.1 z.2.1 z.2.2
    (insert m z.1,z.2.2,m)

def a : ℕ → ℕ
  | 0 => 1
  | n+1 => (state n).2.2

theorem main : (Function.Injective a ∧ ∀ m, (∃ i, a i=m) ↔ 0<m) ∧
    ∀ i j, i<j → (a i).Prime → (a j).Prime → a i<a j := by
  sorry

end
end OMA.S_oeis_a382868
