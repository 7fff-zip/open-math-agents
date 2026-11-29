import Mathlib

namespace OMA.S_mo_485389

/-- The first odd entry is followed by the listed odd entries, ending at the first visit to one. -/
def OddPath : ℕ → ℕ → List ℕ → Prop
  | 0, x, [] => x = 1
  | n + 1, x, y :: ys =>
    1 < x ∧ Odd x ∧ (∃ k : ℕ, 3 * x + 1 = 2 ^ k * y) ∧ OddPath n y ys
  | _, _, _ => False

/-- Prepend the odd predecessor obtained by reversing k halvings and one odd step. -/
def prepend (k : ℕ) (s : ℕ × List ℕ) : Option (ℕ × List ℕ) :=
  let m := 2 ^ k * s.1
  let x := (m - 1) / 3
  if m % 3 = 1 ∧ 1 < x ∧ x % 2 = 1 then some (x, s.1 :: s.2) else none

/-- The correction in the closed formula for an exponent list. -/
def correction (ks : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range ks.length, 2 ^ (ks.take i).sum * 3 ^ (ks.length - 1 - i)

theorem main :
    ∃ G : List ℕ → Option (ℕ × List ℕ),
      G [] = some (1, []) ∧
      (∀ k ks, G (k :: ks) = (G ks).bind (prepend k)) ∧
      (∀ (ks : List ℕ) (x : ℕ) (xs : List ℕ), G ks = some (x, xs) →
        3 ^ ks.length * x + correction ks = 2 ^ ks.sum) ∧
      ∀ (n x : ℕ) (xs : List ℕ), OddPath n x xs ↔
        ∃ ks : List ℕ, ks.length = n ∧ G ks = some (x, xs) := by
  sorry

end OMA.S_mo_485389
