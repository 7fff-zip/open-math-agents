import Mathlib

/-!
# Small common primitive roots modulo two primes

Source: https://mathoverflow.net/questions/300694
Credit: @jarrettbranch

Z.-W. Sun asks: *For any distinct primes p and q, does there exist a positive integer g ≤ √(4pq+1)
which is a primitive root modulo p and also a primitive root modulo q?* (conjectured yes, 2017), and
moreover suggests that `√(4pq+1)` may be replaced by `√(pq)` unless `{p, q}` is one of 15 listed
pairs. (The generalization to `n` primes is not formalized.)

Conventions:
* `g` is a primitive root modulo the prime `p` when `(g : ZMod p)` has order `p - 1`.
* `g ≤ √m` is stated as `g^2 ≤ m`.
* `main` states both conjectures, as a conjunction.
-/

namespace OMA.S_mo_300694

/-- `g` is a primitive root modulo `p`. -/
def IsPrimRoot (g p : ℕ) : Prop := orderOf (g : ZMod p) = p - 1

/-- The 15 exceptional pairs for the `√(pq)` bound (with `p < q`). -/
def exceptions : Finset (ℕ × ℕ) :=
  {(2, 3), (2, 11), (2, 13), (2, 59), (2, 131), (2, 181), (3, 7), (3, 31), (3, 79), (3, 191),
    (3, 199), (5, 271), (7, 11), (7, 13), (7, 71)}

/-- The conjectures of mo-300694. -/
theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ 4 * p * q + 1 ∧ IsPrimRoot g p ∧ IsPrimRoot g q) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → (p, q) ∉ exceptions →
      ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ p * q ∧ IsPrimRoot g p ∧ IsPrimRoot g q) := by
  sorry

end OMA.S_mo_300694
