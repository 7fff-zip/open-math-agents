import Mathlib

/-!
# A251716: conjecture on A098550 being a permutation

Source: https://oeis.org/A251716
Credit: @max-otc

Claim: A098550 (Yellowstone sequence, offset 1) is a permutation of the positive integers
iff every integer m > 1 occurs exactly once in the array T(n,k) of A251716, where T(n,k) is the
position in A098550 of the k-th multiple of prime(n) (n, k ≥ 1).
Conventions: a is defined by list recursion; T uses Nat.nth on the set of positions i ≥ 1 with
prime(n) dividing a i (junk value 0 if the set is finite, which never equals m > 1).
Not stated here: the array's antidiagonal reading order.
-/

namespace OMA.S_oeis_a251716

/-- Next term, given the list of previous terms in reverse order (head = latest). -/
noncomputable def step (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1
  else sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ Nat.Coprime x (l.getD 0 0) ∧ ¬ Nat.Coprime x (l.getD 1 0)}

/-- The first k terms of A098550, latest first. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | k + 1 => step (build k) :: build k

/-- A098550 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build n).getD 0 0

/-- A251716 array: position in A098550 of the k-th multiple of prime(n), n,k ≥ 1. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.nth (fun i => 1 ≤ i ∧ Nat.nth Nat.Prime (n - 1) ∣ a i) (k - 1)

theorem main :
    (∀ m : ℕ, 1 ≤ m → ∃! i : ℕ, 1 ≤ i ∧ a i = m) ↔
    (∀ m : ℕ, 2 ≤ m → ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ T p.1 p.2 = m) := by
  sorry

end OMA.S_oeis_a251716
