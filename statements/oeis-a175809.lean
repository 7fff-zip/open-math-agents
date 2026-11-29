import Mathlib

/-!
# A175809: number of shortest common superstrings of binary representations of 1..n

Source: https://oeis.org/A175809

Credit: @max-otc

Claim (Scheuerle): a(2^n-3) = a(2^n-2) for n > 2; a(2^n-2) = a(2^n-1) = a(2^n) for n > 1; and a(2^n) = 2^(2^(n-1)-n) (A016031(n)) provided the shortest superstring length for 1..2^n is 2^n.
Conventions: offset 1; strings are List Bool, binary representations written MSB first without leading zeros; superstring means every representation is a contiguous sublist.
The third part is stated as a hypothesis-conditioned implication, for each n ≥ 1, with the hypothesis that the minimal length equals 2^n.
-/

namespace OMA.S_oeis_a175809

/-- Binary representation of k as a list of bits, most significant first. -/
def bin (k : ℕ) : List Bool := ((Nat.digits 2 k).reverse).map (fun d => decide (d = 1))

/-- `s` contains the binary representations of all k with 1 ≤ k ≤ n as contiguous sublists. -/
def IsSuper (n : ℕ) (s : List Bool) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → bin k <:+: s

/-- Length of a shortest common superstring of the binary representations of 1..n (A175808). -/
noncomputable def minLen (n : ℕ) : ℕ := sInf {L | ∃ s : List Bool, s.length = L ∧ IsSuper n s}

/-- Number of shortest common superstrings (A175809). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {s : List Bool | s.length = minLen n ∧ IsSuper n s}

theorem main :
    (∀ n : ℕ, 3 ≤ n → a (2 ^ n - 3) = a (2 ^ n - 2)) ∧
    (∀ n : ℕ, 2 ≤ n → a (2 ^ n - 2) = a (2 ^ n - 1) ∧ a (2 ^ n - 1) = a (2 ^ n)) ∧
    (∀ n : ℕ, 1 ≤ n → minLen (2 ^ n) = 2 ^ n → a (2 ^ n) = 2 ^ (2 ^ (n - 1) - n)) := by
  sorry

end OMA.S_oeis_a175809
