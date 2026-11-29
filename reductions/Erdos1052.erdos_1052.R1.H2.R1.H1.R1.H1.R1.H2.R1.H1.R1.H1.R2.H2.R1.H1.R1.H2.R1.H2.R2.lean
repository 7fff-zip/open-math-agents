import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-!
# For k = 3 every solution contains 5 and one of 11, 19, 23

Parent: the bound on `p` for the solutions of `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r`
(`T` a finite set of primes above 3 avoiding 7, 17, 67, 83, 331, 661; `p` a prime above 400 with
`p % 3 = 2`; `2 ≤ k ≤ 4`) that contain one of 5, 11, 23, 47, 53.

H1: for `k = 3` every solution contains 5, and also 11 or 19 or 23. H2 keeps the bound for `k = 3`
with these members, H3 the bound for `k = 2` and `k = 4`.

Why 5 is forced (`k = 3`). If `5 ∉ T`, the members up to 127 lie in
{11, 23, 31, 43, 47, 53, 61, 71, 107, 127}; the leaf bound for the members above 127 and exact
rational arithmetic over all 1024 small configurations give a weight of at most 1.4070, below
`(9/8)^3 = 1.4238`.

Why one of 11, 19, 23 is forced (`k = 3`, `5 ∈ T`). If all three are absent, the members up to 127
lie in {5, 29, 31, 47, 53, 59, 61, 71, 79, 89, 107, 127} (13, 41, 97 need 7; 37, 113 need 19; 43, 109
need 11; 73 needs 37; 101 needs 17; 103 needs 13). At most one of 29, 59, 79, 89 (parents of 5)
occurs. The 3-adic budget is 5; one unit sits on a prime factor of `2^p+1` above 800. A leaf
`l > 127` either has `3 ∣ l+1` (then `l ≥ 131`), or is a Mersenne prime with exponent at least 13,
or has `3 ∤ l+1` and a child `c ≤ 127`, and then `l` is at least
199, 463, 619, 751, 211, 2713, 487, 283, 157, 1423, 1069, 2539 for
`c` = 5, 29, 31, 47, 53, 59, 61, 71, 79, 89, 107, 127. Exact rational arithmetic over the 160
admissible small configurations gives a weight of at most 1.3849, below
`(9/8)^3 * 2^p/(2^p+1) > 1.4234`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2

/-- For `k = 3` every solution contains 5 and one of 11, 19, 23. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*3)*9^3*(∏ r ∈ T, r) →
    5 ∈ T ∧ (11 ∈ T ∨ 19 ∈ T ∨ 23 ∈ T)

/-- The bound on `p` for `k = 3` with these members. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*3)*9^3*(∏ r ∈ T, r) →
    5 ∈ T → (11 ∈ T ∨ 19 ∈ T ∨ 23 ∈ T) → p ≤ B

/-- The bound on `p` for `k = 2` and `k = 4`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 → k ≠ 3 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) →
    (5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T ∨ 53 ∈ T) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  rintro h1 ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨max B2 B3, fun p hp h400 h3 k hk2 hk4 T hT E hsmall => ?_⟩
  by_cases hk : k = 3
  · subst hk
    obtain ⟨h5, hor⟩ := h1 p hp h400 h3 T hT E
    exact le_trans (hB2 p hp h400 h3 T hT E h5 hor) (le_max_left _ _)
  · exact le_trans (hB3 p hp h400 h3 k hk2 hk4 hk T hT E hsmall) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2
