import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

/-!
# For k = 4 every solution contains the primes 5 and 11

The balance is `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r` over a finite set `T` of primes above 3
that avoids 7, 17, 67, 83, 331, 661, with `p` a prime above 400, `p % 3 = 2` and `2 ≤ k ≤ 4`.

H1: for `k = 4` both 5 and 11 are members of `T`. H2 keeps the bound on `p` for `k = 4` with 5 and
11 present, H3 the bound for `k = 2, 3`.

Why 5 is forced (`k = 4`). If `5 ∉ T`, the members up to 127 lie in
{11, 23, 31, 43, 47, 53, 61, 71, 107, 127}, because every prime above 3 dividing some `r+1` is a
member and 7, 17 are excluded. For the members above 127 the leaf bound applies: their product of
`(r+1)/r` is at most the product of `(l+1)/(l-1)` over those `l > 127` with no child above 127, and
such an `l` has a child up to 127 (the parents of 31, 43, 61, 127 are at least 557, 257, 487, 761),
or `3 ∣ l+1` (limited by the 3-adic budget 7), or is a Mersenne prime. Exact rational arithmetic over
all 1024 small configurations gives a weight of at most 1.4517, below `(9/8)^4 = 1.6018`.

Why 11 is forced (`k = 4`, `5 ∈ T`). If `11 ∉ T`, the members up to 127 lie in
{5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127}. A member has one parent, so
at most one of 19, 29, 59, 79, 89 (parents of 5) and at most one of 37, 113 (parents of 19) occur.
One unit of the 3-adic budget sits on a prime factor of `2^p+1` above 800. A leaf `l > 127` either
has `3 ∣ l+1` (then `l ≥ 131`), or is a Mersenne prime with exponent at least 13, or has `3 ∤ l+1` and
a child `c ≤ 127`, and then `l` is at least
199, 151, 229, 463, 619, 739, 751, 211, 2713, 487, 283, 1459, 157, 1423, 1069, 1129, 2539 for
`c` = 5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127. Exact rational arithmetic
over the 3952 admissible small configurations gives a weight of at most 1.5838, below
`(9/8)^4 * 2^p/(2^p+1) > 1.6014`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R3

/-- For `k = 4` every solution contains 5 and 11. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) → 5 ∈ T ∧ 11 ∈ T

/-- The bound on `p` for `k = 4` with 5 and 11 present. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) → 5 ∈ T → 11 ∈ T → p ≤ B

/-- The bound on `p` for `k = 2, 3`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  rintro h1 ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨max B2 B3, fun p hp h400 h3 k hk2 hk4 T hT E => ?_⟩
  rcases Nat.lt_or_ge k 4 with hk | hk
  · exact le_trans (hB3 p hp h400 h3 k hk2 (by omega) T hT E) (le_max_right _ _)
  · have hk' : k = 4 := by omega
    subst hk'
    obtain ⟨h5, h11⟩ := h1 p hp h400 h3 T hT E
    exact le_trans (hB2 p hp h400 h3 T hT E h5 h11) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R3
