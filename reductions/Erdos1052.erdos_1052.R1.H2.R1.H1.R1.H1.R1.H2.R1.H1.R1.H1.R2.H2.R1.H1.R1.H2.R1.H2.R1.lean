import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-!
# Every solution contains the prime 5

Parent: the balance `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r` over a finite set `T` of primes
above 3 with `2 ≤ k ≤ 4`, for the solutions that contain one of 5, 11, 23, 47, 53.

H1 and H2 say that 5 itself always lies in `T` (H1 for `k = 3, 4`, H2 for `k = 2`). H3 keeps the
bound on `p` for the solutions with `5 ∈ T`.

Why 5 is forced. Suppose `5 ∉ T`. Every prime above 3 dividing some `r+1` lies in `T`, and 7 and 17
are excluded, so the members of `T` up to 127 lie in {11, 23, 31, 43, 47, 53, 61, 71, 107, 127}
(13 needs 7; 19, 29, 59, 79, 89, 109 need 5; 37, 113 need 19; 73 needs 37; 41, 97 need 7; 101 needs
17; 103 needs 13). Apply the leaf bound to the members above 127: their product of `(r+1)/r` is at
most the product of `(l+1)/(l-1)` over those `l > 127` none of whose children exceeds 127. Such an
`l` either has a child up to 127 (each small prime has one parent, and the parents of 31, 43, 61,
127 are at least 557, 257, 487, 761), or has `l+1 = 2^g * 3^b` with `b ≥ 1` (this uses the 3-adic
budget `2k-1`), or is a Mersenne prime with exponent at least 8 (factor at most 64/63 in total).
Multiplying the exact weights of the small members by these bounds gives at most 1.41 for `k = 3`
and 1.46 for `k = 4`, below `(9/8)^k * 2^p/(2^p+1)` (1.4238 and 1.6018). For `k = 2` the same
count needs the sharper facts that one unit of the 3-adic budget sits on a prime factor of
`2^p+1` and that a parent with `3 ∤ l+1` is larger; an exact rational computation gives at most
1.2481 against 1.2656.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-- For `k = 3, 4` every solution contains 5. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 3 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → 5 ∈ T

/-- For `k = 2` every solution contains 5. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*2)*9^2*(∏ r ∈ T, r) → 5 ∈ T

/-- The bound on `p` for the solutions that contain 5. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → 5 ∈ T → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  rintro h1 h2 ⟨B, hB⟩
  refine ⟨B, fun p hp h400 h3 k hk2 hk4 T hT E _ => ?_⟩
  have h5 : 5 ∈ T := by
    rcases Nat.lt_or_ge k 3 with hk | hk
    · have hk' : k = 2 := by omega
      subst hk'
      exact h2 p hp h400 h3 T hT E
    · exact h1 p hp h400 h3 k hk hk4 T hT E
  exact hB p hp h400 h3 k hk2 hk4 T hT E h5

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
