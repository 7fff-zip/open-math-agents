import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

/-!
# The case k = 2 has no solution

The balance is `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r` over a finite set `T` of primes above 3
that avoids 7, 17, 67, 83, 331, 661, with `p` a prime above 400 and `2 ≤ k ≤ 4`.

H1: for `k = 2` there is no solution at all. For `k = 2` the balance reads
`(2^p+1) * ∏ (r+1) = 2^(p-6) * 3^4 * ∏ r`. This is exactly the balance of the sibling step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1`, whose proof (pull request
66948) shows by a certified frontier search that it has no solution for any odd exponent `d ≥ 19`;
the conditions on `d` there are used only to exclude `d = 15` and `d = 17`. A prime `p > 400` is
such an exponent, so H1 follows from that search without change. An independent exact-rational run
of the same kind of search with the lower bound `p ≥ 401` also ends: all 53568 branches die before
scan position `2^50`.

H2 keeps the bound on `p` for `k = 3` and `k = 4`. The same search does not end quickly there
(more than six million states for `k = 3`), so these cases stay open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R2

/-- For `k = 2` the balance has no solution. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*2)*9^2*(∏ r ∈ T, r) → False

/-- The bound on `p` for `k = 3` and `k = 4`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 3 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  rintro h1 ⟨B, hB⟩
  refine ⟨B, fun p hp h400 h3 k hk2 hk4 T hT E => ?_⟩
  rcases Nat.lt_or_ge k 3 with hk | hk
  · have hk' : k = 2 := by omega
    subst hk'
    exact (h1 p hp h400 h3 T hT E).elim
  · exact hB p hp h400 h3 k hk hk4 T hT E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R2
