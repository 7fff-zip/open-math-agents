import OMAReductions.R_Erdos677_erdos_677_R1

/-!
# Erdős 677, lengths at least 5: split by a large prime in the upper block

Write `M(n, k) = lcm(n+1, …, n+k)`. Every prime factor of `M(n, k)` divides one of
`n+1, …, n+k`, so it is at most `n + k`. Hence if `M(m, k)` has a prime factor `p > n + k`
(for instance a prime in the upper block `m+1, …, m+k`), then `M(m, k) ≠ M(n, k)`.

* `H1` (proved): the case where `M(m, k)` has a prime factor larger than `n + k`.
* `H2` (open): the case where `M(m, k)` is `(n + k)`-smooth, i.e. all of `m+1, …, m+k` are
  built from primes up to `n + k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1

/-- A prime factor of the upper lcm beyond the lower block separates the two lcms. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → m ≥ n + k →
    (∃ p : ℕ, p.Prime ∧ n + k < p ∧ p ∣ Finset.lcmInterval m k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- The open case: the upper lcm is `(n + k)`-smooth. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → m ≥ n + k →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1.H4 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1.H4
  intro m n k hk hm
  by_cases hp : ∃ p : ℕ, p.Prime ∧ n + k < p ∧ p ∣ Finset.lcmInterval m k
  · exact h1 m n k hk hm hp
  · push_neg at hp
    exact h2 m n k hk hm (fun p pp hd => by
      by_contra hc
      push_neg at hc
      exact hp p pp hc hd)

end OMA.R_Erdos677_erdos_677_R1_H4_R1
