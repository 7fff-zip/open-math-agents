import OMAReductions.R_oeis_a109095_R1

/-!
# A109095, the open rest (R1.H2): split by a prime in the block `b + 1, …, N`

From `N! = a! · b!` we get `(b + 1)(b + 2)⋯N = a!` with `a ≤ b`. A prime `p` with `b < p ≤ N`
divides `N! = a! · b!`, hence `p ≤ a` or `p ≤ b`, both impossible. So the block `b + 1, …, N`
contains no prime (the Sylvester-type obstruction).

* `H1` (proved): there is no solution whose block `b + 1, …, N` contains a prime.
* `H2` (open): solutions whose block `b + 1, …, N` is prime-free.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a109095_R1_H2_R1

/-- A prime in `(b, N]` rules out `N! = a! · b!` with `a ≤ b`. -/
def H1 : Prop :=
  ∀ N a b : ℕ, 2 ≤ a → a < N → 2 ≤ b → b < N →
    Nat.factorial N = Nat.factorial a * Nat.factorial b → a ≤ b →
    ¬ ∃ p : ℕ, p.Prime ∧ b < p ∧ p ≤ N

/-- The open case: the block `b + 1, …, N` contains no prime. -/
def H2 : Prop :=
  ∀ N a b : ℕ, 2 ≤ a → a < N → 2 ≤ b → b < N →
    Nat.factorial N = Nat.factorial a * Nat.factorial b → a ≤ b → b + 2 ≤ N → N < 2 * b →
    (∀ p : ℕ, p.Prime → b < p → N < p) →
    N = 10 ∨ ∃ x : ℕ, N = Nat.factorial x

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a109095_R1.H2
  intro N a b ha haN hb hbN hf hab hbN2 hN2b
  apply h2 N a b ha haN hb hbN hf hab hbN2 hN2b
  intro p pp hbp
  by_contra hc
  push_neg at hc
  exact h1 N a b ha haN hb hbN hf hab ⟨p, pp, hbp, hc⟩

end OMA.R_oeis_a109095_R1_H2_R1
