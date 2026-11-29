import OMAStatements.S_oeis_a401848

-- Reduction oeis-a401848.R1 of A401848: Trajectory of 30 under the map x -> x^(omega(x)-1) + 1, where omega(x) is the number of distinct prime divisors of x.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * omega(x) = 1 (prime powers): f(x) = x^0 + 1 = 2, one step.
-- * omega(x) = 2: f(x) = x + 1, so the orbit walks up through consecutive integers.
--   Such a walk cannot stay at omega = 2 forever: it reaches the next prime p > k
--   (Euclid), where f(p) = 2. So every start reaches 2 unless the walk first
--   meets a number with at least three distinct prime factors.
-- * Hence every start k >= 2 reaches 2 once all starts with omega >= 3 do.
-- Left open: starts with exactly three distinct prime factors, where f(x) = x^2 + 1 (H1),
-- and starts with at least four (H2).

namespace OMA.R_oeis_a401848_R1

/-- Every orbit starting at a number with exactly three distinct prime factors reaches `2`. -/
def H1 : Prop :=
  ∀ x : ℕ, x.primeFactors.card = 3 → ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] x = 2

/-- Every orbit starting at a number with at least four distinct prime factors reaches `2`. -/
def H2 : Prop :=
  ∀ x : ℕ, 4 ≤ x.primeFactors.card → ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] x = 2

lemma f_of_card_le_one (x : ℕ) (h : x.primeFactors.card ≤ 1) :
    OMA.S_oeis_a401848.f x = 2 := by
  unfold OMA.S_oeis_a401848.f
  have h0 : x.primeFactors.card - 1 = 0 := by omega
  rw [h0, pow_zero]

lemma f_of_card_two (x : ℕ) (h : x.primeFactors.card = 2) :
    OMA.S_oeis_a401848.f x = x + 1 := by
  unfold OMA.S_oeis_a401848.f
  rw [h]
  simp

lemma reach_of_reach_f (x : ℕ)
    (h : ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] (OMA.S_oeis_a401848.f x) = 2) :
    ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] x = 2 := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

lemma reach_of_card_le_one (x : ℕ) (h : x.primeFactors.card ≤ 1) :
    ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] x = 2 :=
  ⟨1, by rw [Function.iterate_one]; exact f_of_card_le_one x h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401848.main := by
  intro h1 h2 k _hk
  have G : ∀ x : ℕ, 3 ≤ x.primeFactors.card →
      ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] x = 2 := by
    intro x hx
    rcases Nat.lt_or_ge x.primeFactors.card 4 with h | h
    · exact h1 x (by omega)
    · exact h2 x h
  obtain ⟨p, _hkp, hp⟩ := Nat.exists_infinite_primes k
  have key : ∀ d x : ℕ, x + d = p → ∃ m : ℕ, OMA.S_oeis_a401848.f^[m] x = 2 := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have hxp : x = p := by omega
      subst hxp
      exact reach_of_card_le_one x (by rw [hp.primeFactors, Finset.card_singleton])
    | succ d ih =>
      intro x hx
      rcases Nat.lt_or_ge x.primeFactors.card 2 with h | h
      · exact reach_of_card_le_one x (by omega)
      rcases Nat.lt_or_ge x.primeFactors.card 3 with h' | h'
      · apply reach_of_reach_f
        rw [f_of_card_two x (by omega)]
        exact ih (x + 1) (by omega)
      · exact G x h'
  exact key (p - k) k (by omega)

end OMA.R_oeis_a401848_R1
