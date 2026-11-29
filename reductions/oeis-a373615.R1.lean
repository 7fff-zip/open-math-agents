import OMAStatements.S_oeis_a373615

namespace OMA.R_oeis_a373615_R1

open OMA.S_oeis_a373615 Finset

-- Prime multiplication case of the Stewart--Sierpinski practical-number criterion.
-- Stewart (1954), Sierpinski (1955).
def H1 : Prop :=
  ∀ c q : ℕ, IsPractical c → q.Prime →
    q ≤ (∑ d ∈ c.divisors, d) + 1 → IsPractical (c * q)

-- The remaining arithmetic covering problem: find a polygonal summand and
-- a prime-factor chain satisfying explicit divisor-sum inequalities.
def H2 : Prop :=
  ∀ n : ℕ, 105712 < n → ∃ k : ℕ, ∃ fs : List ℕ,
    fs.prod + polygonal k = n ∧
    ∀ i (hi : i < fs.length),
      (fs[i]).Prime ∧
      fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1

-- A finite certificate: each possible remainder at the proposed exception
-- has a gap among sums of its small divisors.
def H3 : Prop :=
  ∀ k : ℕ, k < 154 → ∃ m : ℕ,
    m ≤ 105712 - polygonal k ∧
    (∑ d ∈ (range (m + 1)).filter (· ∣ 105712 - polygonal k), d) < m

lemma practical_one : IsPractical 1 := by
  refine ⟨by omega, ?_⟩
  intro m hm
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma chain_practical (h : H1) (fs : List ℕ)
    (hfs : ∀ i (hi : i < fs.length),
      (fs[i]).Prime ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) :
    IsPractical fs.prod := by
  have pref : ∀ i, i ≤ fs.length → IsPractical (fs.take i).prod := by
    intro i
    induction i with
    | zero => simpa using practical_one
    | succ i ih =>
      intro hi
      have hi' : i < fs.length := by omega
      have step := h (fs.take i).prod fs[i] (ih (by omega))
        (hfs i hi').1 (hfs i hi').2
      rw [List.prod_take_succ fs i hi']
      exact step
  simpa using pref fs.length le_rfl

lemma exception_from_gaps (h : H3) : ¬ IsRepresentable 105712 := by
  rintro ⟨p, k, hp, he⟩
  have hk : k < 154 := by
    by_contra! hk
    have hmul := Nat.mul_le_mul hk (show 1379 ≤ 9 * k - 7 by omega)
    unfold polygonal at he
    omega
  obtain ⟨m, hm, hgap⟩ := h k hk
  rw [show 105712 - polygonal k = p by omega] at hm hgap
  obtain ⟨s, hs, hsum⟩ := hp.2 m hm
  apply hgap.not_ge
  rw [← hsum]
  apply sum_le_sum_of_subset
  intro d hd
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (hsum ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd)),
    Nat.dvd_of_mem_divisors (hs hd)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373615.main := by
  intro h1 h2 h3
  refine ⟨⟨by omega, exception_from_gaps h3⟩, ?_⟩
  intro n hn
  by_contra! hlarge
  obtain ⟨k, fs, he, hfs⟩ := h2 n hlarge
  exact hn.2 ⟨fs.prod, k, chain_practical h1 fs hfs, he⟩

end OMA.R_oeis_a373615_R1
