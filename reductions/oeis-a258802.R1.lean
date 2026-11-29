import OMAStatements.S_oeis_a258802

/-!
# Reduction of A258802 (primes with a base in which every digit rearrangement is prime)

The primes `2` and `3` have no good base: in a base `b > p` they are one digit, and in bases
`2` and `3` the rearrangement `10` has value `1` (or the digits are `11`). Conversely, a prime
`p` with exactly two distinct digits `c, d` in base `b` is good as soon as the swapped number
`d + b c` is prime, since the only rearrangements of `[c, d]` are itself and `[d, c]`.
In base `p - 2` (digits `2, 1`) the swap is `2p - 3`, and in base `p - 3` (digits `3, 1`) it is
`3p - 8`. The primes `p >= 7` for which neither is prime remain; they are split by `p mod 4`,
and in each case it suffices to find a two-digit base with prime swap.
-/

namespace OMA.R_oeis_a258802_R1

open OMA.S_oeis_a258802

/-- Primes `p ≡ 1 (mod 4)` not covered by bases `p - 2`, `p - 3` have a two-digit base with a
prime swap. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 → ¬ (2 * p - 3).Prime →
    ¬ (3 * p - 8).Prime → ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
      p = c + b * d ∧ (d + b * c).Prime

/-- Primes `p ≡ 3 (mod 4)` not covered by bases `p - 2`, `p - 3` have a two-digit base with a
prime swap. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → ¬ (2 * p - 3).Prime →
    ¬ (3 * p - 8).Prime → ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
      p = c + b * d ∧ (d + b * c).Prime

theorem perm_pair {c d : ℕ} (l : List ℕ) (h : l.Perm [c, d]) : l = [c, d] ∨ l = [d, c] := by
  have hl := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hl
  · simp at hl
  · have hx : x ∈ [c, d] := h.subset (by simp)
    have hy : y ∈ [c, d] := h.subset (by simp)
    have hc : c ∈ [x, y] := h.symm.subset (by simp)
    have hd : d ∈ [x, y] := h.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hc hd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · simp at hl

theorem good_of_two (p b c d : ℕ) (hb : 2 ≤ b) (hc : c < b) (hd0 : 0 < d) (hdb : d < b)
    (hcd : c ≠ d) (hp : p = c + b * d) (hpp : p.Prime) (hs : (d + b * c).Prime) :
    GoodBase p b := by
  have hdig : Nat.digits b p = [c, d] := by
    rw [hp, Nat.digits_add b (by omega) c d hc (Or.inr hd0.ne'), Nat.digits_of_lt b d hd0.ne' hdb]
  refine ⟨hb, ?_, ?_⟩
  · rw [hdig]; exact ⟨c, by simp, d, by simp, hcd⟩
  · intro l hl
    rw [hdig] at hl
    rcases perm_pair l hl with rfl | rfl
    · simpa [Nat.ofDigits_cons, Nat.ofDigits_singleton, hp] using hpp
    · simpa [Nat.ofDigits_cons, Nat.ofDigits_singleton] using hs

theorem not_good_small (p b : ℕ) (hp : p = 2 ∨ p = 3) (h : GoodBase p b) : False := by
  obtain ⟨hb, ⟨u, hu, v, hv, huv⟩, hperm⟩ := h
  by_cases hbp : p < b
  · rw [Nat.digits_of_lt b p (by omega) hbp] at hu hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    exact huv (hu.trans hv.symm)
  · have : (p = 2 ∧ b = 2) ∨ (p = 3 ∧ b = 2) ∨ (p = 3 ∧ b = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hperm [1, 0] (by norm_num; exact List.Perm.swap 0 1 [])
      norm_num [Nat.ofDigits] at this
    · norm_num at hu hv
      exact huv (hu.trans hv.symm)
    · have := hperm [1, 0] (by norm_num; exact List.Perm.swap 0 1 [])
      norm_num [Nat.ofDigits] at this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258802.main := by
  intro h1 h2 p hp
  constructor
  · rintro ⟨b, hb⟩
    by_contra h5
    have h2le := hp.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with h | h | h
    · exact not_good_small p b (Or.inl h) hb
    · exact not_good_small p b (Or.inr h) hb
    · subst h; norm_num at hp
  · intro h5
    by_cases h23 : (2 * p - 3).Prime
    · exact ⟨p - 2, good_of_two p (p - 2) 2 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hp (by convert h23 using 1; omega)⟩
    by_cases h7 : p < 7
    · rcases (by omega : p = 5 ∨ p = 6) with h | h
      · subst h; norm_num at h23
      · subst h; norm_num at hp
    by_cases h38 : (3 * p - 8).Prime
    · exact ⟨p - 3, good_of_two p (p - 3) 3 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hp (by convert h38 using 1; omega)⟩
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have key : ∃ b c d : ℕ, 2 ≤ b ∧ c < b ∧ 0 < d ∧ d < b ∧ c ≠ d ∧
        p = c + b * d ∧ (d + b * c).Prime := by
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
      · exact h1 p hp (by omega) h h23 h38
      · exact h2 p hp (by omega) h h23 h38
    obtain ⟨b, c, d, hb, hc, hd0, hdb, hcd, hpe, hs⟩ := key
    exact ⟨b, good_of_two p b c d hb hc hd0 hdb hcd hpe hp hs⟩

end OMA.R_oeis_a258802_R1
