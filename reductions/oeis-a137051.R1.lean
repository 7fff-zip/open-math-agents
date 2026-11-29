import OMAStatements.S_oeis_a137051

/-!
# Distinct digits in simultaneous squares
Split the restricted-digit conjecture by the number of distinct digits in the
square and its square. H1 is accessible by lifting square-root residues seven
decimal positions. H2 and H3 retain the two larger digit alphabets.
-/
namespace OMA.R_oeis_a137051_R1
open OMA.S_oeis_a137051

/-- Classify the pairs with at most three distinct digits on each side. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → UsesDigits (r^2) → UsesDigits (r^4) →
  (Nat.digits 10 (r^2)).toFinset.card ≤ 3 → (Nat.digits 10 (r^4)).toFinset.card ≤ 3 →
  r=1 ∨ r=3

/-- Four or more distinct digits in the square. -/
def H2 : Prop := ∀ r : ℕ, 0 < r → UsesDigits (r^2) →
  4 ≤ (Nat.digits 10 (r^2)).toFinset.card → ¬ UsesDigits (r^4)

/-- At most three distinct digits in the square, with four or more in its square. -/
def H3 : Prop := ∀ r : ℕ, 0 < r → UsesDigits (r^2) → UsesDigits (r^4) →
  (Nat.digits 10 (r^2)).toFinset.card ≤ 3 → 4 ≤ (Nat.digits 10 (r^4)).toFinset.card → r=21

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a137051.main := by
  intro small many mixed
  ext m
  constructor
  · rintro ⟨⟨hm,hmD,hsD⟩,r,hr⟩
    rw [← sq] at hr
    subst m
    have hpos : 0 < r := by by_contra! hz; interval_cases r; simp at hm
    have h4 : UsesDigits (r^4) := by convert hsD using 1 <;> ring
    have h3 : (Nat.digits 10 (r^2)).toFinset.card ≤ 3 := by
      by_contra! h
      exact many r hpos hmD h h4
    by_cases hc : (Nat.digits 10 (r^4)).toFinset.card ≤ 3
    · rcases small r hpos hmD h4 h3 hc with rfl|rfl <;> decide
    · have := mixed r hpos hmD h4 h3 (by omega)
      subst r; decide
  · intro h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨⟨by decide,by unfold UsesDigits; decide,by unfold UsesDigits; decide⟩,1,rfl⟩
    · exact ⟨⟨by decide,by unfold UsesDigits; decide,by unfold UsesDigits; decide⟩,3,rfl⟩
    · exact ⟨⟨by decide,by unfold UsesDigits; decide,by unfold UsesDigits; decide⟩,21,rfl⟩
end OMA.R_oeis_a137051_R1
