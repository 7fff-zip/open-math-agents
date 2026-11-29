import Mathlib

/-!
# A147302: Numbers k where records occur in the expression log(k) / log(A147298(k)).

Source: https://oeis.org/A147302
Credit: @Aryan-Poonacha

For a fixed sum c, A147298 minimizes the radical over positive coprime
splits a + (c-a). Coprimality of a with c is equivalent to coprimality
with c-a. A147302 starts at 2, so its search includes the split 1+1.
-/

namespace OMA.S_oeis_a147302

def splits (c : ℕ) : Set ℕ :=
  {a | 0 < a ∧ a < c ∧ a.Coprime (c - a)}

noncomputable def radAt (c a : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (a * (c - a) * c)

noncomputable def merit (c r : ℕ) : ℝ := Real.log c / Real.log r

noncomputable def sequenceScore (c : ℕ) : ℝ :=
  merit c (sInf (radAt c '' splits c))

theorem main : ∀ c : ℕ, 2 ≤ c →
    ((∀ t : ℕ, 2 ≤ t → t < c → sequenceScore t < sequenceScore c) ↔
      ∃ a ∈ splits c,
        (∀ x ∈ splits c, merit c (radAt c x) ≤ merit c (radAt c a)) ∧
        ∀ t : ℕ, 2 ≤ t → t < c → ∀ x ∈ splits t,
          merit t (radAt t x) < merit c (radAt c a)) := by
  sorry

end OMA.S_oeis_a147302
