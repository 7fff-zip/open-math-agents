import FormalConjectures.OEIS.«145355»

/-!
# One-sided integer square gaps for A145355

Alexander R. Povolotsky posed the factorial-square questions in the OEIS entry.
The two hypotheses concern integral squares on opposite sides of a factorial.
Their scales are linear in the putative square root. This makes explicit the
scale at which a one-sided Diophantine estimate would imply boundedness of
the rounded sequence. Prepared by @astrobiopunk with OpenAI Codex.
-/

namespace OMA.R_OeisA145355_conjecture_R1

/-- Uniform lower separation from integral squares below the factorial. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ r : ℤ, r ^ 2 < (n.factorial : ℤ) →
    r ≤ (L : ℤ) * ((n.factorial : ℤ) - r ^ 2)

/-- Uniform lower separation from integral squares above the factorial. -/
def H2 : Prop :=
  ∃ U : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ r : ℤ, (n.factorial : ℤ) < r ^ 2 →
    r ≤ (U : ℤ) * (r ^ 2 - (n.factorial : ℤ))

theorem main : H1 → H2 → type_of% @OeisA145355.conjecture := by
  intro lower upper
  obtain ⟨L, below⟩ := lower
  obtain ⟨U, above⟩ := upper
  let K := max L U
  refine ⟨K, ?_⟩
  intro n hn
  let r := round (Real.sqrt (n.factorial : ℝ))
  let t : ℝ := (r : ℝ) / |(r : ℝ) ^ 2 - (n.factorial : ℝ)|
  change (round t).toNat ≤ K
  have ratio : t ≤ (K : ℝ) := by
    rcases lt_trichotomy (r ^ 2) (n.factorial : ℤ) with h | h | h
    · have gap : (r : ℝ) ^ 2 < (n.factorial : ℝ) := by exact_mod_cast h
      have bound : (r : ℝ) ≤ (L : ℝ) * ((n.factorial : ℝ) - (r : ℝ) ^ 2) := by
        exact_mod_cast below n hn r h
      have hL : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_max_left L U
      dsimp only [t]
      rw [abs_of_neg (sub_neg.mpr gap), neg_sub]
      exact le_trans ((div_le_iff₀ (sub_pos.mpr gap)).mpr bound) hL
    · have eq : (r : ℝ) ^ 2 = (n.factorial : ℝ) := by exact_mod_cast h
      simp [t, eq]
    · have gap : (n.factorial : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast h
      have bound : (r : ℝ) ≤ (U : ℝ) * ((r : ℝ) ^ 2 - (n.factorial : ℝ)) := by
        exact_mod_cast above n hn r h
      have hU : (U : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_max_right L U
      dsimp only [t]
      rw [abs_of_pos (sub_pos.mpr gap)]
      exact le_trans ((div_le_iff₀ (sub_pos.mpr gap)).mpr bound) hU
  have hr : round t ≤ (K : ℤ) := by
    by_contra! greater
    have succ : (K : ℤ) + 1 ≤ round t := by omega
    have hr' : (K : ℝ) + 1 ≤ (round t : ℝ) := by exact_mod_cast succ
    linarith [round_le_add_half t]
  omega

end OMA.R_OeisA145355_conjecture_R1
