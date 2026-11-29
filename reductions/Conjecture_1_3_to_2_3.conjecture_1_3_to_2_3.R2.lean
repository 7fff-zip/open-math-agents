import FormalConjectures.Wikipedia.conjecture_1_3_to_2_3

/-!
# The 1/3–2/3 conjecture: split off posets with an automorphism swapping two elements

If an order automorphism `φ` of `P` swaps two distinct elements `x` and `y`, then precomposing
with `φ` is a bijection between the linear extensions that put `x` before `y` and those that put
`y` before `x`. So `x` precedes `y` in exactly half of the linear extensions, and the pair
`(x, y)` is balanced with probability `1/2` (this covers, for instance, every poset with two
incomparable "twins", elements with the same strict up-set and down-set). H1 is this symmetric
case; H2 is the remaining problem for posets in which no automorphism swaps two distinct
elements.
-/

-- Credit: @dogaozden

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2

/-- Posets with an order automorphism swapping two distinct elements. -/
def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (swap : ∃ (φ : P ≃o P) (x y : P), x ≠ y ∧ φ x = y ∧ φ y = x)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

/-- The open part: posets in which no order automorphism swaps two distinct elements. -/
def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (no_swap : ∀ (φ : P ≃o P) (x y : P), φ x = y → φ y = x → x = y)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → type_of% @Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3 := by
  intro h1 h2 P hfin hpo not_total total_ext total_ext_def
  by_cases hs : ∃ (φ : P ≃o P) (x y : P), x ≠ y ∧ φ x = y ∧ φ y = x
  · exact h1 P not_total hs total_ext total_ext_def
  · refine h2 P not_total (fun φ x y hx hy => ?_) total_ext total_ext_def
    by_contra hne
    exact hs ⟨φ, x, y, hne, hx, hy⟩

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2
