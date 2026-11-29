import Mathlib

/-!
# Prime order automorphisms of generalized quadrangles

Source: https://arxiv.org/abs/1809.05569
Credit: @max-otc

Claim: if Q is a thick finite generalized quadrangle of order (s,t) with s > t, s+1 prime, and Q has an
automorphism of order s+1, then s * ⌈⌈t^2/(s+1)⌉ * ((s+1)/t)⌉ ≤ t * (s+t).
Conventions: a GQ is given by a point type, a line type and an incidence relation. Thick means s ≥ 2 and t ≥ 2
(t ≥ 2 is stated, and s > t gives s ≥ 3). An automorphism is a pair of bijections on points and lines preserving
incidence, and its order is `orderOf` in the product group. Ceilings are computed in ℚ.
Not stated here: the dual case (t > s, t+1 prime, automorphism of order t+1), and the later corollaries
(the existence of n with t^2/(n+1) + t ≤ s+1 < t^2/n, and non-transitivity).
-/

namespace OMA.S_arxiv_1809_05569

/-- `IsGQ s t I`: the incidence relation `I` between points and lines is a generalized quadrangle of order (s,t). -/
def IsGQ (s t : ℕ) {P L : Type} (I : P → L → Prop) : Prop :=
  (∀ l : L, {p : P | I p l}.ncard = s + 1) ∧
  (∀ p : P, {l : L | I p l}.ncard = t + 1) ∧
  (∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m) ∧
  (∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m : L, I p m ∧ I q m)

theorem main : ∀ (s t : ℕ), t < s → 2 ≤ t → (s + 1).Prime →
    ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop), IsGQ s t I →
    ∀ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
      (∀ p l, I (σ p) (τ l) ↔ I p l) → orderOf (σ, τ) = s + 1 →
      s * ⌈(⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) * (((s : ℚ) + 1) / (t : ℚ))⌉₊ ≤ t * (s + t) := by
  sorry

end OMA.S_arxiv_1809_05569
