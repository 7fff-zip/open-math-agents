import Mathlib

/-!
# No primitive formally dual pairs in cyclic groups beyond the trivial and TITO configurations

Source: https://arxiv.org/abs/1804.06328
Credit: Sudharsan Rajendiran

S. Li, A. Pott and R. Schüler, Formal Duality in Finite Abelian Groups (arXiv 1804.06328). The main
conjecture (Conjecture 1, due to Cohn, Kumar and Schürmann): there exists no primitive formally
dual pair in cyclic groups, except the trivial configuration (`S = T = {1}` in the trivial group)
and the TITO configuration (`S = T = {1, g}` in `ℤ₄`).

Definitions (Definitions 2.1, 2.5, 2.6, 2.7 of the paper), for `G = ℤ_N` identified with its
character group via `y ↦ χ_y`, `χ_y(x) = exp(2π i x y / N)` (Proposition 2.9: the choice of
the identification does not matter):
* `ν_T(y) = |{(t₁, t₂) ∈ T × T : y = t₁ - t₂}|`;
* nonempty `S, T ⊆ ℤ_N` form a formally dual pair if `|χ_y(S)|^2 = |S|^2 ν_T(y) / |T|` for every
  `y`, where `χ_y(S) = Σ_{s ∈ S} χ_y(s)`; we multiply by `|T|`;
* `S` is primitive if it is not contained in a coset of a proper subgroup and is not a union of
  cosets of a nontrivial subgroup; a pair is primitive if both sets are primitive.

We state the conjecture as: if `ℤ_N` (`N ≥ 1`) contains a primitive formally dual pair then
`N = 1` or `N = 4`, and for `N = 4` both sets have two elements (as in the TITO configuration).
-/

namespace OMA.S_arxiv_1804_06328

/-- The character `χ_y` of `ℤ_N` evaluated at `x`: `exp(2π i x y / N)`. -/
noncomputable def chi (N : ℕ) (y x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val * y.val : ℕ) : ℂ) / (N : ℂ))

/-- The weight enumerator `ν_T(y)`: the number of pairs `(t₁, t₂) ∈ T × T` with `y = t₁ - t₂`. -/
def nu {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (y : ZMod N) : ℕ :=
  ((T ×ˢ T).filter fun p => y = p.1 - p.2).card

/-- `S` and `T` form a formally dual pair in `ℤ_N` (Definition 2.7). -/
def IsFormallyDual {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧
    ∀ y : ZMod N, (T.card : ℝ) * ‖∑ s ∈ S, chi N y s‖ ^ 2 = (S.card : ℝ) ^ 2 * (nu T y : ℝ)

/-- `S` is a primitive subset of `ℤ_N`: not contained in a coset of a proper subgroup, and not a
union of cosets of a nontrivial subgroup. -/
def IsPrimitive {N : ℕ} (S : Finset (ZMod N)) : Prop :=
  (∀ H : AddSubgroup (ZMod N), H ≠ ⊤ → ∀ g : ZMod N, ¬ ∀ s ∈ S, s - g ∈ H) ∧
    ∀ H : AddSubgroup (ZMod N), H ≠ ⊥ → ¬ ∀ s ∈ S, ∀ h ∈ H, s + h ∈ S

theorem main :
    ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)),
      IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
        N = 1 ∨ (N = 4 ∧ S.card = 2 ∧ T.card = 2) := by
  sorry

end OMA.S_arxiv_1804_06328
