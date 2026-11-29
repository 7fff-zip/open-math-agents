import Mathlib

/-!
# Sums of surjective completely additive functions are balanced mod every n

Source: https://mathoverflow.net/questions/491174
Credit: @max-otc

Claim: if f : ℕ+ → ℤ is completely additive and surjective, then F(j) = ∑_{i=1}^j f(i) is balanced,
i.e. for every n > 1 and every residue r mod n, the set of j ≥ 1 with F(j) ≡ r (mod n) has natural density 1/n.
Conventions: f is a function ℕ → ℤ whose values at 0 are ignored (additivity and surjectivity only
refer to positive arguments). Natural density of S is the limit of |S ∩ [1,N]| / N as N → ∞.
The question is stated in the direction 'yes, every such F is balanced'.
-/

namespace OMA.S_mo_491174

/-- `F` is balanced: for each `n > 1` and each residue `r` mod `n`, the set of `j ≥ 1` with
`F j ≡ r (mod n)` has natural density `1/n`. -/
def Balanced (F : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ r : ZMod n,
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun j => ((F j : ℤ) : ZMod n) = r)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (n : ℝ)))

theorem main : ∀ f : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    Balanced (fun j => ∑ i ∈ Finset.Icc 1 j, f i) := by
  sorry

end OMA.S_mo_491174
