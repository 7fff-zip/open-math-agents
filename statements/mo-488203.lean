import Mathlib

/-!
# A variation of the Moore–Osgood theorem with a countable exceptional set

Source: https://mathoverflow.net/questions/488203 (CC BY-SA 4.0)

Question. The Moore–Osgood theorem says: if `fₙ → f` uniformly on `X \ {a}` and
`lim_{x→a} fₙ(x) = Lₙ` for each `n`, then `lim_{x→a} f(x)` and `lim_n Lₙ` both exist and are
equal. Is the same true if uniform convergence on `X \ {a}` is weakened to uniform convergence on
`X \ {aₙ}`, where `(aₙ)` is a sequence of points converging to the accumulation point `a` (the
asker's reasoning: a countable set has measure `0`)?

`main` states the asker's claim for `X = ℝ` (a special case of the claim for general `X`), with
the extra hypothesis that `fₙ → f` pointwise on `ℝ \ {a}` (which only weakens the claim):
if `aₙ → a` with `aₙ ≠ a`, `fₙ → f` pointwise off `a` and uniformly on
`ℝ \ ({a} ∪ {aₙ : n})`, and `fₙ(x) → Lₙ` as `x → a` (`x ≠ a`) for every `n`, then there is `M`
with `f(x) → M` as `x → a` and `Lₙ → M`.
-/

namespace OMA.S_mo_488203

open Filter Topology

theorem main :
    ∀ (a : ℝ) (s : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (L : ℕ → ℝ),
      Tendsto s atTop (𝓝 a) → (∀ n, s n ≠ a) →
      (∀ x, x ≠ a → Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      TendstoUniformlyOn f g atTop ({a} ∪ Set.range s)ᶜ →
      (∀ n, Tendsto (f n) (𝓝[≠] a) (𝓝 (L n))) →
      ∃ M : ℝ, Tendsto g (𝓝[≠] a) (𝓝 M) ∧ Tendsto L atTop (𝓝 M) := by
  sorry

end OMA.S_mo_488203
