import Mathlib

/-!
# Type 2 zeros of ζ′ and the level curve `Re η(s) = 0` of Zhang's eta function

Source: Jeffrey Stopple, *Level curves for Zhang's Eta Function*, Experimental Mathematics
(2025, DOI: 10.1080/10586458.2025.2487172), https://arxiv.org/abs/2503.07696. The conjecture is
the one in the abstract, displayed again at the start of Section 4 (*A closer look at the type 2
zeros*).

**Setting.** Zhang's eta function is `η(s) = h(s) ζ'(s)` with `h(s) = π^{-s/2} Γ(s/2)`. The
zeros of `ζ'` are the zeros `ρ' = β' + iγ'` with `γ' > 0`. Leaving a zero `ρ'` there are two
level curves `Re η(s) = 0`: one on which `Im η(s) > 0` and one on which `Im η(s) < 0`. The zero
`ρ'` is of *type 2* if both of them cross the critical line `σ = 1/2`. The two crossing points
`1/2 + iγ⁻` and `1/2 + iγ⁺`, with `γ⁻ < γ⁺`, are the pair of type 2 zeros of `ζ` canonically
associated with `ρ'` (Section 1 and Theorem 1).

**Standing assumptions** (Introduction). The Riemann Hypothesis holds, in the strong form that
the nontrivial zeros of `ζ` are simple. Hypothesis D also holds: the level curves
`Re η(s) = 0` are differentiable, i.e. they do not branch.

**Conjecture (Stopple).** When both `liminf` are taken over the type 2 zeros `ρ'` of `ζ'`,
`liminf (β' - 1/2) log γ' = 0` if and only if `liminf (γ⁺ - γ⁻) log γ' = 0`.

This is Soundararajan's conjecture with `log γ⁻` replaced by `log γ'` and both sides restricted
to the type 2 zeros. Neither direction of the restricted statement follows from known results.
Zhang's proof of `⇐` in Soundararajan's conjecture gives a zero of `ζ'` near a close pair of
zeros, but not necessarily the canonical type 2 zero. Sections 4–7 reduce `⇒` to a lower
bound on the curvature of the level curve (the Summary Conjecture of Section 7). Section 7 also
reduces `⇐` to showing that the zero of `ζ'` given by Ge's theorem is the canonical type 2
zero. Both are left to a part II.

## Formalization notes

* `eta s = π^{-s/2} Γ(s/2) ζ'(s)`, where `ζ'` is `deriv riemannZeta`. This is
  `Complex.Gammaℝ s * deriv riemannZeta s`. Everything happens in the open upper half-plane
  `Im s > 0`. There `s / 2` is never a pole of `Γ`, and `s ≠ 1`, so `riemannZeta` is holomorphic
  near `s` and `deriv riemannZeta` is the true derivative (no junk value). So `eta` is
  holomorphic there, and `deriv eta` is the true `η'`. The factors `π^{-s/2}` and `Γ(s/2)` do
  not vanish, so the zeros of `eta` with `Im s > 0` are exactly the zeros of `ζ'` there.
* Assumptions of `main`, in order:
  1. Mathlib's `RiemannHypothesis`.
  2. Every zero `s` of `ζ` with `Im s > 0` is simple (`ζ'(s) ≠ 0`). Since
     `ζ(conj s) = conj ζ(s)` and no nontrivial zero is real, this is simplicity of all
     nontrivial zeros.
  3. Hypothesis D, formalized as `η'(s) ≠ 0` at every `s` with `Im s > 0` and `Re η(s) = 0`.
     That is, the level set `Re η = 0` is a smooth curve without branch points. Where
     `η(s) ≠ 0` this is the paper's own gloss: if `η'(s) = 0` then `arg η(s) ≠ ±π/2`. At a zero
     of `η`, that is a zero `ρ'` of `ζ'` (where `η'(ρ') = h(ρ') ζ''(ρ')`), it says `ρ'` is a
     simple zero of `ζ'`. The paper's definition of the types needs this. It speaks of the two
     level curves leaving `ρ'`, and at a zero of order `k ≥ 2` the level set branches into
     `2k` arcs.
* The two branches are paths. `LevelArc ρ' Y γ` says there is a continuous path `p` on
  `[0, 1]` in the upper half-plane with these properties. It runs from `p 0 = ρ'` to
  `p 1 = 1/2 + iγ`. It stays in `Re s > 1/2` before its endpoint. For `t ∈ (0, 1]`, `η (p t)`
  is purely imaginary with `Im η (p t) ∈ Y`. Here `Y = (0, ∞)` gives the branch with
  `Im η > 0` and `Y = (-∞, 0)` the branch with `Im η < 0`. Under Hypothesis D this says exactly
  that the branch leaving `ρ'` crosses the critical line, and `1/2 + iγ` is the crossing point:
  - The set `{Im s > 0, η(s) ∈ i(0, ∞)}` is a 1-manifold on which `Im η` is a local
    diffeomorphism. Its component through the branch at `ρ'` (a simple zero) is therefore an
    open arc on which `Im η` increases strictly from `0` at its `ρ'` end.
  - Any such path covers the sub-arc from `ρ'` to `p 1`. So `p 1` is the first point where the
    branch meets `σ = 1/2`, and `γ` is uniquely determined by `ρ'` and `Y`. Conversely, that
    sub-arc is such a path.
  - The level set meets `σ = 1/2` with `t > 0` at zeros of `ζ` and at the single non-zero point
    `t ≈ 6.2898` where `Re(h'/h)(1/2 + it) = 0` (on the critical line,
    `Re η(1/2 + it) = -Λ(1/2 + it) Re(h'/h)(1/2 + it)` with `Λ = hζ` real). Requiring
    `riemannZeta (1/2 + iγ) = 0` in `LevelArc` excludes that single non-zero crossing (which the
    `Im η > 0` curve from the 5th zero of `ζ'` at `≈ 0.9647 + 48.847i` meets first, so the paper
    classifies that zero as type 1 rather than type 2). For `t > 4` the paper's Lemma 2 says
    `arg η(1/2 + it)` is strictly decreasing, so the branch meets the line transversally and
    reaching `σ = 1/2` at a zero of `ζ` is crossing it there.
* `IsType2 ρ' γm γp` says that `ρ'` (with `Im ρ' > 0` and `ζ'(ρ') = 0`) is of type 2 with
  canonical pair `γm = γ⁻ < γp = γ⁺`. The two branches have disjoint images, so their crossing
  heights differ. Which branch crosses lower depends on the parity of the Riemann zeros
  involved (Proposition 1), so both assignments are allowed.
* `liminf`. Under the hypotheses each type 2 zero `ρ'` has a unique pair `γ⁻ < γ⁺`, so both
  quantities are functions of `ρ'`. For `γ' > 1` both are positive: `β' > 1/2` is part of
  `LevelArc`, and under RH it is the Levinson–Montgomery theorem. There are infinitely many
  type 2 zeros (Theorem 1), and finitely many zeros of `ζ'` below any height. So the paper's
  `liminf` over the type 2 zeros ordered by height is `0` if and only if, for every `ε > 0`,
  there are type 2 zeros of arbitrarily large height `γ'` on which the quantity is `< ε`. That
  is how `main` states both sides. `Filter.liminf` with values in `EReal`, along
  `Im ρ' → ∞` restricted to the type 2 zeros, gives the same condition.
-/

namespace OMA.S_arxiv_2503_07696

open Complex Set

/-- Zhang's eta function `η(s) = π^{-s/2} Γ(s/2) ζ'(s)`. -/
noncomputable def eta (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * deriv riemannZeta s

/-- The branch of the level curve `Re η(s) = 0` with `Im η(s) ∈ Y` that leaves `ρ'` first meets
the critical line at a zero `1/2 + iγ` of `ζ`. It is given by a path in the upper half-plane from
`ρ'` to `1/2 + iγ`, inside `Re s > 1/2` before its endpoint, along which (after its start) `η` is
purely imaginary with imaginary part in `Y`. -/
def LevelArc (ρ' : ℂ) (Y : Set ℝ) (γ : ℝ) : Prop :=
  riemannZeta (1 / 2 + (γ : ℂ) * I) = 0 ∧
  ∃ p : ℝ → ℂ, ContinuousOn p (Icc 0 1) ∧ p 0 = ρ' ∧ p 1 = 1 / 2 + (γ : ℂ) * I ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < (p t).im) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, 1 / 2 < (p t).re) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, (eta (p t)).re = 0 ∧ (eta (p t)).im ∈ Y)

/-- `ρ'` is a type 2 zero of `ζ'` whose canonically associated pair of zeros of `ζ` is
`1/2 + iγm`, `1/2 + iγp` with `γm < γp`. Both level curves `Re η = 0` leaving `ρ'` (the one
with `Im η > 0` and the one with `Im η < 0`) cross the critical line, at heights `γm` and `γp`
in one order or the other. -/
def IsType2 (ρ' : ℂ) (γm γp : ℝ) : Prop :=
  0 < ρ'.im ∧ deriv riemannZeta ρ' = 0 ∧ γm < γp ∧
    ((LevelArc ρ' (Ioi 0) γm ∧ LevelArc ρ' (Iio 0) γp) ∨
      (LevelArc ρ' (Iio 0) γm ∧ LevelArc ρ' (Ioi 0) γp))

/-- Stopple's conjecture (arXiv:2503.07696). Assume the Riemann Hypothesis with simple zeros
and Hypothesis D (`η' ≠ 0` on the level set `Re η = 0` in the upper half-plane). Then, over the
type 2 zeros `ρ' = β' + iγ'` of `ζ'`, `liminf (β' - 1/2) log γ' = 0` if and only if
`liminf (γ⁺ - γ⁻) log γ' = 0`. -/
theorem main :
    RiemannHypothesis →
    (∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → deriv riemannZeta s ≠ 0) →
    (∀ s : ℂ, 0 < s.im → (eta s).re = 0 → deriv eta s ≠ 0) →
    ((∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ (ρ' : ℂ) (γm γp : ℝ), IsType2 ρ' γm γp ∧ T < ρ'.im ∧
        (ρ'.re - 1 / 2) * Real.log ρ'.im < ε) ↔
      (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ (ρ' : ℂ) (γm γp : ℝ), IsType2 ρ' γm γp ∧ T < ρ'.im ∧
        (γp - γm) * Real.log ρ'.im < ε)) := by
  sorry

end OMA.S_arxiv_2503_07696
