import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207
(`star_inequality` in `New/Main.lean`, `Data.abs_mainHeight_add_remainder_le` in
`New/Endgame/ShortAndEnough.lean`).
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

/-!
# The crude remainder bound, apart from the covolume comparison

The crude bound `|h| + m |rem| ≤ b² x⁹⁹` has two halves of different nature. The main height
`h = m k 𝖴` is a geometric quantity and stays with the covolume comparison (Theorems A, B, C),
whose witnesses are produced at one order `a` in the window `[b, b²]` (the construction takes
the least multiple of the conductor above `x b`). The remainder is a finite prime sum, and at
every order in the window it is crudely small: each ask is at most `2 a log a (1 + log a)`, the
mean ask is `a` times logarithms of the scales, there are at most `Q` tops, and `m`, `q` and the
logarithms are powers of `x` far below `x⁹⁸`. The two halves add up since `2 ≤ x`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1_H3_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

/-- Theorems A, B and C for the rows at an order `a ∈ [b, b²]`: the fraction `r` of the row
dimension spanned, the logarithmic covolume bound `V` and the log index `δ` per dimension, with
the main height `h` crudely at most `b² x⁹⁸`. The upper bound comes from Theorems A and B, the
lower from Theorem C. -/
def H1 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let m : ℕ := 2 ^ (e + 1)
      let s := (e + 1) * 22
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ∈ Set.Icc (√x) (2 * √x) → (s : ℝ) ≤ 32 * log x →
      ∀ (p : 2 ^ (s + 1) ∣ M * A * 2 ^ s) (T : Finset (ZMod (M * A * 2 ^ s))ˣ),
      (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
      (∀ i j : ℕ, 0 < i → i < j → j ≤ 324 * s → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        ZMod.unitsMap p (τ / σ) ^ j = ZMod.unitsMap p (ρ / σ) ^ i → ZMod.unitsMap p (τ / σ) = 1) →
      ∀ u : ℝ, 100 * log B ≤ log x → 1e6 * log x ≤ u → 1e6 * u ≤ B → 6 * log u ≤ log B →
      ∃ a : ℕ, b ≤ a ∧ (a : ℝ) ≤ b ^ 2 ∧
        let χ := quadraticChar (ZMod d)
        let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
          eulerMascheroniConstant - 1
        let Q := M * A * 2 ^ s
        let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
          (dvd_mul_right M A) (2 ^ s)) τ = 1
        let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, residueClass (1 : ZMod 1) n *
          (1 - (χ n : ℝ)) * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        let rem := ∑ τ ∈ tops, (ask τ - avg)
        let budget := (M.totient : ℝ) * q * a * B ^ 3
        ∃ h V r δ : ℝ, r ∈ Set.Icc (1 - 4 / b ^ 2) 1 ∧ |h| ≤ b ^ 2 * x ^ 98 ∧
          δ ≤ 5 * log (1 + b ^ 2) * budget ∧ V ≤ r * (h - m * rem + B * budget) ∧
          h - 3 * (B * budget) ≤ V + 2 * δ

/-- The crude bound for the remainder at every order `a ∈ [b, b²]`, for any set `T` of thick
places and any second scale `u ∈ [10⁶ log x, B / 10⁶]`. -/
def H2 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
    ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let m : ℕ := 2 ^ (e + 1)
      let s := (e + 1) * 22
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ≤ 2 * √x → (s : ℝ) ≤ 32 * log x →
      ∀ (T : Finset (ZMod (M * A * 2 ^ s))ˣ) (u : ℝ), 1e6 * log x ≤ u → 1e6 * u ≤ B →
      ∀ a : ℕ, b ≤ a → (a : ℝ) ≤ b ^ 2 →
        let χ := quadraticChar (ZMod d)
        let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
          eulerMascheroniConstant - 1
        let Q := M * A * 2 ^ s
        let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
          (dvd_mul_right M A) (2 ^ s)) τ = 1
        let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, residueClass (1 : ZMod 1) n *
          (1 - (χ n : ℝ)) * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        let rem := ∑ τ ∈ tops, (ask τ - avg)
        m * |rem| ≤ b ^ 2 * x ^ 98

/-- Two crude halves of size `b² x⁹⁸` fit in `b² x⁹⁹` once `2 ≤ x`. -/
theorem add_halves {H R c x : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ c) (hH : H ≤ c * x ^ 98)
    (hR : R ≤ c * x ^ 98) : H + R ≤ c * x ^ 99 := by
  have h98 : 0 ≤ c * x ^ 98 := mul_nonneg hc (pow_nonneg (by linarith) _)
  have : c * x ^ 99 = c * x ^ 98 * x := by ring
  rw [this]
  nlinarith

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1.H3 := by
  intro geometry crude M d _ _ hM hd ε hε hsmall
  have hε0 : 0 < ε := by linarith
  filter_upwards [geometry M d hM hd ε hε hsmall, crude M d ε hε0 hsmall,
    eventually_ge_atTop (2 : ℝ)] with x hgeom hcrude hx
  intro e
  dsimp only at hgeom hcrude ⊢
  intro hm hs p T hT hsparse u hfirst hu hub hlog
  obtain ⟨a, hba, hab, h, V, r, δ, hr, hh, hδ, hV, hC⟩ :=
    hgeom e hm hs p T hT hsparse u hfirst hu hub hlog
  have hrem := hcrude e hm.2 hs T u hu hub a hba hab
  exact ⟨a, hba, h, V, r, δ, hr, add_halves hx (by positivity) hh hrem, hδ, hV, hC⟩

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1_H3_R1
