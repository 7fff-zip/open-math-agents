import OMAReductions.R_riemannZeta_distinct_prop_lt_R2_H2_R1

/-!
# The prime-side Gram asymptotics: ends, bilinear forms, assembly, admissibility

`riemannZeta.distinct_prop_lt.R2.H2.R1.H3` asks for the trace and Frobenius asymptotics of the prime-side matrix
`G_kl = ∫ φ̂(τ − τ_k) φ̂(τ − τ_l) ν_X(τ) dτ` of the Montgomery–Taylor window family. Following §5 and §7 of
Alpöge–Furman as formalised in Anthropic's `zeta-23-lean` (Theorem D) and O. D'Souza's `simple-zeros`, both
Apache-2.0, the estimates are split as follows; a window `v` is admissible when it is even, `C²`, with values in
`[0, 1]`, supported in `[-L/2, L/2]`, with `‖v'‖₁, ‖(v²)'‖₁ ≤ 2` and `‖v''‖₁, ‖(v²)''‖₁ ≤ c`.

* `H1`: the second moment of the Gamma density `μ` on `[T, 2T]`, and, uniformly over admissible windows, the
  replacement of `L⁻² Σ G_kl²` by the bilinear form `𝓜[ν, ν]`, the integral of `Φ(τ − τ')² ν(τ) ν(τ')` over
  `[T, 2T]²`, where `Φ` is the Fourier transform of `v²`;
* `H2`: uniformly over admissible windows, the trace `L⁻¹ Σ G_kk`, and `𝓜[ν, ν]` up to its diagonal Gamma part and
  its prime part `𝓜[P, P]`;
* `H3`: the assembly for the Montgomery–Taylor window family, from bounds of the shape of `H1` and `H2`: the prime
  part by the Montgomery–Vaughan inequality, the window constants and the limit of the ratio;
* `H4`: the Montgomery–Taylor window family is admissible, with fourth moment at least `1/2`.
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1

open Filter Asymptotics Real
open scoped ArithmeticFunction

/-- The second moment of `μ`, and the ends: `L⁻² Σ G_kl²` is `𝓜[ν, ν]` up to `O(L l log l (l² + X))`. -/
def H1 : Prop :=
  let μ : ℝ → ℝ := fun τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - log π / (2 * π)
  let ν : ℝ → ℝ → ℝ := fun X τ => μ τ + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * cos (τ * log n)
  (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |(∫ τ in T..(2 * T), μ τ ^ 2) - T * (log (T / (2 * π)) + 2 * log 2 - 1) ^ 2 / (4 * π ^ 2)| ≤ C * (T * (log (T / (2 * π)) + 2 * log 2 - 1) ^ 2 / (4 * π ^ 2) / log (T / (2 * π)) ^ 2)) ∧
  ∀ lam c : ℝ, 0 < lam → lam ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ v : ℝ → ℝ,
    let ℓ := log (T / (2 * π))
    let L := lam * ℓ
    (8 ≤ L ∧ 4 ≤ c ∧ (∀ u, v (-u) = v u) ∧ (∀ u, 0 ≤ v u) ∧ (∀ u, v u ≤ 1) ∧ ContDiff ℝ 2 v ∧ (∀ u, L / 2 ≤ |u| → v u = 0) ∧ ∫ u, |deriv v u| ≤ 2 ∧ ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv v) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c) → 1 / 2 ≤ L⁻¹ * ∫ u : ℝ, v u ^ 4 →
    let φ : ℝ → ℝ := fun r => (∫ u : ℝ, (v u : ℂ) * Complex.exp (Complex.I * r * u)).re
    let Φ : ℝ → ℝ := fun r => (∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * r * u)).re
    let G : ℕ → ℕ → ℝ := fun k l => ∫ τ : ℝ, φ (τ - (T + k * (2 * π / L))) * φ (τ - (T + l * (2 * π / L))) * ν (exp L) τ
    let d := ⌊L * T / (2 * π)⌋₊
    |L⁻¹ ^ 2 * (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, G k l ^ 2) - ∫ q : ℝ × ℝ in Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * ν (exp L) q.1 * ν (exp L) q.2| ≤ C * (L * ℓ * log ℓ * (ℓ ^ 2 + exp L))

/-- The trace, and the bilinear form up to its Gamma and prime parts. -/
def H2 : Prop :=
  let μ : ℝ → ℝ := fun τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - log π / (2 * π)
  let P : ℝ → ℝ → ℝ := fun X τ => -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * cos (τ * log n)
  let ν : ℝ → ℝ → ℝ := fun X τ => μ τ + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + P X τ
  ∀ lam c : ℝ, 0 < lam → lam ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ v : ℝ → ℝ,
    let ℓ := log (T / (2 * π))
    let L := lam * ℓ
    (8 ≤ L ∧ 4 ≤ c ∧ (∀ u, v (-u) = v u) ∧ (∀ u, 0 ≤ v u) ∧ (∀ u, v u ≤ 1) ∧ ContDiff ℝ 2 v ∧ (∀ u, L / 2 ≤ |u| → v u = 0) ∧ ∫ u, |deriv v u| ≤ 2 ∧ ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv v) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c) → 1 / 2 ≤ L⁻¹ * ∫ u : ℝ, v u ^ 4 →
    let φ : ℝ → ℝ := fun r => (∫ u : ℝ, (v u : ℂ) * Complex.exp (Complex.I * r * u)).re
    let Φ : ℝ → ℝ := fun r => (∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * r * u)).re
    let I := Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T)
    |L⁻¹ * (∑ k ∈ Finset.range ⌊L * T / (2 * π)⌋₊, ∫ τ : ℝ, φ (τ - (T + k * (2 * π / L))) * φ (τ - (T + k * (2 * π / L))) * ν (exp L) τ) - L⁻¹ * (∫ u : ℝ, v u ^ 2) * L * (T / (2 * π) * (ℓ + 2 * log 2 - 1))| ≤ C * (L * √(exp L)) ∧
    |(∫ q : ℝ × ℝ in I, Φ (q.1 - q.2) ^ 2 * ν (exp L) q.1 * ν (exp L) q.2) - 2 * π * (L⁻¹ * ∫ u : ℝ, v u ^ 4) * L * (∫ τ in T..(2 * T), μ τ ^ 2) - ∫ q : ℝ × ℝ in I, Φ (q.1 - q.2) ^ 2 * P (exp L) q.1 * P (exp L) q.2| ≤ C * (L * ℓ * log ℓ * (ℓ ^ 2 + exp L))

/-- The assembly for the Montgomery–Taylor window family. -/
def H3 : Prop :=
  ∀ lam c : ℝ, 0 < lam → lam < 1 →
    let ℓ : ℝ → ℝ := fun T => log (T / (2 * π))
    let L : ℝ → ℝ := fun T => lam * ℓ T
    let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
    (∀ T : ℝ, 8 ≤ L T → 8 ≤ L T ∧ 4 ≤ c ∧ (∀ u, V T (-u) = V T u) ∧ (∀ u, 0 ≤ V T u) ∧ (∀ u, V T u ≤ 1) ∧ ContDiff ℝ 2 (V T) ∧ (∀ u, L T / 2 ≤ |u| → V T u = 0) ∧ ∫ u, |deriv (V T) u| ≤ 2 ∧ ∫ u, |deriv (fun u => V T u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv (V T)) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => V T u ^ 2)) u| ≤ c) →
    let Φ : ℝ → ℝ → ℝ := fun T r => (∫ u : ℝ, ((V T u ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * r * u)).re
    let P : ℝ → ℝ → ℝ := fun X τ => -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * cos (τ * log n)
    let M : ℝ → ℝ := fun T => T / (2 * π) * (ℓ T + 2 * log 2 - 1)
    let B : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun f g => ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |f T| ≤ C * g T
    ∀ s t m : ℝ → ℝ, (∀ T, 0 ≤ t T) →
    B (fun T => (L T)⁻¹ * s T - (L T)⁻¹ * (∫ u : ℝ, V T u ^ 2) * L T * M T) (fun T => L T * √(exp (L T))) →
    B (fun T => (L T)⁻¹ ^ 2 * t T - 2 * π * ((L T)⁻¹ * ∫ u : ℝ, V T u ^ 4) * L T * m T - ∫ q : ℝ × ℝ in Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T), Φ T (q.1 - q.2) ^ 2 * P (exp (L T)) q.1 * P (exp (L T)) q.2) (fun T => L T * ℓ T * log (ℓ T) * (ℓ T ^ 2 + exp (L T))) →
    B (fun T => m T - T * (ℓ T + 2 * log 2 - 1) ^ 2 / (4 * π ^ 2)) (fun T => T * (ℓ T + 2 * log 2 - 1) ^ 2 / (4 * π ^ 2) / ℓ T ^ 2) →
    let ψ : ℝ → ℝ := fun s => cos (√2 * s)
    let R := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2) + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v) / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
    (fun T => s T / (L T * ∫ u : ℝ, V T u ^ 2) - M T) =o[atTop] M ∧ (fun T => t T / (L T * ∫ u : ℝ, V T u ^ 2) ^ 2 - R * M T) =o[atTop] M

/-- Admissibility of the Montgomery–Taylor window family. -/
def H4 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    let ℓ : ℝ → ℝ := fun T => log (T / (2 * π))
    let L : ℝ → ℝ := fun T => lam * ℓ T
    let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
    ∃ c : ℝ, (∀ T : ℝ, 8 ≤ L T → 8 ≤ L T ∧ 4 ≤ c ∧ (∀ u, V T (-u) = V T u) ∧ (∀ u, 0 ≤ V T u) ∧ (∀ u, V T u ≤ 1) ∧ ContDiff ℝ 2 (V T) ∧ (∀ u, L T / 2 ≤ |u| → V T u = 0) ∧ ∫ u, |deriv (V T) u| ≤ 2 ∧ ∫ u, |deriv (fun u => V T u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv (V T)) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => V T u ^ 2)) u| ≤ c) ∧ ∀ᶠ T in atTop, 1 / 2 ≤ (L T)⁻¹ * ∫ u : ℝ, V T u ^ 4

lemma tri {x y z w E C₁ C₂ : ℝ} (a : |x - y| ≤ C₁ * E) (b : |y - z - w| ≤ C₂ * E) :
    |x - z - w| ≤ (C₁ + C₂) * E := by
  have e : x - z - w = (x - y) + (y - z - w) := by ring
  rw [e]
  calc |(x - y) + (y - z - w)| ≤ |x - y| + |y - z - w| := abs_add_le _ _
    _ ≤ C₁ * E + C₂ * E := add_le_add a b
    _ = (C₁ + C₂) * E := by ring

lemma ev8 {lam : ℝ} (h0 : 0 < lam) : ∀ᶠ T in atTop, 8 ≤ lam * log (T / (2 * π)) :=
  (Tendsto.const_mul_atTop h0
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity)))).eventually_ge_atTop 8

theorem main : H1 → H2 → H3 → H4 → OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1.H3 := by
  intro p1 p2 p3 p4 lam h0 hl
  unfold H1 at p1
  unfold H2 at p2
  unfold H3 at p3
  unfold H4 at p4
  obtain ⟨c, hadm, hb⟩ := p4 lam h0 hl
  obtain ⟨hA3, p1'⟩ := p1
  obtain ⟨C₁, hC₁, T₁, h1⟩ := p1' lam c h0 hl.le
  obtain ⟨C₂, hC₂, T₂, h2⟩ := p2 lam c h0 hl.le
  obtain ⟨T₃, h3⟩ := eventually_atTop.mp ((ev8 h0).and hb)
  refine p3 lam c h0 hl hadm _ _ _ (fun T => ?_) ⟨C₂, hC₂, max T₂ T₃, fun T hT => ?_⟩
    ⟨C₁ + C₂, by positivity, max T₁ (max T₂ T₃), fun T hT => ?_⟩ hA3
  · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  · have h := h3 T (le_of_max_le_right hT)
    exact (h2 T (le_of_max_le_left hT) _ (hadm T h.1) h.2).1
  · have h := h3 T (le_of_max_le_right (le_of_max_le_right hT))
    exact tri (h1 T (le_of_max_le_left hT) _ (hadm T h.1) h.2)
      (h2 T (le_of_max_le_left (le_of_max_le_right hT)) _ (hadm T h.1) h.2).2

end OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1
