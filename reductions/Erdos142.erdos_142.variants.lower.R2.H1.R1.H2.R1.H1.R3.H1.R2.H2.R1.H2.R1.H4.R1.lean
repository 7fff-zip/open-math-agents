import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R3.H4.R31.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R2.H2.R1.H2.R1.H4.

/-!
# Graph Fourier bias of the derivative spectrum from its additive energy

Leaf `R3.H2.R1.H2.R3.H1.R3.H4` asks for a 4-AP in a dense `E ⊆ ZMod q` once the derivative
spectrum `ξ : ZMod q → ZMod q` of the balanced function of `E` carries a large `U^2` correlation
and a large additive-quadruple energy `#{h₁ + h₂ = h₃ + h₄, ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄}`.

The first Fourier step towards local linearity of `ξ` is to view `ξ` through its graph
`Γ = {(h, ξ h)} ⊆ (ZMod q)^2`, with Fourier transform `S(r, s) = ∑_h e((r h + s ξ h) / q)`.

* `H1` (provable, standard): for every prime `p` and every `ξ`, there is a frequency pair
  `(r₀, s₀)` with `s₀ ≠ 0` and `E(ξ) - p^2 ≤ p |S(r₀, s₀)|^2`. Proof: `∑_{r,s} |S|^4 = p^2 E(ξ)`,
  `∑_{r,s} |S|^2 = p^3`, and the slice `s = 0` contributes exactly `p^4` to the fourth moment
  since `S(r, 0) = p [r = 0]`; hence `p^2 E - p^4 ≤ p^3 max_{s ≠ 0} |S|^2`. This is the classical
  lemma that large additive energy forces a large nontrivial Fourier coefficient, applied to the
  graph of `ξ`. Our pending reduction `R3.H2.R3.H1.R2.H2.R1.H4.R31` (pull request 61037) uses the
  same graph transform for another leaf; there the two moment identities are separate
  hypotheses, here only the resulting bias is.
* `H2` (open core): the leaf with one further premise added inside the same `∃ ξ`, namely a
  nontrivial graph Fourier bias `c₁ α^K₁ q^2 ≤ 2 |S(r₀, s₀)|^2` with `s₀ ≠ 0`. Since the premise of
  `H2` contains the premise of the leaf, the leaf implies `H2`: `H2` is an honest weakening.

`main`: from the leaf premise, `H1` gives `q |S|^2 ≥ E(ξ) - q^2 ≥ c₁ α^K₁ q^3 - q^2`, and the density
hypothesis `α > exp (-c (log log q)^A)` gives `2 ≤ c₁ α^K₁ q` for large `q`, so the bias premise of
`H2` holds. The super-polylogarithmic density estimate `exp_superpolylog_dense` is copied from the
merged reduction `Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1_H4_R1

open Filter Real Finset
open scoped BigOperators NNReal

/-- Energy forces a nontrivial Fourier coefficient of the graph of `ξ` on `(ZMod p)^2`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p),
    ∃ r₀ s₀ : ZMod p, s₀ ≠ 0 ∧
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) - (p : ℝ) ^ 2 ≤
        (p : ℝ) * ‖∑ h : ZMod p,
          Complex.exp (2 * Real.pi * Complex.I * (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Super-polylogarithmic 4-AP existence from derivative-spectrum energy plus graph Fourier bias. -/
def H2 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ ξ : ZMod q → ZMod q,
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) ∧
          ∃ r₀ s₀ : ZMod q, s₀ ≠ 0 ∧
            c₁ * α ^ K₁ * (q : ℝ) ^ 2 ≤
              2 * ‖∑ h : ZMod q,
                Complex.exp (2 * π * Complex.I * (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

/-- Copied from the merged reduction `Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R2`. -/
lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

/-- The super-polylogarithmic density threshold eventually drops below any positive constant. -/
lemma exp_superpolylog_le {A c c₁ : ℝ} (hA : 1 < A) (hc : 0 < c) (hc₁ : 0 < c₁) :
    ∀ᶠ p : ℕ in atTop, Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤ c₁ := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  filter_upwards [hloglog_top.eventually_ge_atTop (max 1 (-Real.log c₁ / c))] with p ht
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : -Real.log c₁ / c ≤ t := le_trans (le_max_right _ _) ht
  have htA : t ≤ t ^ A := Real.self_le_rpow_of_one_le ht1 hA.le
  have hct : -Real.log c₁ ≤ c * t := by rwa [div_le_iff₀ hc, mul_comm] at ht2
  have hle : -c * t ^ A ≤ Real.log c₁ := by nlinarith
  calc Real.exp (-c * t ^ A) ≤ Real.exp (Real.log c₁) := Real.exp_le_exp.mpr hle
    _ = c₁ := Real.exp_log hc₁

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1.H4 := by
  intro h1 h2 c₁ K₁ hc₁
  obtain ⟨A, c, hA, hc, hev⟩ := h2 c₁ K₁ hc₁
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev, exp_superpolylog_dense hA hc (K₁ + 1), exp_superpolylog_le hA hc hc₁]
    with q hq ⟨hq2, hdens⟩ hθc hqp E α f hE hξ
  obtain ⟨ξ, hs, hen⟩ := hξ
  obtain ⟨r₀, s₀, hs₀, hb⟩ := h1 q ξ
  refine hq E hE ⟨ξ, hs, hen, r₀, s₀, hs₀, ?_⟩
  set θ : ℝ := Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) with hθ
  set N : ℝ := ‖∑ h : ZMod q,
    Complex.exp (2 * π * Complex.I * (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 with hN
  set En : ℝ := ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) with hEn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hθ_nn : 0 ≤ θ := (Real.exp_pos _).le
  have hθα : θ < α := by
    show θ < (E.card : ℝ) / (q : ℝ)
    rw [lt_div_iff₀ hq_pos, mul_comm]; exact hE
  have hpowK : θ ^ K₁ ≤ α ^ K₁ := pow_le_pow_left₀ hθ_nn hθα.le K₁
  have hX : 2 ≤ c₁ * α ^ K₁ * (q : ℝ) := by
    have h1' : θ ^ (K₁ + 1) * (q : ℝ) = θ * (θ ^ K₁ * (q : ℝ)) := by ring
    have hθK_nn : 0 ≤ θ ^ K₁ * (q : ℝ) := by positivity
    calc (2 : ℝ) ≤ θ ^ (K₁ + 1) * (q : ℝ) := hdens
      _ = θ * (θ ^ K₁ * (q : ℝ)) := h1'
      _ ≤ c₁ * (θ ^ K₁ * (q : ℝ)) := mul_le_mul_of_nonneg_right hθc hθK_nn
      _ ≤ c₁ * (α ^ K₁ * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowK hq_pos.le) hc₁.le
      _ = c₁ * α ^ K₁ * (q : ℝ) := by ring
  set X : ℝ := c₁ * α ^ K₁ * (q : ℝ) with hXdef
  have hb' : En - (q : ℝ) ^ 2 ≤ (q : ℝ) * N := hb
  have hen' : X * (q : ℝ) ^ 2 ≤ En := by
    have : X * (q : ℝ) ^ 2 = c₁ * α ^ K₁ * (q : ℝ) ^ 3 := by rw [hXdef]; ring
    rw [this]; exact hen
  have hqN : (q : ℝ) * ((q : ℝ) * (X - 1)) ≤ (q : ℝ) * N := by
    have : (q : ℝ) * ((q : ℝ) * (X - 1)) = X * (q : ℝ) ^ 2 - (q : ℝ) ^ 2 := by ring
    rw [this]; linarith
  have hN' : (q : ℝ) * (X - 1) ≤ N := le_of_mul_le_mul_left hqN hq_pos
  have hgoal : X * (q : ℝ) ≤ 2 * N := by nlinarith
  calc c₁ * α ^ K₁ * (q : ℝ) ^ 2 = X * (q : ℝ) := by rw [hXdef]; ring
    _ ≤ 2 * N := hgoal

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R2_H2_R1_H2_R1_H4_R1
