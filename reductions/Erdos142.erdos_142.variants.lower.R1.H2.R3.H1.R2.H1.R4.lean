import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Palette Discharge, Monochromatic Difference Energy, and Step-Coherent `(k - 1)`-AP Elimination

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1` (stretched-exponential
multicolor van der Waerden bound `exp (c * (log N) ^ ε) ≤ B * q` for `k ≥ 4`) purely within the
interval coloring setting — without passing through extremal density numbers `r k N` (`R2.H1.R1`,
`R2.H1.R3`) or prime cyclic lifts `ZMod p` (`R2.H1.R2`):

1. **Unconditional discharge of zero/unit palettes and the entire polynomial-palette regime
   `N ≤ 4 * q ^ 2` (`pos_colors_of_coloring`, `lt_k_of_one_color`, `large_palette_exp_bound`)**:
   Proves unconditionally that `q ≥ 1`, eliminates `q = 1` for all `N ≥ k` via the step-1
   progression `1, 2, ..., k`, and proves `exp (c * (log N) ^ ε) ≤ 2 * q` whenever `N ≤ 4 * q ^ 2`,
   `0 < ε ≤ 1`, and `0 < c ≤ 1 / 2`.
2. **Monochromatic step-coherence `(k - 1)`-AP obstruction (`step_coherent_no_ap`)**:
   In any `k`-AP-free coloring `f` of `[1, N]`, for every `d₀ ≥ 1`, the step-coherent locus
   `L(d₀) = (Finset.Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)` contains no
   `(k - 1)`-term progression `a, a + d₀, ..., a + (k - 2) * d₀` (even without requiring color
   agreement up front!), since chaining `f (a + (i + 1) * d₀) = f (a + i * d₀)` along `L(d₀)`
   automatically forces all `k` terms `a, a + d₀, ..., a + (k - 1) * d₀` to share color `f a`.
3. **Small-palette monochromatic pair energy & popular step (`H1` -> `H2`)**:
   Combines `H1` (Cauchy-Schwarz monochromatic pair count `N * (N - q) ≤ 2 * q * monoPairs` and
   popular step `d₀`) with `4 * q ^ 2 < N` and `2 ≤ q` (`N ≤ 2 * (N - q)`) to supply `H2` with
   both `N ^ 2 ≤ 4 * q * monoPairs` and a step-coherent `(k - 1)`-AP-free locus of size `≥ N / (4 * q)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4

open Finset Real
open scoped Classical

/-- Unconditional monochromatic difference-pair Cauchy-Schwarz and popular-step theorem:
for every `q`-coloring `f` of `Finset.Icc 1 N` (`1 ≤ N`, `1 ≤ q`), monochromatic positive-step
pairs satisfy `N * (N - q) ≤ 2 * q * monoPairs` and admit a step `d₀ ∈ Finset.Icc 1 N` whose
step-coherent locus has cardinality at least `(N - q) / (2 * q)`. -/
def H1 : Prop :=
  ∀ N q : ℕ, 1 ≤ N → 1 ≤ q → ∀ f : ℕ → ℕ,
    (∀ x ∈ Finset.Icc 1 N, f x < q) →
    N * (N - q) ≤
      2 * q *
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card) ∧
    ∃ d₀ ∈ Finset.Icc 1 N,
      N - q ≤
        2 * q *
          (((Finset.Icc 1 N).filter
            (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card)

/-- Small-palette (`2 ≤ q`, `4 * q ^ 2 < N`, `k ≤ N`) multicolor van der Waerden bound equipped
with quadratic monochromatic pair energy and a popular uncolored `(k - 1)`-AP-free step locus. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ B₀ c₀ ε : ℝ, 0 < B₀ ∧ 0 < c₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ N q : ℕ, k ≤ N → 2 ≤ q → 4 * q ^ 2 < N →
      ∀ f : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 N, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) →
      N ^ 2 ≤
        4 * q *
          (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
            (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card) →
      (∃ d₀ ∈ Finset.Icc 1 N,
        N ≤
          4 * q *
            (((Finset.Icc 1 N).filter
              (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card) ∧
        (∀ a : ℕ, ¬ ∀ i < k - 1,
          a + i * d₀ ∈
            (Finset.Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x))) →
      Real.exp (c₀ * Real.log (N : ℝ) ^ ε) ≤ B₀ * (q : ℝ)

/-- Elementary bound `Real.exp 1 ≤ 3` via `5 / 6 ≤ exp (-1 / 6)` and `(6 / 5) ^ 6 < 3`. -/
lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 6 : ℝ))
    linarith
  have hprod : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp6_pos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by nlinarith
  have hpow : Real.exp (1 / 6 : ℝ) ^ (6 : ℕ) ≤ (6 / 5 : ℝ) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hexp6_pos.le h2 6
  have hexp1_eq : Real.exp (1 / 6 : ℝ) ^ (6 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp1_eq] at hpow
  linarith [show (6 / 5 : ℝ) ^ (6 : ℕ) ≤ 3 by norm_num]

/-- Every valid `q`-coloring of a nonempty interval `[1, N]` (`1 ≤ N`) requires `1 ≤ q`. -/
lemma pos_colors_of_coloring {N q : ℕ} (hN : 1 ≤ N) {f : ℕ → ℕ}
    (hf : ∀ x ∈ Finset.Icc 1 N, f x < q) : 1 ≤ q := by
  have h1 : f 1 < q := hf 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  omega

/-- A 1-coloring of `[1, N]` with no monochromatic `k`-AP (`1 ≤ k`) forces `N < k`. -/
lemma lt_k_of_one_color {k N : ℕ} (_hk : 1 ≤ k) {f : ℕ → ℕ}
    (hf : ∀ x ∈ Finset.Icc 1 N, f x < 1)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) :
    N < k := by
  by_contra! hge
  apply hno
  refine ⟨1, 1, by decide, fun i hi => ?_⟩
  have hmem : 1 + i * 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hfi := hf _ hmem
  have hf1 := hf 1 h1_mem
  exact ⟨hmem, by omega⟩

/-- Unconditional discharge of the polynomial-palette regime `N ≤ 4 * q ^ 2`:
for `2 ≤ N`, `1 ≤ q`, `0 < ε ≤ 1`, and `c ≤ 1 / 2`,
`Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ 2 * (q : ℝ)`. -/
lemma large_palette_exp_bound {N q : ℕ} {c ε : ℝ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : c ≤ 1 / 2)
    (hpal : N ≤ 4 * q ^ 2) :
    Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ 2 * (q : ℝ) := by
  by_cases hN2 : N = 2
  · subst hN2
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log (2 : ℝ) ≤ 1 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h := Real.log_le_log (by norm_num) h2_le_e
      rwa [Real.log_exp] at h
    have hrpow_le1 : Real.log (2 : ℝ) ^ ε ≤ 1 :=
      Real.rpow_le_one hlog2_pos.le hlog2_lt1 hε0.le
    have hexp_le2 : Real.exp (c * Real.log (2 : ℝ) ^ ε) ≤ 2 := by
      have hprod_le : c * Real.log (2 : ℝ) ^ ε ≤ Real.log 2 := by
        by_cases hc0 : 0 ≤ c
        · have h1 : c * Real.log (2 : ℝ) ^ ε ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul hc hrpow_le1 (Real.rpow_nonneg hlog2_pos.le ε) (by norm_num)
          have hexp1_lt4 : Real.exp 1 ≤ 4 := le_trans exp_one_le_three (by norm_num)
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
            rw [sq, ← Real.exp_add]
            norm_num
            exact hexp1_lt4
          have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hp : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
            nlinarith
          have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_le_log (Real.exp_pos _) hexp_half_le2
            rwa [Real.log_exp] at this
          linarith
        · have hc_neg : c < 0 := lt_of_not_ge hc0
          have hneg : c * Real.log (2 : ℝ) ^ ε ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc_neg.le (Real.rpow_nonneg hlog2_pos.le ε)
          linarith
      calc
        Real.exp (c * Real.log (2 : ℝ) ^ ε) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr hprod_le
        _ = 2 := Real.exp_log (by norm_num)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    push_cast
    linarith
  · have hN3 : 3 ≤ N := by omega
    have he_lt3 : Real.exp 1 ≤ (N : ℝ) := by
      have h1 := exp_one_le_three
      have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) he_lt3
      rwa [Real.log_exp] at this
    have hrpow_le_log : Real.log (N : ℝ) ^ ε ≤ Real.log (N : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hε1
      rwa [Real.rpow_one] at h
    have h2c_le : 2 * c * Real.log (N : ℝ) ^ ε ≤ Real.log (N : ℝ) := by
      by_cases hc0 : 0 ≤ c
      · calc
          2 * c * Real.log (N : ℝ) ^ ε ≤ 2 * c * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow_le_log (by linarith)
          _ ≤ 1 * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = Real.log (N : ℝ) := one_mul _
      · have hc_neg : c < 0 := lt_of_not_ge hc0
        have hneg : 2 * c * Real.log (N : ℝ) ^ ε ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith) ε)
        linarith
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpal_real : (N : ℝ) ≤ (2 * (q : ℝ)) ^ 2 := by
      have hcast : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hpal
      linarith [show (2 * (q : ℝ)) ^ 2 = 4 * (q : ℝ) ^ 2 by ring]
    have hsq : Real.exp (c * Real.log (N : ℝ) ^ ε) ^ 2 ≤ (2 * (q : ℝ)) ^ 2 := by
      have hexp_sq :
          Real.exp (c * Real.log (N : ℝ) ^ ε) ^ 2 = Real.exp (2 * c * Real.log (N : ℝ) ^ ε) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_sq]
      calc
        Real.exp (2 * c * Real.log (N : ℝ) ^ ε) ≤ Real.exp (Real.log (N : ℝ)) :=
          Real.exp_le_exp.mpr h2c_le
        _ = (N : ℝ) := Real.exp_log hN_pos
        _ ≤ (2 * (q : ℝ)) ^ 2 := hpal_real
    have hpos_lhs : 0 ≤ Real.exp (c * Real.log (N : ℝ) ^ ε) := (Real.exp_pos _).le
    have hpos_rhs : 0 ≤ 2 * (q : ℝ) := by positivity
    nlinarith

/-- Step-coherent `(k - 1)`-AP obstruction: if `[1, N]` has no monochromatic `k`-AP under `f`,
then for any `d₀ > 0`, the step-coherent locus
`(Finset.Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)` contains no `(k - 1)`-AP
with common difference `d₀` (uncolored!). -/
lemma step_coherent_no_ap {k N d₀ : ℕ} (hk : 3 ≤ k) (hd₀ : 0 < d₀) {f : ℕ → ℕ}
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) :
    ∀ a : ℕ, ¬ ∀ i < k - 1,
      a + i * d₀ ∈ (Finset.Icc 1 N).filter (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x) := by
  intro a hall
  apply hno
  refine ⟨a, d₀, hd₀, ?_⟩
  have hchain : ∀ i : ℕ, i < k → a + i * d₀ ∈ Finset.Icc 1 N ∧ f (a + i * d₀) = f a := by
    intro i
    induction i with
    | zero =>
        intro _
        have h0 := Finset.mem_filter.mp (hall 0 (by omega))
        exact ⟨by simpa using h0.1, by simp⟩
    | succ j ih =>
        intro hj1
        obtain ⟨hj_mem, hj_col⟩ := ih (by omega)
        have hj_in := Finset.mem_filter.mp (hall j (by omega))
        have hstep_eq : a + j * d₀ + d₀ = a + (j + 1) * d₀ := by ring
        have hnext_mem : a + (j + 1) * d₀ ∈ Finset.Icc 1 N := by
          have hlo := (Finset.mem_Icc.mp hj_mem).1
          have hhi := hj_in.2.1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnext_col : f (a + (j + 1) * d₀) = f a := by
          rw [← hstep_eq, hj_in.2.2, hj_col]
        exact ⟨hnext_mem, hnext_col⟩
  exact hchain

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1 := by
  intro hcs hsmall k hk
  obtain ⟨B₀, c₀, ε, hB₀, hc₀, hε0, hε1, hbound⟩ := hsmall k hk
  let c : ℝ := min (1 / 2 : ℝ) c₀
  have hc_pos : 0 < c := lt_min (by norm_num) hc₀
  let B_cap : ℝ := Real.exp (c * Real.log (k : ℝ) ^ ε)
  let B : ℝ := max (max 2 B_cap) B₀
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (by norm_num) ((le_max_left (2 : ℝ) B_cap).trans (le_max_left _ B₀))
  refine ⟨B, c, ε, hB_pos, hc_pos, hε0, ?_⟩
  intro N q hN f hf hno
  have hq1 : 1 ≤ q := pos_colors_of_coloring (by omega) hf
  by_cases hNk : N < k
  · -- Bounded interval N < k discharged unconditionally via B_cap
    have hN_le_k : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk.le
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hN_pos hN_le_k
    have hrpow_le : Real.log (N : ℝ) ^ ε ≤ Real.log (k : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog_nonneg hlog_le hε0.le
    have hexp_le : Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ B_cap :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le hc_pos.le)
    have hB_cap_le : B_cap ≤ B := (le_max_right (2 : ℝ) B_cap).trans (le_max_left _ B₀)
    have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    calc
      Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ B_cap := hexp_le
      _ ≤ B := hB_cap_le
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_left hqR_ge1 hB_pos.le
  · have hNk_ge : k ≤ N := Nat.le_of_not_lt hNk
    by_cases hpal : N ≤ 4 * q ^ 2
    · -- Large-palette regime N ≤ 4 * q ^ 2 discharged unconditionally
      have hlp := large_palette_exp_bound hN hq1 hε0 hε1 (min_le_left (1 / 2 : ℝ) c₀) hpal
      have h2_le_B : (2 : ℝ) ≤ B := (le_max_left (2 : ℝ) B_cap).trans (le_max_left _ B₀)
      have hqR_nonneg : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      calc
        Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ 2 * (q : ℝ) := hlp
        _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_right h2_le_B hqR_nonneg
    · -- Small-palette regime: k ≤ N and 4 * q ^ 2 < N
      have hpal_gt : 4 * q ^ 2 < N := Nat.lt_of_not_le hpal
      have hq_ne1 : q ≠ 1 := by
        intro hq_eq1
        subst hq_eq1
        exact (not_lt_of_ge hNk_ge) (lt_k_of_one_color (by omega) hf hno)
      have hq2 : 2 ≤ q := by omega
      have h2q_lt_N : 2 * q < N := by nlinarith
      have hN_le_2sub : N ≤ 2 * (N - q) := by omega
      obtain ⟨hpair_cs, d₀, hd₀_mem, hstep_pop⟩ := hcs N q (by omega) hq1 f hf
      have hN2_le :
          N ^ 2 ≤
            4 * q *
              (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card) := by
        calc
          N ^ 2 = N * N := sq N
          _ ≤ N * (2 * (N - q)) := Nat.mul_le_mul_left N hN_le_2sub
          _ = 2 * (N * (N - q)) := by ring
          _ ≤ 2 *
                (2 * q *
                  (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                    (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card)) :=
            Nat.mul_le_mul_left 2 hpair_cs
          _ = 4 * q *
                (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                  (fun p => p.1 + p.2 ≤ N ∧ f (p.1 + p.2) = f p.1)).card) := by ring
      have hstep_N :
          N ≤
            4 * q *
              (((Finset.Icc 1 N).filter
                (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card) := by
        calc
          N ≤ 2 * (N - q) := hN_le_2sub
          _ ≤ 2 *
                (2 * q *
                  (((Finset.Icc 1 N).filter
                    (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card)) :=
            Nat.mul_le_mul_left 2 hstep_pop
          _ = 4 * q *
                (((Finset.Icc 1 N).filter
                  (fun x => x + d₀ ≤ N ∧ f (x + d₀) = f x)).card) := by ring
      have hd₀_pos : 0 < d₀ := (Finset.mem_Icc.mp hd₀_mem).1
      have hno_locus := step_coherent_no_ap (by omega : 3 ≤ k) hd₀_pos hno
      have hsm := hbound N q hNk_ge hq2 hpal_gt f hf hno hN2_le ⟨d₀, hd₀_mem, hstep_N, hno_locus⟩
      have hc_le_c₀ : c ≤ c₀ := min_le_right (1 / 2 : ℝ) c₀
      have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hrpow_nonneg : 0 ≤ Real.log (N : ℝ) ^ ε := Real.rpow_nonneg hlog_nonneg ε
      have hexp_mono : Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ Real.exp (c₀ * Real.log (N : ℝ) ^ ε) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc_le_c₀ hrpow_nonneg)
      have hB₀_le_B : B₀ ≤ B := le_max_right (max 2 B_cap) B₀
      calc
        Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ Real.exp (c₀ * Real.log (N : ℝ) ^ ε) := hexp_mono
        _ ≤ B₀ * (q : ℝ) := hsm
        _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_right hB₀_le_B (Nat.cast_nonneg q)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4
