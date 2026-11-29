import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Sub-Layer Monotonicity and Falling-Factorial Binomial Power-Ratio Bridge

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H2` (`k`-AP-free uniform layer
upper bound on `Finset.Icc 1 ((2 * n) ^ k)` at cardinality `(2 * n) ^ (k - 1)`, `k ≥ 4`) via a
completely container-free hypergeometric double-counting and falling-factorial binomial ratio
bridge:

1. **Coerced `Set ℕ` layer to `Finset ℕ` layer reduction (`coerced_layer_card_le`)**:
   Transfers the `Set ℕ`-coerced uniform layer count in `R5.H2` to the typed `Finset ℕ` uniform
   layer `((Finset.Icc 1 N).powersetCard m).filter (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)`.
2. **Exact falling-factorial power-ratio bound (`pow_mul_descFactorial_le`, `sub_pow_mul_choose_le`)**:
   Proves unconditionally that for every `m ≤ V` and `m ≤ N`,
   `(V - m) ^ m * N.choose m ≤ N ^ m * V.choose m`.
3. **Strict binomial layer growth and bounded-regime discharge (`choose_lt_choose_of_lt`)**:
   Proves `N.choose m < V.choose m` whenever `1 ≤ m ≤ N < V`, unconditionally discharging all
   bounded scales `2 ≤ n < N_thr` via `b = 2 * n` (`(2 * n) ^ k < (2 * n + 1) ^ k`).
4. **Sublinear log-power asymptotic dominance and floor-scale witness (`rpow_log_domination`,
   `rpow_log_ge_const`, `floor_witness_gap`)**:
   Proves unconditionally that for any `0 < γ` and `0 < ε < 1`, setting `c = γ / (4 * k)` and
   `b = ⌊2 * n * exp(-c * (log n) ^ ε)⌋₊`, the strict inequality `b + 1 > 2 * n * exp(-c * (log n) ^ ε)`
   forces `(b + 1) ^ k - (2 * n) ^ (k - 1) > (2 * n) ^ k * exp(-(γ / 2) * (log n) ^ ε)` for all
   sufficiently large `n`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2

open Erdos142 Finset Real
open scoped Classical

/-- Hereditary hypergeometric sub-layer monotonicity for `k`-AP-free subsets of `[1, N]`:
the fraction of `m`-element subsets that are `k`-AP-free is at most the fraction of `r`-element
subsets that are `k`-AP-free whenever `r ≤ m ≤ N`. -/
def H1 : Prop :=
  ∀ k N r m : ℕ, r ≤ m → m ≤ N →
    N.choose r *
      (((Finset.Icc 1 N).powersetCard m).filter
        (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card ≤
    N.choose m *
      (((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card

/-- Stretched-exponential hypergeometric survival bound at the half-layer
`r = 2 ^ (k - 2) * n ^ (k - 1)` inside `[1, (2 * n) ^ k]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ε < 1 ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n →
      let N := (2 * n) ^ k
      let r := 2 ^ (k - 2) * n ^ (k - 1)
      ((((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ) ≤
        Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)

/-- Comparison between the `Finset (Set ℕ)`-coerced `freeLayer` expression in `R5.H2` and the
explicitly typed `Finset (Finset ℕ)` filtered layer. -/
lemma coerced_layer_card_le (k N m : ℕ) :
    let layer := (Finset.Icc 1 N).powersetCard m
    (layer.filter fun S => (S : Set ℕ).IsAPOfLengthFree k).card ≤
      (((Finset.Icc 1 N).powersetCard m).filter
        (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card := by
  dsimp only
  let F := ((Finset.Icc 1 N).powersetCard m).filter
    (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)
  have hsub :
      (((Finset.Icc 1 N).powersetCard m).filter fun S => (S : Set ℕ).IsAPOfLengthFree k) ⊆
        F.image (fun S : Finset ℕ => (S : Set ℕ)) := by
    intro U hU
    obtain ⟨hUm, hfree⟩ := Finset.mem_filter.mp hU
    simp only [bind, pure, Finset.mem_sup, Finset.mem_singleton] at hUm
    obtain ⟨S, hS, rfl⟩ := hUm
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hfree⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Inductive falling-factorial comparison: if `B + m ≤ V` and `m ≤ N`, then
`B ^ m * N.descFactorial m ≤ N ^ m * V.descFactorial m`. -/
lemma pow_mul_descFactorial_le (B : ℕ) :
    ∀ m V N : ℕ, B + m ≤ V → m ≤ N →
      B ^ m * N.descFactorial m ≤ N ^ m * V.descFactorial m
  | 0, _, _, _, _ => by simp
  | m + 1, V, N, hBV, hmN => by
      have ih := pow_mul_descFactorial_le B m V N (by omega) (by omega)
      rw [pow_succ', pow_succ', Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hstep : B * (N - m) ≤ N * (V - m) := by
        calc
          B * (N - m) ≤ B * N := Nat.mul_le_mul_left B (Nat.sub_le N m)
          _ ≤ (V - m) * N := Nat.mul_le_mul_right N (by omega)
          _ = N * (V - m) := Nat.mul_comm _ _
      calc
        B * B ^ m * ((N - m) * N.descFactorial m)
            = (B * (N - m)) * (B ^ m * N.descFactorial m) := by ring
        _ ≤ (N * (V - m)) * (N ^ m * V.descFactorial m) := Nat.mul_le_mul hstep ih
        _ = N * N ^ m * ((V - m) * V.descFactorial m) := by ring

/-- Exact binomial lower-ratio bound: for `m ≤ V` and `m ≤ N`,
`(V - m) ^ m * N.choose m ≤ N ^ m * V.choose m`. -/
lemma sub_pow_mul_choose_le {m V N : ℕ} (hmV : m ≤ V) (hmN : m ≤ N) :
    (V - m) ^ m * N.choose m ≤ N ^ m * V.choose m := by
  have hd := pow_mul_descFactorial_le (V - m) m V N (by omega) hmN
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos m)
  calc
    (V - m) ^ m * N.choose m * m.factorial
        = (V - m) ^ m * (m.factorial * N.choose m) := by ring
    _ = (V - m) ^ m * N.descFactorial m := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ N ^ m * V.descFactorial m := hd
    _ = N ^ m * (m.factorial * V.choose m) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = N ^ m * V.choose m * m.factorial := by ring

/-- Strict binomial monotonicity in the top argument: for `1 ≤ m ≤ N < V`,
`N.choose m < V.choose m`. -/
lemma choose_lt_choose_of_lt {m N V : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hNV : N < V) :
    N.choose m < V.choose m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < N.choose j := Nat.choose_pos (by omega)
  have hsucc : N.choose (j + 1) < (N + 1).choose (j + 1) := by
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega
  exact lt_of_lt_of_le hsucc (Nat.choose_le_choose (j + 1) (by omega))

/-- Every `k`-AP-free `m`-uniform layer on `[1, N]` has cardinality at most `N.choose m`. -/
lemma free_layer_card_le_choose (k N m : ℕ) :
    (((Finset.Icc 1 N).powersetCard m).filter
      (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card ≤ N.choose m := by
  calc
    (((Finset.Icc 1 N).powersetCard m).filter
      (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card
        ≤ ((Finset.Icc 1 N).powersetCard m).card := Finset.card_filter_le _ _
    _ = (Finset.Icc 1 N).card.choose m := Finset.card_powersetCard m _
    _ = N.choose m := by simp

/-- Doubling the half-layer size `2 ^ (k - 2) * n ^ (k - 1)` recovers `(2 * n) ^ (k - 1)` for `k ≥ 4`. -/
lemma half_layer_two_mul {k n : ℕ} (hk : 4 ≤ k) :
    2 * (2 ^ (k - 2) * n ^ (k - 1)) = (2 * n) ^ (k - 1) := by
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  rw [mul_pow, hk1, pow_succ']
  ring

/-- Sublinear power of `log n` is eventually dominated by `log n` for `0 < ε < 1`. -/
lemma rpow_log_domination {ε B : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1) (hB : 0 < B) :
    ∃ M₁ : ℕ, ∀ n : ℕ, M₁ ≤ n → B * Real.log (n : ℝ) ^ ε ≤ Real.log (n : ℝ) := by
  let δ : ℝ := 1 - ε
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let L₀ : ℝ := max 2 (B ^ (1 / δ))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Nat.ceil (Real.exp L₀) + 3, fun n hn => ?_⟩
  have hceil : Real.exp L₀ ≤ (n : ℝ) := by
    have h1 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp L₀) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp L₀) ≤ n)
    linarith
  have hlog_ge : L₀ ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L₀) hceil
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hL₀_pos hlog_ge
  have hB_le_L0 : B ≤ L₀ ^ δ := by
    have hbase : B ^ (1 / δ) ≤ L₀ := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB.le _) hbase hδ.le
    rw [← Real.rpow_mul hB.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    exact hpow
  have hB_le_log : B ≤ Real.log (n : ℝ) ^ δ :=
    hB_le_L0.trans (Real.rpow_le_rpow hL₀_pos.le hlog_ge hδ.le)
  have hmul := mul_le_mul_of_nonneg_right hB_le_log (Real.rpow_pos_of_pos hlog_pos ε).le
  rw [← Real.rpow_add hlog_pos] at hmul
  have hsum : δ + ε = 1 := by dsimp [δ]; ring
  rw [hsum, Real.rpow_one] at hmul
  exact hmul

/-- Positive power `log n ^ ε` eventually exceeds any given positive constant `A`. -/
lemma rpow_log_ge_const {ε A : ℝ} (hε0 : 0 < ε) (hA : 0 < A) :
    ∃ M₂ : ℕ, ∀ n : ℕ, M₂ ≤ n → A ≤ Real.log (n : ℝ) ^ ε := by
  let L₁ : ℝ := max 2 (A ^ (1 / ε))
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Nat.ceil (Real.exp L₁) + 3, fun n hn => ?_⟩
  have hceil : Real.exp L₁ ≤ (n : ℝ) := by
    have h1 : Real.exp L₁ ≤ (Nat.ceil (Real.exp L₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp L₁) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp L₁) ≤ n)
    linarith
  have hlog_ge : L₁ ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L₁) hceil
    rwa [Real.log_exp] at this
  have hA_le_L1 : A ≤ L₁ ^ ε := by
    have hbase : A ^ (1 / ε) ≤ L₁ := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) hbase hε0.le
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hε0.ne', Real.rpow_one] at hpow
    exact hpow
  exact hA_le_L1.trans (Real.rpow_le_rpow hL₁_pos.le hlog_ge hε0.le)

/-- Asymptotic floor-witness inequality: for `n` large enough, there exists `b : ℕ` with
`(b : ℝ) ≤ 2 * n * exp(-(γ / (4 * k)) * (log n) ^ ε)`, `(2 * n) ^ (k - 1) ≤ (b + 1) ^ k`, and
`(2 * n) ^ k * exp(-(γ / 2) * (log n) ^ ε) < ((b + 1) ^ k - (2 * n) ^ (k - 1) : ℕ)`. -/
lemma floor_witness_gap {k : ℕ} (hk : 4 ≤ k) {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ∃ b : ℕ,
        (b : ℝ) ≤ 2 * (n : ℝ) * Real.exp (-(γ / (4 * (k : ℝ))) * Real.log (n : ℝ) ^ ε) ∧
        (2 * n) ^ (k - 1) ≤ (b + 1) ^ k ∧
        (((2 * n) ^ k : ℕ) : ℝ) * Real.exp (-(γ / 2) * Real.log (n : ℝ) ^ ε) <
          (((b + 1) ^ k - (2 * n) ^ (k - 1) : ℕ) : ℝ) := by
  obtain ⟨M₁, hM₁⟩ := rpow_log_domination hε0 hε1 (by positivity : 0 < γ / 4)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M₂, hM₂⟩ := rpow_log_ge_const hε0 (by positivity : 0 < 4 * Real.log 2 / γ)
  refine ⟨max 2 (max M₁ M₂), le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnM1 : M₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnM2 : M₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  set c : ℝ := γ / (4 * (k : ℝ))
  set x : ℝ := 2 * (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ ε)
  set b : ℕ := Nat.floor x
  set N : ℕ := (2 * n) ^ k
  set m : ℕ := (2 * n) ^ (k - 1)
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hb_le : (b : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hb1_gt : x < (b : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_pos : 0 < k := by omega
  have hkR_pos : 0 < (k : ℝ) := by exact_mod_cast hk_pos
  have hpow_gt : x ^ k < ((b + 1 : ℕ) : ℝ) ^ k := by
    have hb1_cast : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
    rw [hb1_cast]
    exact pow_lt_pow_left₀ hb1_gt hx_pos.le (by omega)
  have hx_pow_eq : x ^ k = (N : ℝ) * Real.exp (-(γ / 4) * Real.log (n : ℝ) ^ ε) := by
    dsimp [x, N]
    rw [mul_pow, ← Real.exp_nat_mul]
    have hkc : (k : ℝ) * (-c * Real.log (n : ℝ) ^ ε) = -(γ / 4) * Real.log (n : ℝ) ^ ε := by
      dsimp [c]
      field_simp [hkR_pos.ne']
    rw [hkc]
    push_cast
    ring
  rw [hx_pow_eq] at hpow_gt
  have hdom : (γ / 4) * Real.log (n : ℝ) ^ ε ≤ Real.log (n : ℝ) := hM₁ n hnM1
  have hexp_le_n : Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) ≤ (n : ℝ) := by
    calc
      Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) ≤ Real.exp (Real.log (n : ℝ)) :=
        Real.exp_le_exp.mpr hdom
      _ = (n : ℝ) := Real.exp_log hnR_pos
  have hm_eq_N : (N : ℝ) = (2 * (n : ℝ)) * (m : ℝ) := by
    dsimp [N, m]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
    push_cast
    ring
  have hm_le_half : (m : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) * Real.exp (-(γ / 4) * Real.log (n : ℝ) ^ ε) := by
    have hexp_pos : 0 < Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) := Real.exp_pos _
    have hneg_eq : -(γ / 4) * Real.log (n : ℝ) ^ ε = -((γ / 4) * Real.log (n : ℝ) ^ ε) := by ring
    rw [hneg_eq, Real.exp_neg, hm_eq_N]
    have hmul : (m : ℝ) * Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) ≤ (m : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le_n (Nat.cast_nonneg m)
    have hdiv := (le_div_iff₀ hexp_pos).mpr hmul
    calc
      (m : ℝ) ≤ (m : ℝ) * (n : ℝ) / Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) := hdiv
      _ = (1 / 2 : ℝ) * (2 * (n : ℝ) * (m : ℝ)) * (Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε))⁻¹ := by ring
  have hconst_ge : 4 * Real.log 2 / γ ≤ Real.log (n : ℝ) ^ ε := hM₂ n hnM2
  have hlog2_le : Real.log 2 ≤ (γ / 4) * Real.log (n : ℝ) ^ ε := by
    have := mul_le_mul_of_nonneg_left hconst_ge (by positivity : 0 ≤ γ / 4)
    have hsimp : (γ / 4) * (4 * Real.log 2 / γ) = Real.log 2 := by field_simp [hγ.ne']
    linarith
  have htwo_le_exp : (2 : ℝ) ≤ Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε) := Real.exp_le_exp.mpr hlog2_le
  have hexp_half :
      Real.exp (-(γ / 2) * Real.log (n : ℝ) ^ ε) ≤
        (1 / 2 : ℝ) * Real.exp (-(γ / 4) * Real.log (n : ℝ) ^ ε) := by
    have hsplit : -(γ / 2) * Real.log (n : ℝ) ^ ε =
        -(γ / 4) * Real.log (n : ℝ) ^ ε + (-((γ / 4) * Real.log (n : ℝ) ^ ε)) := by ring
    rw [hsplit, Real.exp_add, Real.exp_neg ((γ / 4) * Real.log (n : ℝ) ^ ε)]
    have hinv : (Real.exp ((γ / 4) * Real.log (n : ℝ) ^ ε))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) htwo_le_exp
    have hpos4 : 0 ≤ Real.exp (-(γ / 4) * Real.log (n : ℝ) ^ ε) := (Real.exp_pos _).le
    nlinarith
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (Nat.pow_pos (by omega : 0 < 2 * n) : 0 < N)
  have hm_lt_b1 : (m : ℝ) < (((b + 1) ^ k : ℕ) : ℝ) := by
    have hpos_term : 0 < (N : ℝ) * Real.exp (-(γ / 4) * Real.log (n : ℝ) ^ ε) := by positivity
    push_cast at hpow_gt ⊢
    linarith
  have hm_le_nat : m ≤ (b + 1) ^ k := by exact_mod_cast hm_lt_b1.le
  refine ⟨b, hb_le, hm_le_nat, ?_⟩
  rw [Nat.cast_sub hm_le_nat]
  have hN_exp_half :
      (N : ℝ) * Real.exp (-(γ / 2) * Real.log (n : ℝ) ^ ε) ≤
        (1 / 2 : ℝ) * (N : ℝ) * Real.exp (-(γ / 4) * Real.log (n : ℝ) ^ ε) := by
    have := mul_le_mul_of_nonneg_left hexp_half hN_pos.le
    linarith
  push_cast at hpow_gt ⊢
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H2 := by
  intro hmono hhalf k hk
  obtain ⟨γ, ε, hγ, hε0, hε1, N₀, hN₀⟩ := hhalf k hk
  obtain ⟨N₁, hN₁_ge2, hgap⟩ := floor_witness_gap hk hγ hε0 hε1
  let N_thr : ℕ := max N₀ N₁
  let c : ℝ := γ / (4 * (k : ℝ))
  have hc_pos : 0 < c := by
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    dsimp [c]
    positivity
  let C : ℝ := 2 * Real.exp (c * Real.log (N_thr : ℝ) ^ ε)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c, ε, hC_pos, hc_pos, hε0, ?_⟩
  intro n hn
  let N : ℕ := (2 * n) ^ k
  let m : ℕ := (2 * n) ^ (k - 1)
  let r : ℕ := 2 ^ (k - 2) * n ^ (k - 1)
  have hm_eq_2r : 2 * r = m := half_layer_two_mul hk
  have hm_pos : 1 ≤ m := by
    dsimp [m]
    exact Nat.one_le_pow _ _ (by omega)
  have hm_le_N : m ≤ N := by
    dsimp [m, N]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
  have hcoerced := coerced_layer_card_le k N m
  by_cases hlarge : N_thr ≤ n
  · have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hlarge
    have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hlarge
    obtain ⟨b, hb_le, hm_le_V, hV_gap⟩ := hgap n hnN₁
    refine ⟨b, ?_, ?_⟩
    · have hC_ge2 : (2 : ℝ) ≤ C := by
        dsimp [C]
        have hN_thr_ge2 : (2 : ℝ) ≤ (N_thr : ℝ) := by
          exact_mod_cast (hN₁_ge2.trans (le_max_right N₀ N₁))
        have hlog_nonneg : 0 ≤ Real.log (N_thr : ℝ) := Real.log_nonneg (by linarith)
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c * Real.log (N_thr : ℝ) ^ ε) :=
          Real.one_le_exp (mul_nonneg hc_pos.le (Real.rpow_nonneg hlog_nonneg ε))
        linarith
      calc
        (b : ℝ) ≤ 2 * (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ ε) := hb_le
        _ ≤ C * (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ ε) := by gcongr
    · have hr_le_m : r ≤ m := by omega
      have hmono_nat := hmono k N r m hr_le_m hm_le_N
      have hmono_real :
          (N.choose r : ℝ) *
            ((((Finset.Icc 1 N).powersetCard m).filter
              (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ) ≤
          (N.choose m : ℝ) *
            ((((Finset.Icc 1 N).powersetCard r).filter
              (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ) := by
        exact_mod_cast hmono_nat
      have hNr_pos : 0 < (N.choose r : ℝ) := by
        exact_mod_cast Nat.choose_pos (hr_le_m.trans hm_le_N)
      have hNm_pos : 0 < (N.choose m : ℝ) := by
        exact_mod_cast Nat.choose_pos hm_le_N
      have hhalf_n := hN₀ n hnN₀
      have hlayer_upper :
          ((((Finset.Icc 1 N).powersetCard m).filter
            (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ) ≤
          Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose m : ℝ) := by
        have h1 :
            (N.choose r : ℝ) *
              ((((Finset.Icc 1 N).powersetCard m).filter
                (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ) ≤
            (N.choose r : ℝ) *
              (Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose m : ℝ)) := by
          calc
            (N.choose r : ℝ) *
              ((((Finset.Icc 1 N).powersetCard m).filter
                (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ)
                ≤ (N.choose m : ℝ) *
                    ((((Finset.Icc 1 N).powersetCard r).filter
                      (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card : ℝ) := hmono_real
            _ ≤ (N.choose m : ℝ) *
                  (Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)) :=
              mul_le_mul_of_nonneg_left hhalf_n hNm_pos.le
            _ = (N.choose r : ℝ) *
                  (Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose m : ℝ)) := by ring
        exact le_of_mul_le_mul_left h1 hNr_pos
      have hN_pos_main : 0 < (N : ℝ) := by exact_mod_cast (Nat.pow_pos (by omega : 0 < 2 * n) : 0 < N)
      have hpow_strict :
          (((N : ℕ) : ℝ) * Real.exp (-(γ / 2) * Real.log (n : ℝ) ^ ε)) ^ m <
            ((((b + 1) ^ k - m : ℕ) : ℝ)) ^ m :=
        pow_lt_pow_left₀ hV_gap (by positivity) (by omega)
      have hexp_m_eq :
          (((N : ℕ) : ℝ) * Real.exp (-(γ / 2) * Real.log (n : ℝ) ^ ε)) ^ m =
            (N : ℝ) ^ m * Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        have hm_cast : (m : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hm_eq_2r.symm
        rw [hm_cast]
        ring
      rw [hexp_m_eq] at hpow_strict
      have hratio_nat : ((b + 1) ^ k - m) ^ m * N.choose m ≤ N ^ m * ((b + 1) ^ k).choose m :=
        sub_pow_mul_choose_le hm_le_V hm_le_N
      have hratio_real :
          ((((b + 1) ^ k - m : ℕ) : ℝ)) ^ m * (N.choose m : ℝ) ≤
            (N : ℝ) ^ m * (((b + 1) ^ k).choose m : ℝ) := by
        exact_mod_cast hratio_nat
      have hNpow_pos : 0 < (N : ℝ) ^ m := pow_pos hN_pos_main m
      have hchoose_strict :
          Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose m : ℝ) <
            (((b + 1) ^ k).choose m : ℝ) := by
        have hmul_strict :
            (N : ℝ) ^ m * (Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose m : ℝ)) <
              (N : ℝ) ^ m * (((b + 1) ^ k).choose m : ℝ) := by
          calc
            (N : ℝ) ^ m * (Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose m : ℝ))
                = ((N : ℝ) ^ m * Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε)) * (N.choose m : ℝ) := by ring
            _ < ((((b + 1) ^ k - m : ℕ) : ℝ)) ^ m * (N.choose m : ℝ) :=
              mul_lt_mul_of_pos_right hpow_strict hNm_pos
            _ ≤ (N : ℝ) ^ m * (((b + 1) ^ k).choose m : ℝ) := hratio_real
        exact lt_of_mul_lt_mul_left hmul_strict hNpow_pos.le
      have hfinset_lt :
          (((Finset.Icc 1 N).powersetCard m).filter
            (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).card <
          ((b + 1) ^ k).choose m := by
        exact_mod_cast (lt_of_le_of_lt hlayer_upper hchoose_strict)
      exact lt_of_le_of_lt hcoerced hfinset_lt
  · have hlt : n < N_thr := Nat.lt_of_not_le hlarge
    refine ⟨2 * n, ?_, ?_⟩
    · have hn_le_thr : (n : ℝ) ≤ (N_thr : ℝ) := by exact_mod_cast hlt.le
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (N_thr : ℝ) := Real.log_le_log hn_pos hn_le_thr
      have hrpow_le : Real.log (n : ℝ) ^ ε ≤ Real.log (N_thr : ℝ) ^ ε :=
        Real.rpow_le_rpow hlog_nonneg hlog_le hε0.le
      have hexp_prod : (1 : ℝ) ≤ Real.exp (c * Real.log (N_thr : ℝ) ^ ε) * Real.exp (-c * Real.log (n : ℝ) ^ ε) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith [hc_pos]
      calc
        ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) * 1 := by push_cast; ring
        _ ≤ 2 * (n : ℝ) * (Real.exp (c * Real.log (N_thr : ℝ) ^ ε) * Real.exp (-c * Real.log (n : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hexp_prod (by positivity)
        _ = C * (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ ε) := by dsimp [C]; ring
    · have hN_lt_V : N < (2 * n + 1) ^ k := by
        dsimp [N]
        exact Nat.pow_lt_pow_left (by omega) (by omega)
      exact lt_of_le_of_lt (hcoerced.trans (free_layer_card_le_choose k N m))
        (choose_lt_choose_of_lt hm_pos hm_le_N hN_lt_V)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2
