import FormalConjectures.ErdosProblems.«773»

-- Reduction Erdos773.erdos_773.R1 of Erdős Problem 773
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Sidon-of-Squares Reduction of Erdős Problem 773

Reduces Erdős Problem 773 (largest Sidon subset of `{1^2, 2^2, ..., N^2}` has size `≥ N^(1 - ε)`)
to dyadic scales `2 ^ k` with explicit square-sum Sidon characterization:
1. `H1`: **Monotonicity & Square-Sum Sidon Characterization** — `maxSidonSubsetCard` on
   `{1^2, ..., N^2}` is monotone in `N`, and any `A ⊆ [1, M]` avoiding non-trivial equal sums of
   two squares satisfies `A.card ≤ maxSidonSubsetCard {1^2, ..., M^2}`.
2. `H2`: **Dyadic-Scale Square-Sum Sidon Constructions** — for every `ε > 0`, eventually every
   `2 ^ k` admits a subset `A ⊆ [1, 2 ^ k]` of size `≥ (2 ^ k) ^ (1 - ε)` with no non-trivial
   `a^2 + b^2 = c^2 + d^2`.
-/

namespace OMA.R_Erdos773_erdos_773_R1

open Filter
open scoped Classical

/-- Monotonicity of `maxSidonSubsetCard` on `{1^2, ..., N^2}` and explicit square-sum
characterization of Sidon subsets of squares. -/
def H1 : Prop :=
  ∀ M N : ℕ, M ≤ N →
    Finset.maxSidonSubsetCard ((Finset.Icc 1 M).image (fun n : ℕ => n ^ 2)) ≤
      Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2)) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      A.card ≤ Finset.maxSidonSubsetCard ((Finset.Icc 1 M).image (fun n : ℕ => n ^ 2))

/-- Dyadic-scale Sidon subsets of squares: for every `ε > 0`, eventually every `2 ^ k` admits
`A ⊆ [1, 2 ^ k]` of size at least `(2 ^ k) ^ (1 - ε)` with no non-trivial equal sums of two
squares. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → type_of% @Erdos773.erdos_773 := by
  intro h1 h2 ε hε
  let ε' : ℝ := min (ε / 2) (1 / 4)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  have h1m_pos : 0 < 1 - ε' := by
    have : ε' ≤ 1 / 4 := min_le_right _ _
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h2 ε' hε')
  let K0 : ℕ := max (max K 1) (⌈2 / ε⌉₊ + 1)
  filter_upwards [eventually_ge_atTop (2 ^ K0)] with N hN
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos K0) hN
  let k : ℕ := Nat.log 2 N
  have hkK0 : K0 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hkK : K ≤ k := (le_max_left K 1).trans ((le_max_left _ _).trans hkK0)
  have h2k_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hN_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  obtain ⟨A, hAsub, hAcard, hAsq⟩ := hK k hkK
  obtain ⟨hmono, hsid⟩ := h1 (2 ^ k) N h2k_le
  have hcard_le : A.card ≤ Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2)) :=
    (hsid A hAsub hAsq).trans hmono
  have hhalf : (N : ℝ) / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
    have hnat : N ≤ 2 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hR : (N : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hpow_half : ((N : ℝ) / 2) ^ (1 - ε') ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 - ε') :=
    Real.rpow_le_rpow (by positivity) hhalf h1m_pos.le
  have h2pow_le : (2 : ℝ) ^ (1 - ε') ≤ 2 := by
    calc (2 : ℝ) ^ (1 - ε') ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hN_eps : (2 : ℝ) ≤ (N : ℝ) ^ (ε - ε') := by
    have hge_half : ε / 2 ≤ ε - ε' := by linarith
    have hk_ceil : 2 / ε ≤ (k : ℝ) := by
      have : ⌈2 / ε⌉₊ ≤ k := by
        have := (le_max_right (max K 1) (⌈2 / ε⌉₊ + 1)).trans hkK0
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hprod : 1 ≤ (k : ℝ) * (ε - ε') := by
      have h1' : 1 ≤ (k : ℝ) * (ε / 2) := by
        have := mul_le_mul_of_nonneg_right hk_ceil (by positivity : 0 ≤ ε / 2)
        have heq : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
        linarith
      have h2' : (k : ℝ) * (ε / 2) ≤ (k : ℝ) * (ε - ε') :=
        mul_le_mul_of_nonneg_left hge_half (Nat.cast_nonneg k)
      linarith
    have h2k_rpow : ((2 ^ k : ℕ) : ℝ) ^ (ε - ε') ≤ (N : ℝ) ^ (ε - ε') :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2k_le) (by linarith)
    have h2k_eq : ((2 ^ k : ℕ) : ℝ) ^ (ε - ε') = (2 : ℝ) ^ ((k : ℝ) * (ε - ε')) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (ε - ε')) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((k : ℝ) * (ε - ε')) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hprod
    linarith [h2k_eq ▸ h2k_rpow]
  have hmain_rpow : (N : ℝ) ^ (1 - ε) ≤ ((N : ℝ) / 2) ^ (1 - ε') := by
    rw [Real.div_rpow hNposR.le (by norm_num), le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    have hmul : (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (ε - ε') = (N : ℝ) ^ (1 - ε') := by
      rw [← Real.rpow_add hNposR]; congr 1; ring
    have h1' : (N : ℝ) ^ (1 - ε) * (2 : ℝ) ^ (1 - ε') ≤ (N : ℝ) ^ (1 - ε) * 2 :=
      mul_le_mul_of_nonneg_left h2pow_le (Real.rpow_nonneg hNposR.le _)
    have h2' : (N : ℝ) ^ (1 - ε) * 2 ≤ (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (ε - ε') :=
      mul_le_mul_of_nonneg_left hN_eps (Real.rpow_nonneg hNposR.le _)
    linarith
  have hcast : (A.card : ℝ) ≤
      (Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2)) : ℝ) := by
    exact_mod_cast hcard_le
  exact hmain_rpow.trans (hpow_half.trans (hAcard.trans hcast))

end OMA.R_Erdos773_erdos_773_R1
