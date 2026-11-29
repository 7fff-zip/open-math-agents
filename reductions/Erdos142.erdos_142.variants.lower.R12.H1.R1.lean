import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12
import Mathlib.Tactic

-- Reduction Erdos142.erdos_142.variants.lower.R12.H1.R1 of step Erdos142.erdos_142.variants.lower.R12.H1
-- Credit: @JustinFleenor

/-!
# Translational Subadditivity, Fermat-Dyadic Tower Interpolation, and Kelley–Meka / Higher-Prime Split

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R12.H1` (uniform logarithmic power saving
`r k N ≤ N / (log N) ^ (1 + ε)` across all prime progression lengths `k ≥ 3`) to sparse
double-exponential scales `N_j = 2 ^ (2 ^ j)` with prime-dependent constants `C_k > 0`, while
separating `k = 3` (Kelley–Meka) from odd primes `k ≥ 5` (higher-order Gowers uniformity).

Unconditionally proved below:
1. `apFree_shift_down` and `r_subadditive`: translating `k`-AP-free subsets of `[A + 1, A + B]` down
   by `A` establishes exact subadditivity `r k (A + B) ≤ r k A + r k B` for all `k > 1`.
2. `r_mono`, `r_two_pow_add`, and `r_tower_interp`: normalized dyadic density `r k (2 ^ m) / 2 ^ m`
   is non-increasing in `m`, so for every `N ≤ 2 ^ (m + 1)` with `2 ^ j ≤ m + 1`,
   `r k N ≤ 2 ^ (m + 1) * (r k (2 ^ (2 ^ j)) / 2 ^ (2 ^ j))`.

This splits `R12.H1` into:
- `H1`: simultaneous binary and double-exponential scale bracketing (`2 ^ m ≤ N < 2 ^ (m + 1)` and
  `2 ^ j ≤ m + 1 < 2 ^ (j + 1)`) together with `log N < 2 ^ (j + 1) * log 2`.
- `H2`: asymptotic absorption of arbitrary prime-dependent prefactors `2 * C` across double-exponential
  scale gaps by halving the logarithmic exponent saving from `1 + 2 * ε` to `1 + ε`.
- `H3`: `3`-AP logarithmic power saving along sparse Fermat-dyadic scales `2 ^ (2 ^ j)`.
- `H4`: prime-length `k`-AP logarithmic power saving (`k ≥ 5` prime) along sparse Fermat-dyadic
  scales `2 ^ (2 ^ j)` with `k`-dependent constants `C > 0`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1

open Asymptotics Erdos142 Filter Real
open scoped Classical Topology

/-- Simultaneous dyadic and double-exponential scale bracketing with real logarithmic upper bound. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ m j : ℕ,
    2 ^ m ≤ N ∧ N < 2 ^ (m + 1) ∧
    2 ^ j ≤ m + 1 ∧ m + 1 < 2 ^ (j + 1) ∧
    ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ∧
    Real.log (N : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) * Real.log 2

/-- Asymptotic absorption of arbitrary `k`-dependent constants `2 * C > 0` across double-exponential
scale gaps when reducing the exponent saving from `1 + 2 * ε` to `1 + ε`. -/
def H2 : Prop :=
  ∀ (C ε : ℝ), 0 < C → 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ j : ℕ, Real.log (N : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) * Real.log 2 →
      2 * C * (N : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) ≤
        (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)

/-- `3`-AP logarithmic power saving along sparse Fermat-dyadic tower scales `2 ^ (2 ^ j)`. -/
def H3 : Prop :=
  ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ j : ℕ,
    (r 3 (2 ^ (2 ^ j)) : ℝ) ≤
      C₃ * ((2 ^ (2 ^ j) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε₃)

/-- Higher prime-length (`k ≥ 5` prime) logarithmic power saving along sparse Fermat-dyadic tower
scales `2 ^ (2 ^ j)` with `k`-dependent constants `C > 0`. -/
def H4 : Prop :=
  ∃ ε₅ : ℝ, 0 < ε₅ ∧ ∀ k : ℕ, Nat.Prime k → 5 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    (r k (2 ^ (2 ^ j)) : ℝ) ≤
      C * ((2 ^ (2 ^ j) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε₅)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma le_r_of_apFree {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

lemma apFree_shift_down {k A B : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc (A + 1) (A + B)) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 B ∧ (T : Set ℕ).IsAPOfLengthFree k ∧
      T.card = S.card := by
  let T := S.image (fun x => x - A)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, hterms⟩
    apply hf
    refine ⟨a + A, d, hd, fun i hi => ?_⟩
    have hmem : a + i * d ∈ T := hterms i hi
    obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp hmem
    have hxlo := (Finset.mem_Icc.mp (hS hxS)).1
    have hrestore : a + A + i * d = x := by omega
    rwa [hrestore]
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    change x - A = y - A at hxy
    have hxlo := (Finset.mem_Icc.mp (hS hx)).1
    have hylo := (Finset.mem_Icc.mp (hS hy)).1
    omega

/-- Exact translational subadditivity of `r k`. -/
theorem r_subadditive {k : ℕ} (hk : 1 < k) (A B : ℕ) :
    r k (A + B) ≤ r k A + r k B := by
  obtain ⟨S, hS, hf, hr⟩ := exists_maximizer hk (A + B)
  rw [hr]
  let S₁ := S.filter (fun x => x ≤ A)
  let S₂ := S.filter (fun x => ¬ x ≤ A)
  have hsplit : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (fun x => x ≤ A)).symm
  rw [hsplit]
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 A := by
    intro x hx
    obtain ⟨hxS, hle⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hle⟩
  have hS₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k :=
    (apFree_iff hk).mpr fun ⟨a, d, hd, h⟩ =>
      (apFree_iff hk).mp hf ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (h i hi)).1⟩
  have hS₂_sub : S₂ ⊆ Finset.Icc (A + 1) (A + B) := by
    intro x hx
    obtain ⟨hxS, hgt⟩ := Finset.mem_filter.mp hx
    have hhi := (Finset.mem_Icc.mp (hS hxS)).2
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hS₂_free : (S₂ : Set ℕ).IsAPOfLengthFree k :=
    (apFree_iff hk).mpr fun ⟨a, d, hd, h⟩ =>
      (apFree_iff hk).mp hf ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (h i hi)).1⟩
  obtain ⟨T₂, hT₂_sub, hT₂_free, hT₂_card⟩ := apFree_shift_down hk hS₂_sub hS₂_free
  exact Nat.add_le_add (le_r_of_apFree hS₁_sub hS₁_free)
    (hT₂_card ▸ le_r_of_apFree hT₂_sub hT₂_free)

theorem r_mono {k : ℕ} (hk : 1 < k) {M N : ℕ} (hMN : M ≤ N) :
    r k M ≤ r k N := by
  obtain ⟨S, hS, hf, hr⟩ := exists_maximizer hk M
  rw [hr]
  exact le_r_of_apFree (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

theorem r_two_pow_add {k : ℕ} (hk : 1 < k) (n d : ℕ) :
    r k (2 ^ (n + d)) ≤ 2 ^ d * r k (2 ^ n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 2 ^ (n + (d + 1)) = 2 ^ (n + d) + 2 ^ (n + d) := by
      rw [← Nat.add_assoc, pow_succ, Nat.mul_two]
    calc
      r k (2 ^ (n + (d + 1)))
        = r k (2 ^ (n + d) + 2 ^ (n + d)) := by rw [hpow]
      _ ≤ r k (2 ^ (n + d)) + r k (2 ^ (n + d)) := r_subadditive hk _ _
      _ ≤ 2 ^ d * r k (2 ^ n) + 2 ^ d * r k (2 ^ n) := Nat.add_le_add ih ih
      _ = 2 ^ (d + 1) * r k (2 ^ n) := by rw [pow_succ]; ring

/-- Tower-to-arbitrary-scale density bound: whenever `N ≤ 2 ^ (m + 1)` and `2 ^ j ≤ m + 1`,
`2 ^ (2 ^ j) * r k N ≤ 2 ^ (m + 1) * r k (2 ^ (2 ^ j))`. -/
theorem r_tower_interp {k N m j : ℕ} (hk : 1 < k) (hNm : N ≤ 2 ^ (m + 1))
    (hjm : 2 ^ j ≤ m + 1) :
    (r k N : ℝ) ≤
      ((2 ^ (m + 1) : ℕ) : ℝ) *
        ((r k (2 ^ (2 ^ j)) : ℝ) / ((2 ^ (2 ^ j) : ℕ) : ℝ)) := by
  have hdecomp : m + 1 = 2 ^ j + (m + 1 - 2 ^ j) := (Nat.add_sub_of_le hjm).symm
  have hstep : r k (2 ^ (m + 1)) ≤ 2 ^ (m + 1 - 2 ^ j) * r k (2 ^ (2 ^ j)) := by
    conv_lhs => rw [hdecomp]
    exact r_two_pow_add hk (2 ^ j) (m + 1 - 2 ^ j)
  have hnat : 2 ^ (2 ^ j) * r k N ≤ 2 ^ (m + 1) * r k (2 ^ (2 ^ j)) := by
    calc
      2 ^ (2 ^ j) * r k N
        ≤ 2 ^ (2 ^ j) * r k (2 ^ (m + 1)) := Nat.mul_le_mul_left _ (r_mono hk hNm)
      _ ≤ 2 ^ (2 ^ j) * (2 ^ (m + 1 - 2 ^ j) * r k (2 ^ (2 ^ j))) :=
          Nat.mul_le_mul_left _ hstep
      _ = (2 ^ (2 ^ j) * 2 ^ (m + 1 - 2 ^ j)) * r k (2 ^ (2 ^ j)) :=
          (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (m + 1) * r k (2 ^ (2 ^ j)) := by
          rw [← pow_add, ← hdecomp]
  have hpos : (0 : ℝ) < ((2 ^ (2 ^ j) : ℕ) : ℝ) := by exact_mod_cast (Nat.two_pow_pos (2 ^ j))
  have hreal : ((2 ^ (2 ^ j) : ℕ) : ℝ) * (r k N : ℝ) ≤
      ((2 ^ (m + 1) : ℕ) : ℝ) * (r k (2 ^ (2 ^ j)) : ℝ) := by exact_mod_cast hnat
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R12.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨ε₃, hε₃, C₃, hC₃, hbound₃⟩ := h3
  obtain ⟨ε₅, hε₅, hbound₅⟩ := h4
  let ε := min ε₃ ε₅
  have hε : 0 < ε := lt_min hε₃ hε₅
  refine ⟨ε, hε, fun k hkP hk3 => ?_⟩
  have hk_gt1 : 1 < k := by omega
  have htower_unified : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      (r k (2 ^ (2 ^ j)) : ℝ) ≤
        C * ((2 ^ (2 ^ j) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) := by
    by_cases hk_eq3 : k = 3
    · subst hk_eq3
      refine ⟨C₃, hC₃, fun j => (hbound₃ j).trans ?_⟩
      have h1le : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hexp : 1 + 2 * ε ≤ 1 + 2 * ε₃ := by linarith [min_le_left ε₃ ε₅]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h1le hexp)
    · have hk5 : 5 ≤ k := by
        by_contra hlt
        have hk4 : k = 4 := by omega
        subst hk4
        exact (by norm_num : ¬ Nat.Prime 4) hkP
      obtain ⟨C, hC, hCk⟩ := hbound₅ k hkP hk5
      refine ⟨C, hC, fun j => (hCk j).trans ?_⟩
      have h1le : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hexp : 1 + 2 * ε ≤ 1 + 2 * ε₅ := by linarith [min_le_right ε₃ ε₅]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h1le hexp)
  obtain ⟨C, hC, htower⟩ := htower_unified
  filter_upwards [eventually_ge_atTop (2 : ℕ), h2 C ε hC hε] with N hN2 hAbsorb
  obtain ⟨m, j, _, hm_hi, hj_lo, _, h2m_le, hlog_lt⟩ := h1 N hN2
  have hpos_tower : (0 : ℝ) < ((2 ^ (2 ^ j) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.two_pow_pos (2 ^ j))
  have hratio : (r k (2 ^ (2 ^ j)) : ℝ) / ((2 ^ (2 ^ j) : ℕ) : ℝ) ≤
      C / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) := by
    rw [div_le_iff₀ hpos_tower]
    calc
      (r k (2 ^ (2 ^ j)) : ℝ)
        ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) := htower j
      _ = C / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) * ((2 ^ (2 ^ j) : ℕ) : ℝ) := by ring
  calc
    (r k N : ℝ)
      ≤ ((2 ^ (m + 1) : ℕ) : ℝ) *
          ((r k (2 ^ (2 ^ j)) : ℝ) / ((2 ^ (2 ^ j) : ℕ) : ℝ)) :=
        r_tower_interp hk_gt1 hm_hi.le hj_lo
    _ ≤ (2 * (N : ℝ)) * (C / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε)) :=
        mul_le_mul h2m_le hratio (by positivity) (by positivity)
    _ = 2 * C * (N : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) := by ring
    _ ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := hAbsorb j hlog_lt

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1
