import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1
-- Credit: @drdedge

/-!
# Ternary-Scale Density Transfer and Sparse-to-Rich Progression Reduction for r_k(N)

Previously we needed the stretched-exponential upper bound
r k N <= C * N * exp (-c * (log N) ^ eps) for every k >= 4 and N >= 2.
This file proves unconditionally:
1. Subadditivity and ternary multiplication monotonicity of r k (`r_mono`, `r_subadd`,
   `r_three_mul_le`), plus ternary-to-all-N stretched-exponential transfer
   (`ternary_scale_transfer`).
2. Step-up induction across progression lengths k >= 4 by decomposing any extremal
   k-AP-free set on ternary intervals `[1, 3^m]` into sparse `(k-1)`-AP sets (handled
   via `H1` and the `(k-1)`-AP bound from `H2`/IH) versus `(k-1)`-AP-rich sets (`H3`).
It now suffices to prove:
- `H1`: sparse `(k-1)`-AP hypergraph alteration bound (`S.card <= 2 * r (k - 1) N`),
- `H2`: Kelley-Meka ternary-scale 3-AP stretched-exponential bound, and
- `H3`: `(k-1)`-AP-rich k-AP-free ternary stretched-exponential bound.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7

open Erdos142 Finset Real

/-- Sparse `(k - 1)`-progression hypergraph alteration bound: if at most `|S| / 2` positive-step
`(k - 1)`-term arithmetic progressions lie inside `S`, deleting one element per progression leaves
a `(k - 1)`-AP-free subset of size at least `|S| / 2`. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 4 ≤ k → S ⊆ Finset.Icc 1 N →
    2 * (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).card) ≤ S.card →
    S.card ≤ 2 * Erdos142.r (k - 1) N

/-- Ternary-scale 3-AP stretched-exponential bound (Kelley-Meka). -/
def H2 : Prop :=
  ∃ C₃ c₃ ε₃ : ℝ, 0 < C₃ ∧ 0 < c₃ ∧ 0 < ε₃ ∧
    ∀ m : ℕ, 1 ≤ m →
      (Erdos142.r 3 (3 ^ m) : ℝ) ≤ C₃ * (3 : ℝ) ^ m * Real.exp (-c₃ * (m : ℝ) ^ ε₃)

/-- `(k - 1)`-progression-rich `k`-AP-free subsets on ternary intervals `[1, 3^m]` satisfy a
stretched-exponential density bound. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k →
      S.card < 2 * (((Finset.Icc 1 (3 ^ m) ×ˢ Finset.Icc 1 (3 ^ m)).filter
        (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S)).card) →
      (S.card : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

/-- Every `k`-AP-free subset of `Finset.Icc 1 N` has cardinality at most `r k N`. -/
lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨A, hA, _, rfl⟩
  exact (Finset.card_le_card hA).trans (by simp)

/-- Existence of an extremal `k`-AP-free subset of `Finset.Icc 1 N` of cardinality `r k N`. -/
lemma exists_extremizer (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let E : Set ℕ := {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT ⟨_, _, hcard, _⟩
    have hTe : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    rw [hTe] at hcard
    simp at hcard
    rw [← hcard]
    norm_num
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    exact (Finset.card_le_card hA).trans (by simp)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

/-- Trivial upper bound `r k N <= N`. -/
lemma r_le_self (k N : ℕ) : r k N ≤ N := by
  obtain ⟨S, hS, _, hcard⟩ := exists_extremizer k N
  rw [← hcard]
  exact (Finset.card_le_card hS).trans (by simp)

/-- Shifting down a `k`-AP-free subset by `a` preserves `IsAPOfLengthFree k`. -/
lemma isAPFree_shift_down {k a : ℕ} {S : Finset ℕ}
    (hge : ∀ x ∈ S, a ≤ x) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (fun x => x - a) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hT ⟨b, d, hcard, hmem⟩
  let f : ℕ → ℕ := fun y => y + a
  have hf_inj : Function.Injective f := fun x y h => by dsimp only [f] at h; omega
  have hsub : f '' T ⊆ (S : Set ℕ) := by
    rintro z ⟨y, hyT, rfl⟩
    have hyimg := hT hyT
    rw [Finset.mem_coe, Finset.mem_image] at hyimg
    obtain ⟨x, hxS, hxa⟩ := hyimg
    have hax := hge x hxS
    have : x - a + a = x := Nat.sub_add_cancel hax
    rwa [← hxa, show f (x - a) = x - a + a from rfl, this]
  have hT'_ap : (f '' T).IsAPOfLength k := by
    refine ⟨b + a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.Set.image f T hf_inj)]
      exact hcard
    · ext z
      simp only [Set.mem_image, hmem, Set.mem_ofPred_eq, f]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp [add_assoc, add_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨b + n • d, ⟨n, hn, rfl⟩, by simp [add_assoc, add_comm]⟩
  exact hfree (f '' T) hsub hT'_ap

/-- Monotonicity of `r k`: `M <= N -> r k M <= r k N`. -/
lemma r_mono {k M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k M
  rw [← hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

/-- Subadditivity of `r k`: `r k (M + L) <= r k M + r k L`. -/
lemma r_subadd (k M L : ℕ) : r k (M + L) ≤ r k M + r k L := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k (M + L)
  let S1 := S.filter (fun x => x ≤ M)
  let S2 := S.filter (fun x => ¬ x ≤ M)
  have hpart : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have hS1_sub : S1 ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
  have hS1_free : (S1 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have h1 : S1.card ≤ r k M := card_le_r hS1_sub hS1_free
  have hS2_ge : ∀ x ∈ S2, M ≤ x := fun x hx => by
    have := (Finset.mem_filter.mp hx).2; omega
  have hS2_free : (S2 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have hS2_inj : Set.InjOn (fun x => x - M) (S2 : Set ℕ) := by
    intro x hx y hy hEq
    have hxM := hS2_ge x (Finset.mem_coe.mp hx)
    have hyM := hS2_ge y (Finset.mem_coe.mp hy)
    dsimp only at hEq
    omega
  have hS2_img_sub : S2.image (fun x => x - M) ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
    have hxb := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS2_img_free := isAPFree_shift_down hS2_ge hS2_free
  have h2 : S2.card ≤ r k L := by
    rw [← Finset.card_image_of_injOn hS2_inj]
    exact card_le_r hS2_img_sub hS2_img_free
  omega

/-- Ternary multiplication bound: `r k (3 * M) <= 3 * r k M`. -/
lemma r_three_mul_le (k M : ℕ) : r k (3 * M) ≤ 3 * r k M := by
  have h1 := r_subadd k (M + M) M
  have h2 := r_subadd k M M
  have h3 : 3 * M = M + M + M := by omega
  rw [h3]
  omega

/-- Transfer a stretched-exponential saving on ternary powers `3^m` (`m >= 1`) to all `N >= 2`. -/
lemma ternary_scale_transfer (k : ℕ) {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε)
    (htern : ∀ m : ℕ, 1 ≤ m → (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
      ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by
  have hlog3_gt : (1 : ℝ) / 2 < Real.log 3 := by
    have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have h2log3_gt1 : (1 : ℝ) < 2 * Real.log 3 := by linarith
  let c' : ℝ := c / (2 * Real.log 3) ^ ε
  have hc' : 0 < c' := by positivity
  let C' : ℝ := max (3 * C) (Real.exp (c' * Real.log 2 ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', c', hC', hc', ?_⟩
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hr2 : (r k 2 : ℝ) ≤ 2 := by exact_mod_cast r_le_self k 2
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hexp_inv : Real.exp (c' * Real.log 2 ^ ε) * Real.exp (-c' * Real.log 2 ^ ε) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (r k 2 : ℝ) ≤ 2 := hr2
      _ = Real.exp (c' * Real.log 2 ^ ε) * 2 * Real.exp (-c' * Real.log 2 ^ ε) := by
          nlinarith [hexp_inv]
      _ ≤ C' * (2 : ℝ) * Real.exp (-c' * Real.log (2 : ℝ) ^ ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num)
  · let m : ℕ := Nat.log 3 N
    have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 3) (by omega : 3 ^ 1 ≤ N)
    have hlow : 3 ^ m ≤ N := Nat.pow_log_le_self 3 (by omega)
    have hhigh : N < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) N
    have hNle3m : N ≤ 3 * 3 ^ m := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      omega
    have hrN : (r k N : ℝ) ≤ 3 * (r k (3 ^ m) : ℝ) := by
      have h1 : r k N ≤ r k (3 * 3 ^ m) := r_mono hNle3m
      have h2 : r k (3 * 3 ^ m) ≤ 3 * r k (3 ^ m) := r_three_mul_le k (3 ^ m)
      exact_mod_cast h1.trans h2
    have htern_m := htern m hm1
    have hpow3_le_N : (3 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast hlow
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hN_lt_3m1 : (N : ℝ) < (3 : ℝ) ^ (m + 1) := by exact_mod_cast hhigh
    have hlog_le : Real.log (N : ℝ) ≤ (2 * Real.log 3) * (m : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((3 : ℝ) ^ (m + 1)) :=
        Real.log_le_log hNpos hN_lt_3m1.le
      rw [Real.log_pow] at h1
      have hm_dbl : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
      nlinarith [h1, hm_dbl, hlog3_gt]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hrpow : Real.log (N : ℝ) ^ ε ≤ (2 * Real.log 3) ^ ε * (m : ℝ) ^ ε := by
      calc
        Real.log (N : ℝ) ^ ε ≤ ((2 * Real.log 3) * (m : ℝ)) ^ ε :=
          Real.rpow_le_rpow hlogN_nn hlog_le hε.le
        _ = (2 * Real.log 3) ^ ε * (m : ℝ) ^ ε :=
          Real.mul_rpow (by positivity) hm_pos.le
    have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hrpow hc'.le
      have heq : c' * ((2 * Real.log 3) ^ ε * (m : ℝ) ^ ε) = c * (m : ℝ) ^ ε := by
        dsimp [c']
        have hne : (2 * Real.log 3) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (by positivity) ε).ne'
        field_simp [hne]
      linarith
    calc
      (r k N : ℝ) ≤ 3 * (r k (3 ^ m) : ℝ) := hrN
      _ ≤ 3 * (C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left htern_m (by norm_num)
      _ = (3 * C) * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by ring
      _ ≤ C' * (N : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul (le_max_left _ _) hpow3_le_N (by positivity) hC'.le
      _ ≤ C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Step-up induction across progression lengths `k >= 3` on ternary intervals `[1, 3^m]`. -/
lemma ternary_inductive_bound (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ k : ℕ, 3 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ m : ℕ, 1 ≤ m → (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h2
  | succ k hk3 ih =>
    obtain ⟨C₁, c₁, ε₁, hC₁, hc₁, hε₁, hprev⟩ := ih
    have hk4 : 4 ≤ k + 1 := by omega
    obtain ⟨C₂, c₂, ε₂, hC₂, hc₂, hε₂, hrich⟩ := h3 (k + 1) hk4
    let C : ℝ := max (2 * C₁) C₂
    let c : ℝ := min c₁ c₂
    let ε : ℝ := min ε₁ ε₂
    have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hc : 0 < c := lt_min hc₁ hc₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    refine ⟨C, c, ε, hC, hc, hε, ?_⟩
    intro m hm
    obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer (k + 1) (3 ^ m)
    rw [← hcard]
    let P := (Finset.Icc 1 (3 ^ m) ×ˢ Finset.Icc 1 (3 ^ m)).filter
      (fun p => ∀ i < k + 1 - 1, p.1 + i * p.2 ∈ S)
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rcases le_or_gt (2 * P.card) S.card with hsp | hrc
    · have hsp_nat : S.card ≤ 2 * r k (3 ^ m) := by
        simpa [Nat.add_sub_cancel] using h1 (k + 1) (3 ^ m) S hk4 hS hsp
      have hsp_real : (S.card : ℝ) ≤ 2 * (r k (3 ^ m) : ℝ) := by exact_mod_cast hsp_nat
      have hp_m := hprev m hm
      have hrpow1 : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₁ :=
        Real.rpow_le_rpow_of_exponent_le hm1R (min_le_left _ _)
      have hexp1 : Real.exp (-c₁ * (m : ℝ) ^ ε₁) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have : c * (m : ℝ) ^ ε ≤ c₁ * (m : ℝ) ^ ε₁ :=
          mul_le_mul (min_le_left _ _) hrpow1 (by positivity) hc₁.le
        linarith
      calc
        (S.card : ℝ) ≤ 2 * (r k (3 ^ m) : ℝ) := hsp_real
        _ ≤ 2 * (C₁ * (3 : ℝ) ^ m * Real.exp (-c₁ * (m : ℝ) ^ ε₁)) :=
            mul_le_mul_of_nonneg_left hp_m (by norm_num)
        _ = (2 * C₁) * (3 : ℝ) ^ m * Real.exp (-c₁ * (m : ℝ) ^ ε₁) := by ring
        _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
            apply mul_le_mul _ hexp1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hrc_m := hrich m hm S hS hfree hrc
      have hrpow2 : (m : ℝ) ^ ε ≤ (m : ℝ) ^ ε₂ :=
        Real.rpow_le_rpow_of_exponent_le hm1R (min_le_right _ _)
      have hexp2 : Real.exp (-c₂ * (m : ℝ) ^ ε₂) ≤ Real.exp (-c * (m : ℝ) ^ ε) := by
        apply Real.exp_le_exp.mpr
        have : c * (m : ℝ) ^ ε ≤ c₂ * (m : ℝ) ^ ε₂ :=
          mul_le_mul (min_le_right _ _) hrpow2 (by positivity) hc₂.le
        linarith
      calc
        (S.card : ℝ) ≤ C₂ * (3 : ℝ) ^ m * Real.exp (-c₂ * (m : ℝ) ^ ε₂) := hrc_m
        _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by
            apply mul_le_mul _ hexp2 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  intro h1 h2 h3 k hk
  obtain ⟨C, c, ε, hC, hc, hε, htern⟩ := ternary_inductive_bound h1 h2 h3 k (by omega)
  obtain ⟨C', c', hC', hc', hall⟩ := ternary_scale_transfer k hC hc hε htern
  exact ⟨C', c', ε, hC', hc', hε, hall⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7
