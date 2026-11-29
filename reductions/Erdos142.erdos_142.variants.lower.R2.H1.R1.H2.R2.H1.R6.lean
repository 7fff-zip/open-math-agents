import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1
-- Credit: @drdedge

/-!
# Ternary-Scale Transfer and Sparse-3-AP Elimination for r_4(N) vs r_3(N)

Previously we needed the asymptotic relative density bound
(r 4 N : ℝ) <= C * N * ((r 3 N : ℝ) / N) ^ θ with θ > 1 / 2 for eventually all N.
This file proves unconditionally:
1. Monotonicity, subadditivity, ternary doubling bound (`r k (3 * M) <= 3 * r k M`),
   and positivity `1 <= r 3 M` for `1 <= M` (`r_three_pos`).
2. Complete elimination of the 3-AP-sparse regime via exponent clamping `θ' = min θ (3 / 4)`:
   for any 4-AP-free extremizer `S ⊆ Icc 1 (3^m)` whose positive-step 3-AP count satisfies
   `2 * T_3(S) <= S.card`, `H1` gives `S.card <= 2 * r 3 (3^m) <= 2 * 3^m * (r 3 (3^m) / 3^m) ^ θ'`.
3. All-scale ternary transfer (`3^m <= N < 3 * 3^m` for `N >= 3`) lifting ternary-scale
   comparisons to eventually all `N`.
It now suffices to prove:
- `H1`: the 3-AP-sparse alteration bound `S.card <= 2 * r 3 M` (`2 * T_3(S) <= S.card`), and
- `H2`: the 3-AP-rich ternary relative density comparison on `[1, 3^m]`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6

open Erdos142 Finset Filter Real

/-- Sparse 3-AP hypergraph alteration bound: if `S ⊆ Icc 1 M` contains at most `|S| / 2`
positive-step 3-term arithmetic progressions `(a, a+d, a+2d)`, then `|S| <= 2 * r 3 M`. -/
def H1 : Prop :=
  ∀ (M : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 M →
    2 * (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) ≤ S.card →
    S.card ≤ 2 * Erdos142.r 3 M

/-- Relative 4-AP vs 3-AP density comparison restricted to ternary intervals `[1, 3^m]` (`m >= 1`)
and 4-AP-free subsets with strictly more than `|S| / 2` positive-step 3-APs. -/
def H2 : Prop :=
  ∃ θ C₀ : ℝ, 1 / 2 < θ ∧ 0 < C₀ ∧
    ∀ m : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (3 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree 4 →
      S.card < 2 * (((Finset.Icc 1 (3 ^ m) ×ˢ Finset.Icc 1 (3 ^ m)).filter
        (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) →
      (S.card : ℝ) ≤ C₀ * ((3 ^ m : ℕ) : ℝ) *
        ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ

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

/-- Positivity `1 <= r 3 M` for all `1 <= M` (since `{1}` is 3-AP-free). -/
lemma r_three_pos {M : ℕ} (hM : 1 ≤ M) : 1 ≤ r 3 M := by
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 M := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    intro T hT ⟨_, _, hcard, _⟩
    have hsub1 : T ⊆ ({1} : Set ℕ) := by simpa using hT
    have hcard_le : ENat.card T ≤ 1 := by
      calc
        ENat.card T ≤ ENat.card ({1} : Set ℕ) :=
          ENat.card_le_card_of_injective (Set.inclusion_injective hsub1)
        _ = 1 := by simp
    rw [hcard] at hcard_le
    exact absurd hcard_le (by decide)
  simpa using card_le_r hsub hfree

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
    obtain ⟨hxS, _⟩ := Finset.mem_filter.mp hx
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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨θ, C₀, hθ, hC₀, hrich⟩ := h2
  let θ' : ℝ := min θ (3 / 4 : ℝ)
  have hθ' : 1 / 2 < θ' := lt_min hθ (by norm_num)
  have hθ'_pos : 0 < θ' := by linarith
  have hθ'_le1 : θ' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let C₁ : ℝ := max (2 : ℝ) C₀
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have htern : ∀ m : ℕ, 1 ≤ m →
      (r 4 (3 ^ m) : ℝ) ≤ C₁ * ((3 ^ m : ℕ) : ℝ) *
        ((r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ' := by
    intro m hm
    obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer 4 (3 ^ m)
    rw [← hcard]
    have h3m_pos_nat : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast h3m_pos_nat
    have hr3_pos : (0 : ℝ) < (r 3 (3 ^ m) : ℝ) := by
      exact_mod_cast (r_three_pos h3m_pos_nat)
    have hr3_le : (r 3 (3 ^ m) : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (r_le_self 3 (3 ^ m))
    let x : ℝ := (r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)
    have hx_pos : 0 < x := div_pos hr3_pos h3m_pos
    have hx_le1 : x ≤ 1 := (div_le_one h3m_pos).mpr hr3_le
    let P := (Finset.Icc 1 (3 ^ m) ×ˢ Finset.Icc 1 (3 ^ m)).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)
    rcases le_or_gt (2 * P.card) S.card with hsp | hrc
    · have hsp_nat : S.card ≤ 2 * r 3 (3 ^ m) := h1 (3 ^ m) S hS hsp
      have hsp_real : (S.card : ℝ) ≤ 2 * (r 3 (3 ^ m) : ℝ) := by exact_mod_cast hsp_nat
      have hx_le_pow : x ≤ x ^ θ' := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 hθ'_le1
      have h2r : 2 * (r 3 (3 ^ m) : ℝ) = 2 * ((3 ^ m : ℕ) : ℝ) * x := by
        dsimp [x]
        field_simp [h3m_pos.ne']
      calc
        (S.card : ℝ) ≤ 2 * (r 3 (3 ^ m) : ℝ) := hsp_real
        _ = 2 * ((3 ^ m : ℕ) : ℝ) * x := h2r
        _ ≤ C₁ * ((3 ^ m : ℕ) : ℝ) * x ^ θ' := by
            apply mul_le_mul _ hx_le_pow hx_pos.le (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) h3m_pos.le
    · have hrc_m := hrich m hm S hS hfree hrc
      have hx_pow : x ^ θ ≤ x ^ θ' :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (min_le_left _ _)
      calc
        (S.card : ℝ) ≤ C₀ * ((3 ^ m : ℕ) : ℝ) * x ^ θ := hrc_m
        _ ≤ C₁ * ((3 ^ m : ℕ) : ℝ) * x ^ θ' := by
            apply mul_le_mul _ hx_pow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) h3m_pos.le
  refine ⟨θ', 3 * (3 : ℝ) ^ θ' * C₁, hθ', by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with N hN3
  let m : ℕ := Nat.log 3 N
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 3) (by omega : 3 ^ 1 ≤ N)
  have hlow : 3 ^ m ≤ N := Nat.pow_log_le_self 3 (by omega)
  have hhigh : N < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) N
  have hNle3m : N ≤ 3 * 3 ^ m := by
    have : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
    omega
  have hr4 : (r 4 N : ℝ) ≤ 3 * (r 4 (3 ^ m) : ℝ) := by
    exact_mod_cast (r_mono hNle3m).trans (r_three_mul_le 4 (3 ^ m))
  have hr3 : (r 3 (3 ^ m) : ℝ) ≤ (r 3 N : ℝ) := by
    exact_mod_cast (r_mono hlow : r 3 (3 ^ m) ≤ r 3 N)
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h3m_le_N : ((3 ^ m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlow
  have hN_le_3m3 : (N : ℝ) ≤ 3 * ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast hNle3m
  have hx_le : (r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ) ≤ 3 * ((r 3 N : ℝ) / (N : ℝ)) := by
    rw [div_le_iff₀ h3m_pos]
    have hne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hr3_eq : (r 3 N : ℝ) = (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) := by field_simp [hne]
    calc
      (r 3 (3 ^ m) : ℝ) ≤ (r 3 N : ℝ) := hr3
      _ = (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) := hr3_eq
      _ ≤ (3 * ((3 ^ m : ℕ) : ℝ)) * ((r 3 N : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hN_le_3m3 (by positivity)
      _ = 3 * ((r 3 N : ℝ) / (N : ℝ)) * ((3 ^ m : ℕ) : ℝ) := by ring
  have hrpow_le : ((r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ' ≤
      (3 : ℝ) ^ θ' * ((r 3 N : ℝ) / (N : ℝ)) ^ θ' := by
    calc
      ((r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ'
          ≤ (3 * ((r 3 N : ℝ) / (N : ℝ))) ^ θ' :=
            Real.rpow_le_rpow (by positivity) hx_le hθ'_pos.le
      _ = (3 : ℝ) ^ θ' * ((r 3 N : ℝ) / (N : ℝ)) ^ θ' :=
          Real.mul_rpow (by norm_num) (by positivity)
  have htern_m := htern m hm1
  calc
    (r 4 N : ℝ) ≤ 3 * (r 4 (3 ^ m) : ℝ) := hr4
    _ ≤ 3 * (C₁ * ((3 ^ m : ℕ) : ℝ) *
          ((r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ') :=
        mul_le_mul_of_nonneg_left htern_m (by norm_num)
    _ ≤ 3 * (C₁ * (N : ℝ) * ((3 : ℝ) ^ θ' * ((r 3 N : ℝ) / (N : ℝ)) ^ θ')) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3m_le_N hC₁.le) hrpow_le (by positivity)
          (by positivity)
    _ = 3 * (3 : ℝ) ^ θ' * C₁ * (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) ^ θ' := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6
