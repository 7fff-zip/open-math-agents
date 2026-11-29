import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1
import Mathlib

/-!
# Step: some translate of `S ⊆ [1, N]` has `∑ log² x / x ≥ |S| log³ N / (10 N)`

For `N ≥ 16` and `S ⊆ [1, N]` there are `T ⊆ [1, N]` and `u, v` with `T + u ⊆ S + v` and
`|S| log³ N ≤ 10 N ∑_{x ∈ T} log² x / x` (`main`).

Proof. For `τ < 2 N` let `T_τ = {x ∈ [1, N] : x + N = s + τ for some s ∈ S}`. Every `x ∈ [1, N]` lies in exactly
`|S|` of the sets `T_τ` (`fiber_card`), so the sums over the `T_τ` add up to `|S| W` with
`W = ∑_{x ≤ N} log² x / x` (`double_count`), and one of the `2 N` translates has sum at least `|S| W / (2 N)`.
Finally `log³ N ≤ 5 W` for `N ≥ 16`: `log³ (x + 1) - log³ x ≤ (15 / 4) log² (x + 1) / (x + 1)` for `x ≥ 4`
(`cube_step`), so `log³ N - log³ 4 ≤ (15 / 4) W` by telescoping (`cube_le`), and `log³ N ≥ 8 log³ 4`.
-/

namespace E142LogSq

open Finset

/-- the weight `log² x / x` -/
noncomputable def w (x : ℕ) : ℝ := (Real.log (x : ℝ)) ^ 2 / x

lemma w_nonneg (x : ℕ) : 0 ≤ w x := by
  unfold w
  positivity

/-- `log³ (x + 1) - log³ x ≤ (15 / 4) log² (x + 1) / (x + 1)` for `x ≥ 4`. -/
lemma cube_step (x : ℕ) (hx : 4 ≤ x) :
    Real.log ((x + 1 : ℕ) : ℝ) ^ 3 - Real.log (x : ℝ) ^ 3 ≤ 15 / 4 * w (x + 1) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx4 : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.log ((x + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.log (x : ℝ) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact Real.log_nonneg (by linarith)
  have hab : b ≤ a := by
    rw [ha, hb]
    refine Real.log_le_log hx0 ?_
    push_cast
    linarith
  have hd : a - b ≤ 1 / x := by
    have h1 : a - b = Real.log (((x + 1 : ℕ) : ℝ) / x) := by
      rw [ha, hb, Real.log_div hx1.ne' hx0.ne']
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((x + 1 : ℕ) : ℝ) / x by positivity)
    have h3 : ((x + 1 : ℕ) : ℝ) / x - 1 = 1 / x := by
      push_cast
      field_simp
      ring
    rw [h1]
    linarith
  have h3 : a ^ 3 - b ^ 3 ≤ 3 * a ^ 2 * (a - b) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hab))
      (by linarith : (0 : ℝ) ≤ 2 * a + b)]
  have h4 : (1 : ℝ) / x ≤ (5 / 4) / ((x + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hx0 hx1]
    push_cast
    linarith
  have ha2 : 0 ≤ 3 * a ^ 2 := by positivity
  rw [← ha, ← hb]
  calc a ^ 3 - b ^ 3 ≤ 3 * a ^ 2 * (a - b) := h3
    _ ≤ 3 * a ^ 2 * ((5 / 4) / ((x + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hd.trans h4) ha2
    _ = 15 / 4 * w (x + 1) := by
        unfold w
        rw [← ha]
        ring

/-- Telescoping: `log³ N - log³ 4 ≤ (15 / 4) ∑_{x ≤ N} log² x / x`. -/
lemma cube_le (N : ℕ) (hN : 4 ≤ N) :
    Real.log (N : ℝ) ^ 3 - Real.log 4 ^ 3 ≤ 15 / 4 * ∑ x ∈ Finset.Icc 1 N, w x := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h : (0 : ℝ) ≤ ∑ x ∈ Finset.Icc 1 4, w x := Finset.sum_nonneg (fun x _ => w_nonneg x)
    have e : Real.log ((4 : ℕ) : ℝ) = Real.log 4 := by norm_num
    rw [e, sub_self]
    exact mul_nonneg (by norm_num) h
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have := cube_step n hn
    linarith

/-- `log³ N ≤ 5 ∑_{x ≤ N} log² x / x` for `N ≥ 16`. -/
lemma W_lower (N : ℕ) (hN : 16 ≤ N) :
    Real.log (N : ℝ) ^ 3 ≤ 5 * ∑ x ∈ Finset.Icc 1 N, w x := by
  have h1 := cube_le N (by omega)
  have hb : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have ha : 2 * Real.log 4 ≤ Real.log (N : ℝ) := by
    rw [← h16]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h2 : (2 * Real.log 4) ^ 3 ≤ Real.log (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) ha 3
  have e : (2 * Real.log 4) ^ 3 = 8 * Real.log 4 ^ 3 := by ring
  rw [e] at h2
  linarith [pow_pos hb 3]

/-- For `x ∈ [1, N]` the translates `τ < 2 N` with `x + N = s + τ` for some `s ∈ S` correspond to `S`. -/
lemma fiber_card (N x : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hx : x ∈ Finset.Icc 1 N) :
    ((Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)).card = S.card := by
  have hx' := Finset.mem_Icc.1 hx
  have e : (Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)
      = S.image (fun s => x + N - s) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, s, hs, h⟩
      exact ⟨s, hs, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      have := Finset.mem_Icc.1 (hS hs)
      exact ⟨by omega, s, hs, by omega⟩
  rw [e]
  refine Finset.card_image_of_injOn (fun s hs s' hs' h => ?_)
  have h1 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs))
  have h2 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs'))
  have h' : x + N - s = x + N - s' := h
  omega

/-- Double counting over the `2 N` translates. -/
lemma double_count (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    ∑ τ ∈ Finset.range (2 * N),
        ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = (S.card : ℝ) * ∑ x ∈ Finset.Icc 1 N, w x := by
  calc ∑ τ ∈ Finset.range (2 * N),
        ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ Finset.Icc 1 N,
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) :=
        Finset.sum_congr rfl (fun τ _ => Finset.sum_filter _ _)
    _ = ∑ x ∈ Finset.Icc 1 N, ∑ τ ∈ Finset.range (2 * N),
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) := Finset.sum_comm
    _ = ∑ x ∈ Finset.Icc 1 N, (S.card : ℝ) * w x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, fiber_card N x S hS hx, nsmul_eq_mul]
    _ = (S.card : ℝ) * ∑ x ∈ Finset.Icc 1 N, w x := by rw [Finset.mul_sum]

theorem main : ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    ∃ (T : Finset ℕ) (u v : ℕ), T ⊆ Finset.Icc 1 N ∧ (∀ x ∈ T, ∃ s ∈ S, x + u = s + v) ∧
      (S.card : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        10 * (N : ℝ) * ∑ x ∈ T, (Real.log (x : ℝ)) ^ 2 / x := by
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN S hS
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hW := W_lower N hN
  have hdc := double_count N S hS
  obtain ⟨τ, hτ, hle⟩ : ∃ τ ∈ Finset.range (2 * N),
      (S.card : ℝ) * (∑ x ∈ Finset.Icc 1 N, w x) / (2 * N) ≤
        ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [hdc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp
  refine ⟨(Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), N, τ,
    Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
  have hF : ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ),
        (Real.log (x : ℝ)) ^ 2 / x
      = ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := rfl
  rw [hF]
  rw [div_le_iff₀ (by positivity)] at hle
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hW hS0
  nlinarith [h1, hle]

end E142LogSq

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1.H2 :=
  E142LogSq.main
