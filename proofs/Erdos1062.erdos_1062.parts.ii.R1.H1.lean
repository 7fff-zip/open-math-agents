import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1
import Mathlib

/-! Monotonicity and the 1-Lipschitz bound for the fork-free extremal function, and the
transfer of the limit from the square subsequence to all `n`. -/

namespace ForkLip

open Filter
open scoped Topology Classical

open Erdos1062

/-- The predicate whose greatest witness is `f n`. -/
def P (n k : ℕ) : Prop := ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k

lemma f_eq (n : ℕ) : f n = Nat.findGreatest (P n) n := by
  unfold f P; congr

lemma P_zero (n : ℕ) : P n 0 :=
  ⟨∅, Set.empty_subset _, fun a ha => absurd ha (Set.notMem_empty a), Set.ncard_empty _⟩

lemma f_le (n : ℕ) : f n ≤ n := by rw [f_eq]; exact Nat.findGreatest_le n

lemma f_spec (n : ℕ) : P n (f n) := by
  rw [f_eq]; exact Nat.findGreatest_spec (Nat.zero_le n) (P_zero n)

lemma ncard_Icc_le {n : ℕ} {A : Set ℕ} (h : A ⊆ Set.Icc 1 n) : A.ncard ≤ n := by
  have h1 : A.ncard ≤ (Set.Icc 1 n).ncard := Set.ncard_le_ncard h (Set.finite_Icc 1 n)
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at h1
  omega

lemma f_mono_succ (n : ℕ) : f n ≤ f (n + 1) := by
  obtain ⟨A, hA, hff, hc⟩ := f_spec n
  have hA' : A ⊆ Set.Icc 1 (n + 1) :=
    hA.trans (Set.Icc_subset_Icc le_rfl (Nat.le_succ n))
  rw [f_eq (n + 1)]
  apply Nat.le_findGreatest (by have := f_le n; omega)
  exact ⟨A, hA', hff, hc⟩

lemma f_succ_le (n : ℕ) : f (n + 1) ≤ f n + 1 := by
  obtain ⟨A, hA, hff, hc⟩ := f_spec (n + 1)
  set A' := A \ {n + 1} with hA'def
  have hsub : A' ⊆ Set.Icc 1 n := by
    intro x hx
    have hx1 := hA hx.1
    have hx2 : x ≠ n + 1 := hx.2
    exact ⟨hx1.1, by have := hx1.2; omega⟩
  have hff' : ForkFree A' := by
    intro a ha
    apply (hff a ha.1).anti
    intro b hb
    exact ⟨⟨hb.1.1.1, hb.1.2⟩, hb.2⟩
  have hcard : A.ncard ≤ A'.ncard + 1 := by
    have := Set.ncard_le_ncard_diff_add_ncard A {n + 1} (Set.finite_singleton _)
    rwa [Set.ncard_singleton] at this
  have hle : A'.ncard ≤ f n := by
    rw [f_eq n]
    exact Nat.le_findGreatest (ncard_Icc_le hsub) ⟨A', hsub, hff', rfl⟩
  omega

lemma f_mono {n m : ℕ} (h : n ≤ m) : f n ≤ f m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (f_mono_succ _)

lemma f_lip {n m : ℕ} (h : n ≤ m) : f m ≤ f n + (m - n) := by
  induction h with
  | refl => simp
  | step hle ih =>
    rename_i k
    have := f_succ_le k
    have hk : n ≤ k := hle
    show f (k + 1) ≤ f n + (k + 1 - n)
    omega

/-- The distance bound `|f n / n - f (k²) / k²| ≤ 2 / k` for `k = √n`, `n ≥ 1`. -/
lemma dist_le (n : ℕ) (hn : 1 ≤ n) :
    dist ((f (Nat.sqrt n ^ 2) : ℝ) / ((Nat.sqrt n ^ 2 : ℕ) : ℝ)) ((f n : ℝ) / (n : ℝ)) ≤
      2 / (Nat.sqrt n : ℝ) := by
  set k := Nat.sqrt n with hk
  have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by simpa using hn)
  have hkn : k ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hnk : n < (k + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n; rw [sq]; exact this
  have hgap : n - k ^ 2 ≤ 2 * k := by
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega
  have ha : f (k ^ 2) ≤ f n := f_mono hkn
  have hb : f n ≤ f (k ^ 2) + (n - k ^ 2) := f_lip hkn
  have haK : f (k ^ 2) ≤ k ^ 2 := f_le _
  -- move to reals
  set a : ℝ := (f (k ^ 2) : ℝ)
  set b : ℝ := (f n : ℝ)
  set N : ℝ := (n : ℝ)
  set K : ℝ := ((k ^ 2 : ℕ) : ℝ)
  have hK : K = (k : ℝ) ^ 2 := by simp [K]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hKN : K ≤ N := by simp only [K, N]; exact_mod_cast hkn
  have haR : a ≤ b := by simp only [a, b]; exact_mod_cast ha
  have hgapR : N - K ≤ 2 * k := by
    have h1 : ((n - k ^ 2 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast hgap
    rw [Nat.cast_sub hkn] at h1
    simpa [N, K] using h1
  have hbR : b ≤ a + (N - K) := by
    have h1 : ((f n : ℕ) : ℝ) ≤ ((f (k ^ 2) + (n - k ^ 2) : ℕ) : ℝ) := by exact_mod_cast hb
    rw [Nat.cast_add, Nat.cast_sub hkn] at h1
    simpa [a, b, N, K] using h1
  have haKR : a ≤ K := by simp only [a, K]; exact_mod_cast haK
  have ha0 : 0 ≤ a := by simp only [a]; positivity
  have hKpos : 0 < K := by rw [hK]; positivity
  have hNpos : 0 < N := lt_of_lt_of_le hKpos hKN
  rw [Real.dist_eq, div_sub_div _ _ hKpos.ne' hNpos.ne', abs_div,
    abs_of_pos (mul_pos hKpos hNpos), div_le_div_iff₀ (mul_pos hKpos hNpos) (by positivity)]
  have hK0 : 0 ≤ K := hKpos.le
  have hbound : |a * N - K * b| ≤ 2 * k * K := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hbR hK0, mul_nonneg (sub_nonneg.mpr hKN) ha0,
        mul_nonneg (sub_nonneg.mpr hKN) (sub_nonneg.mpr haKR),
        mul_le_mul_of_nonneg_left hgapR hK0]
    · nlinarith [mul_le_mul_of_nonneg_left haR hK0,
        mul_nonneg (sub_nonneg.mpr haKR) (sub_nonneg.mpr hKN),
        mul_le_mul_of_nonneg_left hgapR hK0]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  calc |a * N - K * b| * k ≤ 2 * k * K * k := mul_le_mul_of_nonneg_right hbound hk0
    _ = 2 * K * K := by rw [hK]; ring
    _ ≤ 2 * (K * N) := by nlinarith

lemma tendsto_sqrt : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b * b, fun a ha => Nat.le_sqrt.mpr ha⟩

theorem bridge : OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H1 := by
  rintro ⟨l, hl, hirr⟩
  refine ⟨l, ?_, hirr⟩
  have h1 : Tendsto (fun n : ℕ => (f (Nat.sqrt n ^ 2) : ℝ) / ((Nat.sqrt n ^ 2 : ℕ) : ℝ))
      atTop (𝓝 l) := hl.comp tendsto_sqrt
  apply h1.congr_dist
  have h0 : Tendsto (fun n : ℕ => 2 / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 2).comp tendsto_sqrt
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h0
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact dist_le n hn

end ForkLip

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H1 := ForkLip.bridge
