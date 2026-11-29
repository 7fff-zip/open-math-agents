import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9

/-!
Summability of the dyadic densities controls their mass on the window
(j/2, j]. Splitting an interval into two equal halves makes the densities
nonincreasing, so each term on the window bounds its last term from above.
The window estimate follows the ternary argument in R3.H2.R3.H1.R3.H2.R4.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3

open Erdos142 Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Summable (fun j : ℕ ↦ (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, r k (2 * M) ≤ 2 * r k M

lemma olivier {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j) (hanti : Antitone a) (hs : Summable a)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, (m : ℝ) * a m ≤ ε := by
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop (2 * (s.sup id) + 2)] with m hm
  have hdisj : Disjoint (Finset.Ioc (m / 2) m) s := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    have h1 : j ≤ s.sup id := Finset.le_sup (f := id) hjs
    have h2 := (Finset.mem_Ioc.mp hj).1
    omega
  have hsum := hs' (Finset.Ioc (m / 2) m) hdisj
  rw [Real.norm_eq_abs] at hsum
  have hsum' : ∑ j ∈ Finset.Ioc (m / 2) m, a j < ε / 2 := (le_abs_self _).trans_lt hsum
  have hlow : ((m - m / 2 : ℕ) : ℝ) * a m ≤ ∑ j ∈ Finset.Ioc (m / 2) m, a j := by
    calc ((m - m / 2 : ℕ) : ℝ) * a m = ∑ _j ∈ Finset.Ioc (m / 2) m, a m := by simp
      _ ≤ ∑ j ∈ Finset.Ioc (m / 2) m, a j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hanti (Finset.mem_Ioc.mp hj).2
  have hhalf : (m : ℝ) / 2 ≤ ((m - m / 2 : ℕ) : ℝ) := by
    have h : m ≤ 2 * (m - m / 2) := by omega
    have h' : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have := mul_le_mul_of_nonneg_right hhalf (h0 m)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9.H1 := by
  intro hs hd k hk
  let a := fun j : ℕ ↦ (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
  have h0 (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have ha : Antitone a := by
    apply antitone_nat_of_succ_le
    intro j
    have hr : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by
      rw [pow_succ, mul_comm]
      exact_mod_cast hd k hk (2 ^ j)
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [olivier h0 ha (hs k hk) (ε / 2) (by positivity)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hj.trans_lt (by linarith)

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3
