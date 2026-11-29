import OMAStatements.S_oeis_a258667
import Mathlib

/-!
Proof of the asymptotic conjecture of OEIS A258667 (seat 9 = 2r+1 with r = 4).

Method. With (n-1)! = (n-1-k)! (n-1)_k, a(n)/(n-1)! is the series over k of
(-1)^k I(n,k)/(n-1)_k, where I(n,k) is the inner binomial sum of the formula. For fixed k the
j = 0 term of I(n,k) is C(2n-k-8, k), whose quotient by (n-1)_k tends to 2^k/k!, and the
other terms are at most 4^4 C(2n, k-1), negligible against (n-1)_k. Every term is bounded by
(r+1) 4^r 3^k/k! since (2n-k)_k <= 3^k (n-1)_k for k < n, so Tannery's theorem (dominated
convergence for series) gives a(n)/(n-1)! -> sum of (-2)^k/k! = e^(-2). The conjectured expression
divided by e^(-2)(n-1)! is n/(n-2) times 1 + S(n), where |S(n)| <= e/(n-1), so it tends to 1 as well.

Attribution. The overall strategy (dominated convergence against a multiple of 3^k/k!, the
comparison (2n-k)_k <= 3^k (n-1)_k and the lemma C(m, k-j) <= C(m+j, k)) follows Google
DeepMind's AlphaProof Nexus proof for the sister entry A258667, file
APNOutputs/OEIS/oeis_A258667_conjecture_0.lean of google-deepmind/alphaproof-nexus-results (commit
0647711a71183c1ea492ad60860776617ce1ea88), Copyright 2026 Google LLC, used under the Apache
License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The lemmas here are rewritten
for a general seat 2r+1.
-/

namespace MenageAsym

open Filter Asymptotics Finset
open scoped Topology

/-- The inner sum of the Shevelev-Moses formula for the seat 2r+1 clockwise of the wife. -/
def I (r n k : ℕ) : ℕ :=
  ∑ j ∈ Icc (k + r + 1 - n) (min k r),
    Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j)

/-- The alternating outer sum of the formula. -/
def M (r n : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1) ^ k * ((n - k - 1).factorial : ℤ) * (I r n k : ℤ)

/-- The k-th term of M r n / (n - 1)!. -/
noncomputable def T (r n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (I r n k : ℝ) / ((n - 1).descFactorial k : ℝ)

theorem choose_le_choose_add (m k j : ℕ) : Nat.choose m (k - j) ≤ Nat.choose (m + j) k := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j k with h | h
    · have e : k - j = (k - (j + 1)) + 1 := by omega
      have h1 : Nat.choose m (k - (j + 1)) ≤ Nat.choose (m + 1) (k - j) := by
        rw [e, Nat.choose_succ_succ]; exact Nat.le_add_right _ _
      have h2 := ih (m + 1)
      rw [show m + 1 + j = m + (j + 1) by ring] at h2
      exact h1.trans h2
    · have e : k - (j + 1) = 0 := by omega
      rw [e, Nat.choose_zero_right]
      exact Nat.choose_pos (by omega)

theorem desc_le (A B : ℕ) : ∀ k : ℕ, (∀ i < k, A - i ≤ 3 * (B - i)) →
    A.descFactorial k ≤ 3 ^ k * B.descFactorial k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    calc (A - k) * A.descFactorial k ≤ (3 * (B - k)) * (3 ^ k * B.descFactorial k) :=
          Nat.mul_le_mul h2 h1
      _ = 3 ^ k * 3 * ((B - k) * B.descFactorial k) := by ring

theorem I_le (r n k : ℕ) (hk : k < n) :
    I r n k ≤ (r + 1) * 4 ^ r * Nat.choose (2 * n - k) k := by
  unfold I
  have hterm : ∀ j ∈ Icc (k + r + 1 - n) (min k r),
      Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j) ≤
        4 ^ r * Nat.choose (2 * n - k) k := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjk : j ≤ k := le_trans hj.2 (min_le_left _ _)
    have hjr : j ≤ r := le_trans hj.2 (min_le_right _ _)
    apply Nat.mul_le_mul
    · calc Nat.choose (2 * r - j) j ≤ 2 ^ (2 * r - j) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ r := by rw [pow_mul]; norm_num
    · calc Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j)
          ≤ Nat.choose (2 * n + j - (k + 2 * r + 2) + j) k := choose_le_choose_add _ _ _
        _ ≤ Nat.choose (2 * n - k) k := Nat.choose_le_choose _ (by omega)
  calc ∑ j ∈ Icc (k + r + 1 - n) (min k r),
        Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j)
      ≤ ∑ j ∈ Icc (k + r + 1 - n) (min k r), 4 ^ r * Nat.choose (2 * n - k) k :=
        Finset.sum_le_sum hterm
    _ = (Icc (k + r + 1 - n) (min k r)).card * (4 ^ r * Nat.choose (2 * n - k) k) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (r + 1) * (4 ^ r * Nat.choose (2 * n - k) k) := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]; omega
    _ = (r + 1) * 4 ^ r * Nat.choose (2 * n - k) k := by ring

/-- The dominating sequence. -/
noncomputable def bnd (r k : ℕ) : ℝ := ((r + 1) * 4 ^ r : ℝ) * (3 ^ k / (k.factorial : ℝ))

theorem bnd_summable (r : ℕ) : Summable (bnd r) :=
  (Real.summable_pow_div_factorial 3).mul_left _

theorem T_bound (r n k : ℕ) : ‖T r n k‖ ≤ bnd r k := by
  have hb : 0 ≤ bnd r k := by unfold bnd; positivity
  rcases Nat.lt_or_ge k n with hk | hk
  · have hpos : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    unfold T bnd
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : (I r n k : ℝ) ≤ ((r + 1) * 4 ^ r : ℝ) * (Nat.choose (2 * n - k) k : ℝ) := by
      exact_mod_cast I_le r n k hk
    have h2 : ((2 * n - k).descFactorial k : ℝ) ≤ 3 ^ k * ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast desc_le (2 * n - k) (n - 1) k (fun i hi => by omega)
    have h3 : ((2 * n - k).descFactorial k : ℝ) =
        (k.factorial : ℝ) * (Nat.choose (2 * n - k) k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
    have h4 : (Nat.choose (2 * n - k) k : ℝ) ≤ 3 ^ k / (k.factorial : ℝ) *
        ((n - 1).descFactorial k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hfac]; nlinarith
    calc (I r n k : ℝ) ≤ ((r + 1) * 4 ^ r : ℝ) * (Nat.choose (2 * n - k) k : ℝ) := h1
      _ ≤ ((r + 1) * 4 ^ r : ℝ) * (3 ^ k / (k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((r + 1) * 4 ^ r : ℝ) * (3 ^ k / (k.factorial : ℝ)) * ((n - 1).descFactorial k : ℝ) := by
          ring
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hI : I r 0 k = 0 := by
        unfold I
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      unfold T
      rw [hI, Nat.cast_zero, mul_zero, zero_div, norm_zero]
      exact hb
    · have h0 : (n - 1).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      unfold T
      rw [h0, Nat.cast_zero, div_zero, norm_zero]
      exact hb

/-- (2n - a - k) / (n - b - k) tends to 2. -/
theorem factor_lim (a b : ℕ) :
    Tendsto (fun n : ℕ => ((2 * n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) atTop (𝓝 2) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + -(b : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) + (2 * (b : ℝ) - a) / ((n : ℝ) + -(b : ℝ))) atTop
      (𝓝 (2 + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (a + b + 1)] with n hn
  have hne : (n : ℝ) + -(b : ℝ) ≠ 0 := by
    have : (b : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
    intro h; linarith
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have hne' : (n : ℝ) - b ≠ 0 := by rwa [← sub_eq_add_neg] at hne
  rw [← sub_eq_add_neg, eq_div_iff hne', add_mul, div_mul_cancel₀ _ hne']
  ring

/-- (2n - a)_k / (n - b)_k tends to 2^k. -/
theorem ratio_lim (a b : ℕ) : ∀ k : ℕ,
    Tendsto (fun n : ℕ => ((2 * n - a).descFactorial k : ℝ) / ((n - b).descFactorial k : ℝ))
      atTop (𝓝 (2 ^ k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hf := factor_lim (a + k) (b + k)
    have h := hf.mul ih
    rw [← pow_succ'] at h
    refine h.congr' ?_
    filter_upwards with n
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, Nat.sub_sub, Nat.sub_sub]

theorem I_split (r n k : ℕ) (hn : k + r + 1 ≤ n) :
    I r n k = Nat.choose (2 * n - (k + 2 * r + 2)) k +
      ∑ j ∈ Ioc 0 (min k r),
        Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j) := by
  unfold I
  rw [show k + r + 1 - n = 0 by omega, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp

theorem E_le (r n k : ℕ) (hn : k + r + 1 ≤ n) :
    ∑ j ∈ Ioc 0 (min k r),
        Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j) ≤
      r * 4 ^ r * Nat.choose (2 * n) (k - 1) := by
  have hterm : ∀ j ∈ Ioc 0 (min k r),
      Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j) ≤
        4 ^ r * Nat.choose (2 * n) (k - 1) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hjk : j ≤ k := le_trans hj.2 (min_le_left _ _)
    have hjr : j ≤ r := le_trans hj.2 (min_le_right _ _)
    apply Nat.mul_le_mul
    · calc Nat.choose (2 * r - j) j ≤ 2 ^ (2 * r - j) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ r := by rw [pow_mul]; norm_num
    · have e : k - j = (k - 1) - (j - 1) := by omega
      rw [e]
      calc Nat.choose (2 * n + j - (k + 2 * r + 2)) ((k - 1) - (j - 1))
          ≤ Nat.choose (2 * n + j - (k + 2 * r + 2) + (j - 1)) (k - 1) :=
            choose_le_choose_add _ _ _
        _ ≤ Nat.choose (2 * n) (k - 1) := Nat.choose_le_choose _ (by omega)
  calc ∑ j ∈ Ioc 0 (min k r),
        Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j)
      ≤ ∑ j ∈ Ioc 0 (min k r), 4 ^ r * Nat.choose (2 * n) (k - 1) := Finset.sum_le_sum hterm
    _ = (Ioc 0 (min k r)).card * (4 ^ r * Nat.choose (2 * n) (k - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ r * (4 ^ r * Nat.choose (2 * n) (k - 1)) := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Ioc]; omega
    _ = r * 4 ^ r * Nat.choose (2 * n) (k - 1) := by ring

theorem choose_div_lim (a b k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.choose (2 * n - a) k : ℝ) / ((n - b).descFactorial k : ℝ))
      atTop (𝓝 (2 ^ k / (k.factorial : ℝ))) := by
  have h := (ratio_lim a b k).div_const (k.factorial : ℝ)
  refine h.congr' ?_
  filter_upwards with n
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hD : ((2 * n - a).descFactorial k : ℝ) = (k.factorial : ℝ) * (Nat.choose (2 * n - a) k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
  rw [hD, div_right_comm, mul_div_cancel_left₀ _ hf]

theorem T_lim (r k : ℕ) :
    Tendsto (fun n => T r n k) atTop (𝓝 ((-2 : ℝ) ^ k / (k.factorial : ℝ))) := by
  rcases k with _ | m
  · have : (fun n => T r n 0) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (r + 1)] with n hn
      unfold T
      rw [I_split r n 0 (by omega)]
      simp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).congr' this.symm
  · set k := m + 1 with hk
    -- main part
    have hA := choose_div_lim (k + 2 * r + 2) 1 k
    -- error part: C(2n, m) / (n-1)_(m+1) -> 0
    have hB0 := choose_div_lim 0 1 m
    have hC : Tendsto (fun n : ℕ => (1 : ℝ) / ((n - 1 - m : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n - 1 - m : ℕ) : ℝ)) atTop atTop := by
        apply tendsto_natCast_atTop_atTop.comp
        exact tendsto_atTop_atTop.mpr fun b => ⟨b + m + 1, fun n hn => by omega⟩
      exact tendsto_const_nhds.div_atTop h1
    have hB : Tendsto (fun n : ℕ => (Nat.choose (2 * n) m : ℝ) / ((n - 1).descFactorial k : ℝ))
        atTop (𝓝 0) := by
      have := hB0.mul hC
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards with n
      rw [hk, Nat.descFactorial_succ, Nat.cast_mul, show 2 * n - 0 = 2 * n by omega]
      rw [div_mul_div_comm, mul_one, mul_comm ((n - 1 - m : ℕ) : ℝ)]
    have hE : Tendsto (fun n : ℕ =>
        ((∑ j ∈ Ioc 0 (min k r),
          Nat.choose (2 * r - j) j * Nat.choose (2 * n + j - (k + 2 * r + 2)) (k - j) : ℕ) : ℝ) /
          ((n - 1).descFactorial k : ℝ)) atTop (𝓝 0) := by
      have hB' := hB.const_mul ((r * 4 ^ r : ℕ) : ℝ)
      rw [mul_zero] at hB'
      apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hB'
      filter_upwards [eventually_ge_atTop (k + r + 1)] with n hn
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := E_le r n k hn
      rw [show k - 1 = m by omega] at this
      exact_mod_cast this
    have hsum := (hA.add hE).const_mul ((-1 : ℝ) ^ k)
    rw [add_zero, ← mul_div_assoc, ← mul_pow, show (-1 : ℝ) * 2 = -2 by norm_num] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (k + r + 1)] with n hn
    unfold T
    rw [I_split r n k hn, Nat.cast_add]
    ring

theorem exp_sum : ∑' k : ℕ, (-2 : ℝ) ^ k / (k.factorial : ℝ) = Real.exp (-2) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tsum_eq

theorem M_ratio (r n : ℕ) (hn : 1 ≤ n) :
    (M r n : ℝ) / ((n - 1).factorial : ℝ) = ∑' k, T r n k := by
  rw [tsum_eq_sum (s := range n)]
  · unfold M
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    unfold T
    have hfac := Nat.factorial_mul_descFactorial (n := n - 1) (k := k) (by omega)
    have hpos : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < ((n - 1 - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [show n - k - 1 = n - 1 - k by omega, ← hfac, Nat.cast_mul]
    field_simp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    unfold T
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, div_zero]

theorem M_equiv (r : ℕ) :
    IsEquivalent atTop (fun n => (M r n : ℝ)) (fun n => Real.exp (-2) * ((n - 1).factorial : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have h := tendsto_tsum_of_dominated_convergence (bnd_summable r) (T_lim r)
    (Eventually.of_forall fun n k => T_bound r n k)
  rw [exp_sum] at h
  have h2 := h.div_const (Real.exp (-2))
  rw [div_self (Real.exp_pos _).ne'] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← M_ratio r n hn, Pi.div_apply]
  have : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- The bracket 1 + sum of (-1)^k / (k! (n-1)_k), k = 1 .. n-1. -/
noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n - 1), (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))

theorem S_lim : Tendsto S atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp 1 / ((n : ℝ) + -1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm' _ h1
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (0 : ℝ) < (n : ℝ) + -1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold S
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Icc 1 (n - 1),
      ‖(-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ))‖ ≤
        (1 : ℝ) ^ k / (k.factorial : ℝ) / ((n : ℝ) + -1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hd : ((n : ℝ) + -1) ≤ ((n - 1).descFactorial k : ℝ) := by
      have e : (n - 1).descFactorial k = (n - 1) * (n - 2).descFactorial (k - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [show n - 1 = n - 2 + 1 by omega, Nat.succ_descFactorial_succ]
        simp
      have hp : 1 ≤ (n - 2).descFactorial (k - 1) := Nat.descFactorial_pos.mpr (by omega)
      have : (n - 1 : ℕ) ≤ (n - 1).descFactorial k := by
        rw [e]; exact Nat.le_mul_of_pos_right _ hp
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) + -1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hc]; exact_mod_cast this
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hdp : (0 : ℝ) < ((n - 1).descFactorial k : ℝ) := lt_of_lt_of_le hn1 hd
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
      abs_of_pos (mul_pos hf hdp), div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hd hf.le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hn1.le
  calc ∑ k ∈ Icc 1 (n - 1), (1 : ℝ) ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ range n, (1 : ℝ) ^ k / (k.factorial : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k _ _; positivity
    _ ≤ Real.exp 1 := Real.sum_le_exp_of_nonneg zero_le_one n

/-- The asymptotic expression of the conjecture. -/
noncomputable def asym (n : ℕ) : ℝ :=
  Real.exp (-2) * ((n.factorial : ℝ) / ((n : ℝ) - 2)) * (1 + S n)

theorem asym_equiv :
    IsEquivalent atTop asym (fun n => Real.exp (-2) * ((n - 1).factorial : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + -2)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (-2 : ℝ)
  have h2 := h1.mul (S_lim.const_add 1)
  rw [add_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hne : ((m : ℝ) + 1 - 2) ≠ 0 := by intro h; linarith
  have hne' : ((m : ℝ) + 1 + -2) ≠ 0 := by intro h; linarith
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  simp only [Pi.div_apply, asym, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp
  ring

end MenageAsym

open Filter Asymptotics

theorem a258667_bridge : ∀ᶠ n in atTop,
    (MenageAsym.M 4 n : ℝ) = ((OMA.S_oeis_a258667.a n : ℤ) : ℝ) := by
  filter_upwards [eventually_ge_atTop 6] with n hn
  congr 1
  unfold OMA.S_oeis_a258667.a MenageAsym.M MenageAsym.I
  rw [if_neg (by omega)]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a258667.main := by
  have h := (MenageAsym.M_equiv 4).trans MenageAsym.asym_equiv.symm
  exact h.congr_left a258667_bridge
