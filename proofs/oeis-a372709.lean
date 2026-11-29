import OMAStatements.S_oeis_a372709
import Mathlib

namespace A372709Proof
open OMA.S_oeis_a372709 Finset Filter Topology

lemma count_le (m n : ℕ) (hm : m ≠ 0) (h : m ≤ n * n) : count m ≤ 2 * n := by
  unfold count
  rw [← Finset.card_filter_add_card_filter_not (s := m.divisors) (fun e => e ≤ n)]
  have h1 : (m.divisors.filter (fun e => e ≤ n)).card ≤ n := by
    calc (m.divisors.filter (fun e => e ≤ n)).card ≤ (Finset.Icc 1 n).card := by
          apply Finset.card_le_card
          intro e he
          rw [Finset.mem_filter] at he
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_mem_divisors he.1, he.2⟩
      _ = n := by simp
  have h2 : (m.divisors.filter (fun e => ¬ e ≤ n)).card ≤ n := by
    calc (m.divisors.filter (fun e => ¬ e ≤ n)).card ≤ (Finset.Icc 1 n).card := by
          apply Finset.card_le_card_of_injOn (fun e => m / e)
          · intro e he
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at he
            obtain ⟨⟨hd, -⟩, hn⟩ := he
            simp only [Finset.coe_Icc, Set.mem_Icc]
            obtain ⟨c, rfl⟩ := hd
            have he0 : 0 < e := by omega
            rw [Nat.mul_div_cancel_left c he0]
            constructor
            · rcases Nat.eq_zero_or_pos c with hc | hc
              · simp [hc] at hm
              · exact hc
            · by_contra hc
              rw [not_le] at hc
              nlinarith
          · intro a ha b hb hab
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha hb
            have := congrArg (fun x => m / x) hab
            simp only at this
            rwa [Nat.div_div_self ha.1.1 hm, Nat.div_div_self hb.1.1 hm] at this
      _ = n := by simp
  omega

lemma count_mul_ge (j k : ℕ) : count (k+1) ≤ count ((j+1)*(k+1)) := by
  unfold count
  apply Finset.card_le_card
  apply Nat.divisors_subset_of_dvd
  · positivity
  · exact dvd_mul_left (k+1) (j+1)

lemma sum_count_ge (n : ℕ) : ∑ e ∈ range n, n / (e+1) ≤ ∑ k ∈ range n, count (k+1) := by
  have h1 : ∀ e ∈ range n, n / (e+1) = ∑ k ∈ range n, if (e+1) ∣ (k+1) then 1 else 0 := by
    intro e _
    rw [Finset.sum_boole, Nat.card_multiples]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.sum_boole]
  unfold count
  simp only [Nat.cast_id]
  apply Finset.card_le_card_of_injOn (fun e => e + 1)
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at he
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨he.2, by omega⟩
  · intro a _ b _ hab
    simpa using hab

lemma sq_ge (n : ℕ) : n * ∑ e ∈ range n, n / (e+1) ≤ square count n := by
  unfold square
  calc n * ∑ e ∈ range n, n / (e+1) ≤ n * ∑ k ∈ range n, count (k+1) :=
        Nat.mul_le_mul (le_refl n) (sum_count_ge n)
    _ = ∑ j ∈ range n, ∑ k ∈ range n, count (k+1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ j ∈ range n, ∑ k ∈ range n, count ((j+1)*(k+1)) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        exact count_mul_ge j k

lemma row_le (n : ℕ) : row count n ≤ 2 * n * n := by
  unfold row
  calc ∑ k ∈ range n, count (n * (k+1)) ≤ ∑ k ∈ range n, 2 * n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        apply count_le
        · apply Nat.mul_ne_zero <;> omega
        · exact Nat.mul_le_mul (le_refl n) hk
    _ = 2 * n * n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

def D (n : ℕ) : ℕ := ∑ j ∈ range n, count ((j+1)*(j+1))

lemma D_le (n : ℕ) : D n ≤ 2 * n * n := by
  unfold D
  calc ∑ j ∈ range n, count ((j+1)*(j+1)) ≤ ∑ j ∈ range n, 2 * n := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have := count_le ((j+1)*(j+1)) (j+1) (by positivity) le_rfl
        omega
    _ = 2 * n * n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

lemma key (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) (n : ℕ) :
    2 * ∑ j ∈ range n, ∑ k ∈ range (j+1), f j k =
      ∑ j ∈ range n, ∑ k ∈ range n, f j k + ∑ j ∈ range n, f j j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => ∑ k ∈ range (j+1), f j k), mul_add, ih,
        Finset.sum_range_succ (fun j => ∑ k ∈ range (n+1), f j k),
        Finset.sum_range_succ (fun j => f j j)]
    have e2 : ∑ j ∈ range n, ∑ k ∈ range (n+1), f j k =
        ∑ j ∈ range n, ∑ k ∈ range n, f j k + ∑ j ∈ range n, f n j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_range_succ, hf j n]
    rw [e2, Finset.sum_range_succ (fun k => f n k)]
    ring

lemma two_tri (n : ℕ) : 2 * triangle count n = square count n + D n := by
  have := key (fun j k => count ((j+1)*(k+1))) (fun a b => by simp only [mul_comm]) n
  simpa [triangle, row, square, D] using this

lemma harm_le (n : ℕ) :
    (n:ℝ)^2 * (∑ i ∈ range n, (1 / ((i:ℝ) + 1)) - 1) ≤ (square count n : ℝ) := by
  have h1 : ((n * ∑ e ∈ range n, n / (e+1) : ℕ) : ℝ) ≤ (square count n : ℝ) := by
    exact_mod_cast sq_ge n
  have h2 : ∀ e ∈ range n, (n:ℝ) * (1 / ((e:ℝ) + 1)) - 1 ≤ ((n / (e+1) : ℕ) : ℝ) := by
    intro e _
    have k1 : n < (e+1) * (n / (e+1) + 1) := by
      have := Nat.div_add_mod n (e+1)
      have := Nat.mod_lt n (Nat.succ_pos e)
      nlinarith
    have k2 : (n:ℝ) < ((e:ℝ)+1) * (((n / (e+1) : ℕ) : ℝ) + 1) := by exact_mod_cast k1
    have hpos : (0:ℝ) < (e:ℝ) + 1 := by positivity
    rw [mul_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  have h3 : ∑ e ∈ range n, ((n:ℝ) * (1 / ((e:ℝ) + 1)) - 1) ≤ ∑ e ∈ range n, ((n / (e+1) : ℕ) : ℝ) :=
    Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at h3
  push_cast at h1
  have hn : (0:ℝ) ≤ n := by positivity
  nlinarith

lemma g_tendsto :
    Tendsto (fun n : ℕ => (square count n : ℝ) / (n:ℝ)^2) atTop atTop := by
  have hH := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hH1 := tendsto_atTop_add_const_right atTop (-1:ℝ) hH
  apply tendsto_atTop_mono' atTop _ hH1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0:ℝ) < (n:ℝ)^2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [le_div_iff₀ hpos]
  have := harm_le n
  linarith

lemma ratio_le (a : ℕ → ℕ) (ha : ∀ n, a n ≤ 2 * n * n) (n : ℕ) :
    (a n : ℝ) / square count n ≤ 2 * ((square count n : ℝ) / (n:ℝ)^2)⁻¹ := by
  rw [inv_div]
  have h1 : (a n : ℝ) ≤ 2 * (n:ℝ)^2 := by
    have := ha n
    have : ((a n : ℕ) : ℝ) ≤ ((2 * n * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    nlinarith
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma ratio_tendsto (a : ℕ → ℕ) (ha : ∀ n, a n ≤ 2 * n * n) :
    Tendsto (fun n : ℕ => (a n : ℝ) / square count n) atTop (𝓝 0) := by
  have hg := g_tendsto.inv_tendsto_atTop
  have hg2 : Tendsto (fun n : ℕ => 2 * ((square count n : ℝ) / (n:ℝ)^2)⁻¹) atTop (𝓝 0) := by
    have := hg.const_mul 2
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg2
  · intro n
    positivity
  · intro n
    exact ratio_le a ha n

end A372709Proof

open A372709Proof OMA.S_oeis_a372709 Finset Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a372709.main := by
  refine ⟨ratio_tendsto (row count) row_le, ?_⟩
  have hD := ratio_tendsto D D_le
  have hlim : Tendsto (fun n : ℕ => 1/2 + 1/2 * ((D n : ℝ) / square count n)) atTop (𝓝 (1/2)) := by
    have := (hD.const_mul (1/2:ℝ)).const_add (1/2:ℝ)
    simpa using this
  apply hlim.congr'
  have hpos := g_tendsto.eventually_gt_atTop 0
  filter_upwards [hpos] with n hn
  have hS : (square count n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hn
    exact lt_irrefl _ hn
  have hT : (2:ℝ) * (triangle count n : ℝ) = square count n + D n := by
    exact_mod_cast two_tri n
  field_simp
  linarith
