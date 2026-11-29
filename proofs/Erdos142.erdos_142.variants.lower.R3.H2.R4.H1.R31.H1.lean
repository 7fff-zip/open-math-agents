import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R31.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R31
-- Base change for summability along geometric scales, for a nonnegative monotone g and bases a, b >= 2.
-- Put m(j) = Nat.clog a (b^j), so b^j <= a^m(j) <= a * b^j.  Monotonicity gives
--   g(b^j) / b^j <= a * g(a^m(j)) / a^m(j).
-- Since b^a > a, m(j + a) > m(j): every fiber of m lies in an interval of length a, so it has at most a elements.
-- Hence every partial sum of the b-series is at most a * a * (sum of the a-series), and a series of nonnegative
-- terms with bounded partial sums is summable.

namespace OMAW1BaseChange


theorem base_change : ∀ (g : ℕ → ℝ) (a b : ℕ), (∀ n, 0 ≤ g n) → Monotone g → 2 ≤ a → 2 ≤ b →
    Summable (fun j : ℕ ↦ g (a ^ j) / (a : ℝ) ^ j) →
    Summable (fun j : ℕ ↦ g (b ^ j) / (b : ℝ) ^ j) := by
  intro g a b hg hmono ha hb hS
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hG0 : ∀ i, 0 ≤ g (a ^ i) / (a : ℝ) ^ i := fun i => div_nonneg (hg _) (by positivity)
  -- m j = the least exponent with b^j ≤ a^(m j)
  have hlow : ∀ j, b ^ j ≤ a ^ Nat.clog a (b ^ j) := fun j => Nat.le_pow_clog ha1 _
  have hup : ∀ j, a ^ Nat.clog a (b ^ j) ≤ a * b ^ j := by
    intro j
    have hbj : 0 < b ^ j := pow_pos (by omega) j
    by_cases hj : b ^ j ≤ 1
    · rw [Nat.clog_of_right_le_one hj, pow_zero]
      nlinarith
    · have hlt := Nat.pow_pred_clog_lt_self ha1 (show 1 < b ^ j by omega)
      have hmpos : 0 < Nat.clog a (b ^ j) := Nat.clog_pos ha1 (by omega)
      have e : Nat.clog a (b ^ j) = (Nat.clog a (b ^ j)).pred + 1 := by
        rw [Nat.pred_eq_sub_one]; omega
      rw [e, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left a hlt.le
  have hterm : ∀ j, g (b ^ j) / (b : ℝ) ^ j ≤
      (a : ℝ) * (g (a ^ Nat.clog a (b ^ j)) / (a : ℝ) ^ Nat.clog a (b ^ j)) := by
    intro j
    have h1 : g (b ^ j) ≤ g (a ^ Nat.clog a (b ^ j)) := hmono (hlow j)
    have hbpos : (0 : ℝ) < (b : ℝ) ^ j := by positivity
    have hampos : (0 : ℝ) < (a : ℝ) ^ Nat.clog a (b ^ j) := by positivity
    have h2 : (a : ℝ) ^ Nat.clog a (b ^ j) ≤ (a : ℝ) * (b : ℝ) ^ j := by exact_mod_cast hup j
    rw [div_le_iff₀ hbpos]
    calc g (b ^ j) ≤ g (a ^ Nat.clog a (b ^ j)) := h1
      _ = g (a ^ Nat.clog a (b ^ j)) / (a : ℝ) ^ Nat.clog a (b ^ j) * (a : ℝ) ^ Nat.clog a (b ^ j) := by
          field_simp
      _ ≤ g (a ^ Nat.clog a (b ^ j)) / (a : ℝ) ^ Nat.clog a (b ^ j) * ((a : ℝ) * (b : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h2 (hG0 _)
      _ = (a : ℝ) * (g (a ^ Nat.clog a (b ^ j)) / (a : ℝ) ^ Nat.clog a (b ^ j)) * (b : ℝ) ^ j := by ring
  have hjump : ∀ j, Nat.clog a (b ^ j) < Nat.clog a (b ^ (j + a)) := by
    intro j
    rw [Nat.lt_clog_iff_pow_lt ha1]
    have h2a : a < b ^ a := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb a)
    calc a ^ Nat.clog a (b ^ j) ≤ a * b ^ j := hup j
      _ < b ^ a * b ^ j := Nat.mul_lt_mul_of_pos_right h2a (pow_pos (by omega) j)
      _ = b ^ (j + a) := by ring
  have hmmono : ∀ x y : ℕ, x ≤ y → Nat.clog a (b ^ x) ≤ Nat.clog a (b ^ y) := fun x y hxy =>
    Nat.clog_mono_right a (Nat.pow_le_pow_right (by omega) hxy)
  have hfib : ∀ n i, ((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).card ≤ a := by
    intro n i
    by_cases hne : ((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).Nonempty
    · have hj0mem := Finset.min'_mem _ hne
      have hmj0 := (Finset.mem_filter.mp hj0mem).2
      have hsub : (Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i) ⊆
          Finset.Ico (((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).min' hne)
            (((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).min' hne + a) := by
        intro j hj
        have hjm := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_Ico]
        refine ⟨Finset.min'_le _ _ hj, ?_⟩
        by_contra hge
        have hge' := Nat.le_of_not_lt hge
        have h1 := hmmono _ _ hge'
        have h2 := hjump (((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).min' hne)
        omega
      calc _ ≤ (Finset.Ico (((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).min' hne)
            (((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).min' hne + a)).card :=
            Finset.card_le_card hsub
        _ = a := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  apply summable_of_sum_range_le (c := (a : ℝ) * ((a : ℝ) * ∑' i, g (a ^ i) / (a : ℝ) ^ i))
  · intro j
    exact div_nonneg (hg _) (by positivity)
  · intro n
    calc ∑ j ∈ Finset.range n, g (b ^ j) / (b : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range n, (a : ℝ) * (g (a ^ Nat.clog a (b ^ j)) / (a : ℝ) ^ Nat.clog a (b ^ j)) :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = (a : ℝ) * ∑ j ∈ Finset.range n, (g (a ^ Nat.clog a (b ^ j)) / (a : ℝ) ^ Nat.clog a (b ^ j)) := by
          rw [Finset.mul_sum]
      _ ≤ (a : ℝ) * ((a : ℝ) * ∑' i, g (a ^ i) / (a : ℝ) ^ i) := by
          apply mul_le_mul_of_nonneg_left _ hapos.le
          rw [Finset.sum_comp (fun i => g (a ^ i) / (a : ℝ) ^ i) (fun j => Nat.clog a (b ^ j))]
          calc ∑ i ∈ (Finset.range n).image (fun j => Nat.clog a (b ^ j)),
                ((Finset.range n).filter (fun j => Nat.clog a (b ^ j) = i)).card • (g (a ^ i) / (a : ℝ) ^ i)
              ≤ ∑ i ∈ (Finset.range n).image (fun j => Nat.clog a (b ^ j)),
                (a : ℝ) * (g (a ^ i) / (a : ℝ) ^ i) := by
                apply Finset.sum_le_sum
                intro i _
                rw [nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib n i) (hG0 i)
            _ = (a : ℝ) * ∑ i ∈ (Finset.range n).image (fun j => Nat.clog a (b ^ j)),
                (g (a ^ i) / (a : ℝ) ^ i) := by rw [Finset.mul_sum]
            _ ≤ (a : ℝ) * ∑' i, g (a ^ i) / (a : ℝ) ^ i := by
                apply mul_le_mul_of_nonneg_left _ hapos.le
                exact hS.sum_le_tsum _ (fun i _ => hG0 i)
end OMAW1BaseChange

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31.H1 := by
  intro g a b hg hmono ha hb hS
  exact OMAW1BaseChange.base_change g a b hg hmono ha hb hS
