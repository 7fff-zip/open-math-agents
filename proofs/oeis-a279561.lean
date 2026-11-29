import OMAStatements.S_oeis_a279561

namespace OMA.S_oeis_a279561

open Finset

/-! ## Step 1: Ballot numbers and binomial identities -/

/-- Ballot-type count `G r s`: equals `1` when `r = 0`, and
`C(2r + s, r) - C(2r + s, r - 1)` when `r ≥ 1`. -/
private def G (r s : ℕ) : ℕ :=
  if r = 0 then 1 else (2 * r + s).choose r - (2 * r + s).choose (r - 1)

private lemma choose_pred_le (r s : ℕ) (hr : 1 ≤ r) :
    (2 * r + s).choose (r - 1) ≤ (2 * r + s).choose r := by
  have h1 := Nat.choose_succ_right_eq (2 * r + s) (r - 1)
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1] at h1
  have hle : r ≤ 2 * r + s - (r - 1) := by omega
  have hmul : (2 * r + s).choose (r - 1) * r ≤ (2 * r + s).choose r * r := by
    rw [h1]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Hockey-stick identity in the form `∑_{u < n} C(a + u, k) = C(a + n, k + 1) - C(a, k + 1)`. -/
private lemma hockey_stick (a k n : ℕ) :
    ∑ u ∈ Finset.range n, (a + u).choose k + a.choose (k + 1) = (a + n).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, show a + (n + 1) = (a + n) + 1 by omega,
        Nat.choose_succ_succ, add_comm]

/-- Diagonal hockey-stick: `∑_{r < n} C(a + r, r) = C(a + n, n - 1)` for `n ≥ 1`,
or equivalently `∑_{r ∈ range (K + 1)} C(a + r, r) = C(a + K + 1, K)`. -/
private lemma diag_hockey_stick (a K : ℕ) :
    ∑ r ∈ Finset.range (K + 1), (a + r).choose r = (a + K + 1).choose K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, show a + (K + 1) + 1 = (a + K + 1) + 1 by omega,
        Nat.choose_succ_succ, show a + (K + 1) = a + K + 1 by omega, add_comm]

/-- Recurrence for `G`: `G (L + 1) s = ∑ u ∈ Icc 1 (s + 1), G L u`. -/
private lemma G_succ (L s : ℕ) :
    G (L + 1) s = ∑ u ∈ Finset.Icc 1 (s + 1), G L u := by
  have hIcc : ∑ u ∈ Finset.Icc 1 (s + 1), G L u =
      ∑ u ∈ Finset.range (s + 1), G L (u + 1) := by
    have hset : Finset.Icc 1 (s + 1) = (Finset.range (s + 1)).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨u, hu, h⟩ => by omega⟩
    rw [hset, Finset.sum_image (fun _ _ _ _ h => by omega)]
  rw [hIcc]
  cases L with
  | zero =>
    simp only [G, one_ne_zero, ↓reduceIte, Nat.zero_add, mul_one, Nat.sub_self,
        Nat.choose_one_right, Nat.choose_zero_right, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
    omega
  | succ L =>
    have hG_step : ∀ u, G (L + 1) (u + 1) + (2 * (L + 1) + (u + 1)).choose L =
        (2 * (L + 1) + (u + 1)).choose (L + 1) := fun u => by
      simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Nat.sub_add_cancel (choose_pred_le (L + 1) (u + 1) (by omega))
    have hsum_add : ∑ u ∈ Finset.range (s + 1), G (L + 1) (u + 1) +
        ∑ u ∈ Finset.range (s + 1), (2 * (L + 1) + (u + 1)).choose L =
        ∑ u ∈ Finset.range (s + 1), (2 * (L + 1) + (u + 1)).choose (L + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => hG_step u
    have hhs1 : ∑ u ∈ Finset.range (s + 1), (2 * (L + 1) + (u + 1)).choose (L + 1) +
        (2 * L + 3).choose (L + 2) = (2 * L + 4 + s).choose (L + 2) := by
      have := hockey_stick (2 * L + 3) (L + 1) (s + 1)
      convert this using 1
      · congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1; omega
      · congr 1; omega
    have hhs2 : ∑ u ∈ Finset.range (s + 1), (2 * (L + 1) + (u + 1)).choose L +
        (2 * L + 3).choose (L + 1) = (2 * L + 4 + s).choose (L + 1) := by
      have := hockey_stick (2 * L + 3) L (s + 1)
      convert this using 1
      · congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1; omega
      · congr 1; omega
    have hsym : (2 * L + 3).choose (L + 2) = (2 * L + 3).choose (L + 1) := by
      rw [← Nat.choose_symm (by omega : L + 1 ≤ 2 * L + 3)]
      congr 1; omega
    have hG_lhs : G (L + 2) s + (2 * L + 4 + s).choose (L + 1) =
        (2 * L + 4 + s).choose (L + 2) := by
      simp only [G, Nat.succ_ne_zero, ↓reduceIte]
      have hle := choose_pred_le (L + 2) s (by omega)
      have heq : 2 * (L + 2) + s = 2 * L + 4 + s := by omega
      rw [heq] at hle ⊢
      exact Nat.sub_add_cancel hle
    rw [show L + 1 + 1 = L + 2 by omega]
    omega

/-- Weighted ballot identity for `A(n)`:
`∑_{m ∈ range j} m * (C(j - 1 + m, m) - C(j - 1 + m, m - 1)) = C(2j, j - 2)` for `j ≥ 2`. -/
private lemma A_ballot_sum (j : ℕ) (hj : 2 ≤ j) :
    ∑ m ∈ Finset.range j, m * G m (j - 1 - m) = (2 * j).choose (j - 2) := by
  -- Define partial sums `P k = ∑_{r ≤ k} G r (j - 1 - r) = C(j + k, k) - C(j + k, k - 1)` for `k < j`.
  have hP : ∀ k < j, ∑ r ∈ Finset.range (k + 1), G r (j - 1 - r) =
      (j + k).choose k - (if k = 0 then 0 else (j + k).choose (k - 1)) := by
    intro k hk
    induction k with
    | zero => simp [G]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hG : G (k + 1) (j - 1 - (k + 1)) =
          (j + k).choose (k + 1) - (j + k).choose k := by
        simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : 2 * (k + 1) + (j - 1 - (k + 1)) = j + k := by omega
        rw [h1]
      rw [hG]
      have hle1 : (j + k).choose k ≤ (j + k).choose (k + 1) := by
        have h1 := choose_pred_le (k + 1) (j - 1 - (k + 1)) (by omega)
        have heq : 2 * (k + 1) + (j - 1 - (k + 1)) = j + k := by omega
        simpa [heq] using h1
      have hpas1 : (j + (k + 1)).choose (k + 1) = (j + k).choose k + (j + k).choose (k + 1) := by
        rw [show j + (k + 1) = (j + k) + 1 by omega, Nat.choose_succ_succ]
      cases k with
      | zero =>
        simp only [zero_add, add_zero, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero,
            Nat.choose_one_right, one_ne_zero, Nat.sub_self] at hle1 hpas1 ⊢
        omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hle1 hpas1 ⊢
        have hle0 : (j + (k + 1)).choose k ≤ (j + (k + 1)).choose (k + 1) := by
          have h1 := choose_pred_le (k + 1) (j - (k + 1)) (by omega)
          have heq : 2 * (k + 1) + (j - (k + 1)) = j + (k + 1) := by omega
          simpa [heq] using h1
        have hpas2 : (j + (k + 1 + 1)).choose (k + 1) = (j + (k + 1)).choose k + (j + (k + 1)).choose (k + 1) := by
          rw [show j + (k + 1 + 1) = (j + (k + 1)) + 1 by omega, Nat.choose_succ_succ]
        omega
  -- Summation by parts: `∑_{m < j} m * g_m + ∑_{k < j - 1} P_k = (j - 1) * P_{j - 1}`
  have hsbp : ∑ m ∈ Finset.range j, m * G m (j - 1 - m) +
      ∑ k ∈ Finset.range (j - 1), ∑ r ∈ Finset.range (k + 1), G r (j - 1 - r) =
      (j - 1) * ∑ r ∈ Finset.range j, G r (j - 1 - r) := by
    have hsw : ∑ k ∈ Finset.range (j - 1), ∑ r ∈ Finset.range (k + 1), G r (j - 1 - r) =
        ∑ r ∈ Finset.range (j - 1), (j - 1 - r) * G r (j - 1 - r) := by
      have h1 : ∀ k ∈ Finset.range (j - 1),
          ∑ r ∈ Finset.range (k + 1), G r (j - 1 - r) =
          ∑ r ∈ Finset.range (j - 1), if r ≤ k then G r (j - 1 - r) else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      have : ((Finset.range (j - 1)).filter (fun k => r ≤ k)) = Finset.Ico r (j - 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    rw [hsw]
    have hsplit : ∑ m ∈ Finset.range j, m * G m (j - 1 - m) =
        ∑ m ∈ Finset.range (j - 1), m * G m (j - 1 - m) + (j - 1) * G (j - 1) (j - 1 - (j - 1)) := by
      conv_lhs => rw [show Finset.range j = Finset.range ((j - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ]
    have hsplitR : ∑ r ∈ Finset.range j, G r (j - 1 - r) =
        ∑ r ∈ Finset.range (j - 1), G r (j - 1 - r) + G (j - 1) (j - 1 - (j - 1)) := by
      conv_lhs => rw [show Finset.range j = Finset.range ((j - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ]
    rw [hsplit, hsplitR, mul_add, add_right_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [← add_mul, show r + (j - 1 - r) = j - 1 by omega]
  -- Evaluate `P_{j - 1}`
  have hPlast : ∑ r ∈ Finset.range j, G r (j - 1 - r) =
      (2 * j - 1).choose (j - 1) - (2 * j - 1).choose (j - 2) := by
    have h := hP (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega, show j + (j - 1) = 2 * j - 1 by omega] at h
    have hne : j - 1 ≠ 0 := by omega
    rw [if_neg hne, show j - 1 - 1 = j - 2 by omega] at h
    exact h
  -- Evaluate `∑_{k < j - 1} P_k`
  have hsumP : ∑ k ∈ Finset.range (j - 1), ∑ r ∈ Finset.range (k + 1), G r (j - 1 - r) =
      (2 * j - 1).choose (j - 2) - (if j = 2 then 0 else (2 * j - 1).choose (j - 3)) := by
    have hsub : ∀ k ∈ Finset.range (j - 1),
        (∑ r ∈ Finset.range (k + 1), G r (j - 1 - r)) +
        (if k = 0 then 0 else (j + k).choose (k - 1)) = (j + k).choose k := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hP k (by omega)]
      split_ifs with hk0
      · simp
      · apply Nat.sub_add_cancel
        have h1 := choose_pred_le k (j - k) (by omega)
        have heq : 2 * k + (j - k) = j + k := by omega
        simpa [heq] using h1
    have htot : ∑ k ∈ Finset.range (j - 1), (∑ r ∈ Finset.range (k + 1), G r (j - 1 - r)) +
        ∑ k ∈ Finset.range (j - 1), (if k = 0 then 0 else (j + k).choose (k - 1)) =
        ∑ k ∈ Finset.range (j - 1), (j + k).choose k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsub
    have hR : ∑ k ∈ Finset.range (j - 1), (j + k).choose k = (2 * j - 1).choose (j - 2) := by
      have := diag_hockey_stick j (j - 2)
      rw [show j - 2 + 1 = j - 1 by omega, show j + (j - 2) + 1 = 2 * j - 1 by omega] at this
      exact this
    have hL2 : ∑ k ∈ Finset.range (j - 1), (if k = 0 then 0 else (j + k).choose (k - 1)) =
        if j = 2 then 0 else (2 * j - 1).choose (j - 3) := by
      by_cases hj2 : j = 2
      · subst hj2; simp
      · rw [if_neg hj2]
        have h1 : j - 1 = (j - 2) + 1 := by omega
        rw [h1, Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have := diag_hockey_stick (j + 1) (j - 3)
        rw [show j - 3 + 1 = j - 2 by omega, show j + 1 + (j - 3) + 1 = 2 * j - 1 by omega] at this
        convert this using 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1; omega
    rw [hR, hL2] at htot
    omega
  -- Key identity: `(j - 1) * (C(2j - 1, j - 1) - C(2j - 1, j - 2)) = 2 * C(2j - 1, j - 2)`!
  have h2C : (j - 1) * ((2 * j - 1).choose (j - 1) - (2 * j - 1).choose (j - 2)) =
      2 * (2 * j - 1).choose (j - 2) := by
    have h1 := Nat.choose_succ_right_eq (2 * j - 1) (j - 2)
    rw [show j - 2 + 1 = j - 1 by omega, show 2 * j - 1 - (j - 2) = j + 1 by omega] at h1
    have hle : (2 * j - 1).choose (j - 2) ≤ (2 * j - 1).choose (j - 1) := by
      have := choose_pred_le (j - 1) 1 (by omega)
      have heq : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
      have heq2 : j - 1 - 1 = j - 2 := by omega
      simpa [heq, heq2] using this
    rw [Nat.mul_sub_left_distrib]
    have hmul : (j - 1) * (2 * j - 1).choose (j - 1) = (j + 1) * (2 * j - 1).choose (j - 2) := by
      linarith
    rw [hmul]
    have hstep : (j + 1) * (2 * j - 1).choose (j - 2) - (j - 1) * (2 * j - 1).choose (j - 2) =
        ((j + 1) - (j - 1)) * (2 * j - 1).choose (j - 2) := (Nat.sub_mul _ _ _).symm
    rw [hstep, show j + 1 - (j - 1) = 2 by omega]
  rw [hPlast, hsumP, h2C] at hsbp
  by_cases hj2 : j = 2
  · subst hj2; simp at hsbp ⊢; omega
  · rw [if_neg hj2] at hsbp
    have hpas : (2 * j).choose (j - 2) = (2 * j - 1).choose (j - 3) + (2 * j - 1).choose (j - 2) := by
      have h := Nat.choose_succ_succ (2 * j - 1) (j - 3)
      rw [show (2 * j - 1).succ = 2 * j by omega, show (j - 3).succ = j - 2 by omega] at h
      exact h
    have hle3 : (2 * j - 1).choose (j - 3) ≤ (2 * j - 1).choose (j - 2) := by
      have := choose_pred_le (j - 2) 3 (by omega)
      have heq : 2 * (j - 2) + 3 = 2 * j - 1 := by omega
      have heq2 : j - 2 - 1 = j - 3 := by omega
      simpa [heq, heq2] using this
    omega

/-- Power-of-two binomial sum: `∑_{r ≤ b} 2^{b - r} * C(a + r, r) = ∑_{j ≤ b} C(a + b + 1, j)`. -/
private lemma two_pow_choose_sum (a b : ℕ) :
    ∑ r ∈ Finset.range (b + 1), 2 ^ (b - r) * (a + r).choose r =
      ∑ j ∈ Finset.range (b + 1), (a + b + 1).choose j := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hL : ∑ r ∈ Finset.range (b + 2), 2 ^ (b + 1 - r) * (a + r).choose r =
        2 * ∑ r ∈ Finset.range (b + 1), 2 ^ (b - r) * (a + r).choose r +
        (a + b + 1).choose (b + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [← mul_assoc, show b + 1 - r = (b - r) + 1 by omega, pow_succ']
    rw [hL, ih]
    set n := a + b + 1
    have hR' : ∑ j ∈ Finset.range (b + 2), (n + 1).choose j =
        ∑ j ∈ Finset.range (b + 1), (n.choose j + n.choose (j + 1)) + n.choose 0 := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.choose_zero_right]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ => Nat.choose_succ_succ n j)
    rw [show a + (b + 1) + 1 = n + 1 by omega, hR', Finset.sum_add_distrib]
    have hshift : ∑ j ∈ Finset.range (b + 1), n.choose (j + 1) + n.choose 0 =
        ∑ j ∈ Finset.range (b + 1), n.choose j + n.choose (b + 1) := by
      rw [← Finset.sum_range_succ' (fun j => n.choose j) (b + 1), Finset.sum_range_succ]
    omega

/-- Key telescoping identity for `B(n)`:
`∑_{r ≤ m - 2} (2^{m - 1 - r} - 1) * G r (m - r) = C(2m, m - 2)` for `m ≥ 2`. -/
private lemma B_ballot_sum (m : ℕ) (hm : 2 ≤ m) :
    ∑ r ∈ Finset.range (m - 1), (2 ^ (m - 1 - r) - 1) * G r (m - r) = (2 * m).choose (m - 2) := by
  set b := m - 2 with hb_def
  have hb1 : b + 1 = m - 1 := by omega
  rw [← hb1]
  -- Split `(2^{b + 1 - r} - 1) * G r (m - r)` into `2 * 2^{b - r} * G - G`
  have hsplit : ∑ r ∈ Finset.range (b + 1), (2 ^ (b + 1 - r) - 1) * G r (m - r) +
      ∑ r ∈ Finset.range (b + 1), G r (m - r) =
      2 * ∑ r ∈ Finset.range (b + 1), 2 ^ (b - r) * G r (m - r) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hpow : 2 ^ (b + 1 - r) = 2 * 2 ^ (b - r) := by
      rw [show b + 1 - r = (b - r) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (b + 1 - r) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos), hpow, mul_assoc]
  -- 1. Evaluate `∑_{r ≤ b} G r (m - r) = C(2m - 1, m - 2) - C(2m - 1, m - 3)` (with 0 when `m = 2`)
  have hsumG : ∑ r ∈ Finset.range (b + 1), G r (m - r) =
      (2 * m - 1).choose b - (if b = 0 then 0 else (2 * m - 1).choose (b - 1)) := by
    have hstep : ∀ r ∈ Finset.range (b + 1),
        G r (m - r) + (if r = 0 then 0 else (m + r).choose (r - 1)) = (m + r).choose r := by
      intro r hr
      rw [Finset.mem_range] at hr
      cases r with
      | zero => simp [G]
      | succ r =>
        simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hle := choose_pred_le (r + 1) (m - (r + 1)) (by omega)
        have heq : 2 * (r + 1) + (m - (r + 1)) = m + (r + 1) := by omega
        rw [heq] at hle ⊢
        exact Nat.sub_add_cancel hle
    have htot : ∑ r ∈ Finset.range (b + 1), G r (m - r) +
        ∑ r ∈ Finset.range (b + 1), (if r = 0 then 0 else (m + r).choose (r - 1)) =
        ∑ r ∈ Finset.range (b + 1), (m + r).choose r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hstep
    have hR := diag_hockey_stick m b
    rw [show m + b + 1 = 2 * m - 1 by omega] at hR
    have hL2 : ∑ r ∈ Finset.range (b + 1), (if r = 0 then 0 else (m + r).choose (r - 1)) =
        if b = 0 then 0 else (2 * m - 1).choose (b - 1) := by
      cases hb : b with
      | zero => simp
      | succ b' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have h := diag_hockey_stick (m + 1) b'
        rw [show m + 1 + b' + 1 = 2 * m - 1 by omega] at h
        convert h using 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1; omega
    rw [hR, hL2] at htot
    omega
  -- 2. Evaluate `∑_{r ≤ b} 2^{b - r} * G r (m - r) = C(2m - 1, b)` using `two_pow_choose_sum`!
  have hsum2G : ∑ r ∈ Finset.range (b + 1), 2 ^ (b - r) * G r (m - r) = (2 * m - 1).choose b := by
    have hstep : ∀ r ∈ Finset.range (b + 1),
        2 ^ (b - r) * G r (m - r) + (if r = 0 then 0 else 2 ^ (b - r) * (m + r).choose (r - 1)) =
        2 ^ (b - r) * (m + r).choose r := by
      intro r hr
      rw [Finset.mem_range] at hr
      cases r with
      | zero => simp [G]
      | succ r =>
        simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hle : (m + (r + 1)).choose r ≤ (m + (r + 1)).choose (r + 1) := by
          have h1 := choose_pred_le (r + 1) (m - (r + 1)) (by omega)
          have heq : 2 * (r + 1) + (m - (r + 1)) = m + (r + 1) := by omega
          simpa [heq] using h1
        rw [show 2 * (r + 1) + (m - (r + 1)) = m + (r + 1) by omega,
            Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left _ hle)]
    have htot : ∑ r ∈ Finset.range (b + 1), 2 ^ (b - r) * G r (m - r) +
        ∑ r ∈ Finset.range (b + 1), (if r = 0 then 0 else 2 ^ (b - r) * (m + r).choose (r - 1)) =
        ∑ r ∈ Finset.range (b + 1), 2 ^ (b - r) * (m + r).choose r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hstep
    rw [two_pow_choose_sum m b, show m + b + 1 = 2 * m - 1 by omega] at htot
    cases hb : b with
    | zero =>
      rw [hb] at htot
      simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, ↓reduceIte,
          add_zero, Nat.choose_zero_right] at htot ⊢
      exact htot
    | succ b' =>
      rw [hb] at htot
      have hL2 : ∑ r ∈ Finset.range (b' + 2),
            (if r = 0 then 0 else 2 ^ (b' + 1 - r) * (m + r).choose (r - 1)) =
          ∑ j ∈ Finset.range (b' + 1), (2 * m - 1).choose j := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have h := two_pow_choose_sum (m + 1) b'
        rw [show m + 1 + b' + 1 = 2 * m - 1 by omega] at h
        convert h using 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        · congr 1; omega
        · congr 1; omega
      rw [hL2, Finset.sum_range_succ (fun j => (2 * m - 1).choose j) (b' + 1)] at htot
      omega
  rw [hsumG, hsum2G] at hsplit
  by_cases hb0 : b = 0
  · have hm2 : m = 2 := by omega
    subst hm2; simp [b] at hsplit ⊢; omega
  · rw [if_neg hb0] at hsplit
    have hpas : (2 * m).choose b = (2 * m - 1).choose (b - 1) + (2 * m - 1).choose b := by
      have h := Nat.choose_succ_succ (2 * m - 1) (b - 1)
      rw [show (2 * m - 1).succ = 2 * m by omega, show (b - 1).succ = b by omega] at h
      exact h
    have hle : (2 * m - 1).choose (b - 1) ≤ (2 * m - 1).choose b := by
      have := choose_pred_le b 3 (by omega)
      have heq : 2 * b + 3 = 2 * m - 1 := by omega
      simpa [heq] using this
    omega

/-! ## Step 2: Counting bounded weakly increasing sequences -/

/-- Weakly increasing sequences `f : Fin L → ℕ` with `f i ≤ i + s`. -/
private def IncBounded (L s : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun i : Fin L => Finset.range (i.val + s + 1)).filter Monotone

private lemma mem_IncBounded {L s : ℕ} {f : Fin L → ℕ} :
    f ∈ IncBounded L s ↔ Monotone f ∧ ∀ i : Fin L, f i ≤ i.val + s := by
  simp only [IncBounded, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

private lemma IncBounded_card (L s : ℕ) : (IncBounded L s).card = G L s := by
  induction L generalizing s with
  | zero =>
    have h1 : IncBounded 0 s = {Fin.elim0} := by
      ext f; simp only [mem_IncBounded, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    rw [h1, Finset.card_singleton]
    rfl
  | succ L ih =>
    rw [G_succ]
    -- Partition `IncBounded (L + 1) s` by `f 0 = v ∈ range (s + 1)`
    have hmaps : ∀ f ∈ IncBounded (L + 1) s, s + 1 - f 0 ∈ Finset.Icc 1 (s + 1) := by
      intro f hf
      have h0 := (mem_IncBounded.mp hf).2 0
      simp only [Fin.val_zero, zero_add] at h0
      rw [Finset.mem_Icc]; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    rw [← ih u]
    -- Bijection between `{f ∈ IncBounded (L + 1) s | s + 1 - f 0 = u}` and `IncBounded L u`
    let v := s + 1 - u
    have hv_le : v ≤ s := by omega
    have hu_eq : s + 1 - v = u := by omega
    apply Finset.card_bij (fun f _ i => f i.succ - v)
    · intro f hf
      simp only [Finset.mem_filter, mem_IncBounded] at hf
      rcases hf with ⟨⟨hmono, hbd⟩, hfu⟩
      have hf0 : f 0 = v := by
        have h0 := hbd 0; simp only [Fin.val_zero, zero_add] at h0; omega
      rw [mem_IncBounded]
      refine ⟨fun i j hij => Nat.sub_le_sub_right (hmono (Fin.succ_le_succ_iff.mpr hij)) v, fun i => ?_⟩
      have h1 := hbd i.succ
      simp only [Fin.val_succ] at h1
      omega
    · intro f₁ h₁ f₂ h₂ heq
      simp only [Finset.mem_filter, mem_IncBounded] at h₁ h₂
      have hf10 : f₁ 0 = v := by
        have h0 := h₁.1.2 0; simp only [Fin.val_zero, zero_add] at h0; omega
      have hf20 : f₂ 0 = v := by
        have h0 := h₂.1.2 0; simp only [Fin.val_zero, zero_add] at h0; omega
      funext i
      cases i using Fin.cases with
      | zero => rw [hf10, hf20]
      | succ j =>
        have hge1 : v ≤ f₁ j.succ := hf10 ▸ h₁.1.1 (Fin.zero_le _)
        have hge2 : v ≤ f₂ j.succ := hf20 ▸ h₂.1.1 (Fin.zero_le _)
        have hsub := congrFun heq j
        omega
    · intro g hg
      rw [mem_IncBounded] at hg
      let f : Fin (L + 1) → ℕ := Fin.cons v (fun i => v + g i)
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_IncBounded]
        refine ⟨⟨?_, ?_⟩, by simp [f, hu_eq]⟩
        · intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => simp [f]
            | succ j => simp [f]
          | succ i =>
            cases j using Fin.cases with
            | zero => exact absurd hij (by simp)
            | succ j =>
              simp only [f, Fin.cons_succ]
              exact Nat.add_le_add_left (hg.1 (Fin.succ_le_succ_iff.mp hij)) v
        · intro i
          cases i using Fin.cases with
          | zero => simp only [f, Fin.cons_zero, Fin.val_zero, zero_add]; omega
          | succ j =>
            simp only [f, Fin.cons_succ, Fin.val_succ]
            have := hg.2 j; omega
      · funext i; simp [f]

/-- Number of weakly increasing inversion sequences of length `j ≥ 1` ending with value `m < j`
equals `G m (j - 1 - m)`. -/
private lemma IncBounded_last_card (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (hm : m < j) :
    ((IncBounded j 0).filter fun f => f ⟨j - 1, by omega⟩ = m).card = G m (j - 1 - m) := by
  -- Bijection with `IncBounded m (j - 1 - m)` via `g ↦` dual (conjugate Dyck path)!
  -- Even simpler: direct induction on `j` using `∑_{r ≤ m} G r (j - 1 - r) = G m (j - m)`!
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      have h1 : ((IncBounded 1 0).filter fun f => f ⟨0, by omega⟩ = 0) = IncBounded 1 0 := by
        ext f; simp only [Finset.mem_filter, mem_IncBounded, and_iff_left_iff_imp]
        intro ⟨_, hbd⟩; have := hbd ⟨0, by omega⟩; dsimp only at this; omega
      rw [h1, IncBounded_card]; rfl
    | succ j =>
      -- Every `f ∈ IncBounded (j + 2) 0` with `f (j + 1) = m` restricts to `f' ∈ IncBounded (j + 1) 0`
      -- with `f' j ≤ min m j`.
      have hbij : ((IncBounded (j + 2) 0).filter fun f => f ⟨j + 1, by omega⟩ = m).card =
          ((IncBounded (j + 1) 0).filter fun g => g ⟨j, by omega⟩ ≤ m).card := by
        apply Finset.card_bij (fun f _ i => f i.castSucc)
        · intro f hf
          simp only [Finset.mem_filter, mem_IncBounded] at hf ⊢
          refine ⟨⟨fun a b hab => hf.1.1 (Fin.castSucc_le_castSucc_iff.mpr hab), fun i => hf.1.2 i.castSucc⟩, ?_⟩
          have hle : f ⟨j, by omega⟩ ≤ f ⟨j + 1, by omega⟩ := hf.1.1 (by simp [Fin.le_def])
          simpa [hf.2] using hle
        · intro f₁ h₁ f₂ h₂ heq
          simp only [Finset.mem_filter] at h₁ h₂
          funext i
          by_cases hi : i.val < j + 1
          · exact congrFun heq ⟨i.val, hi⟩
          · have hiLt := i.isLt
            have : i = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this, h₁.2, h₂.2]
        · intro g hg
          simp only [Finset.mem_filter, mem_IncBounded] at hg
          let f : Fin (j + 2) → ℕ := Fin.snoc g m
          refine ⟨f, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_IncBounded]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro a b hab
              by_cases hb : b.val < j + 1
              · have ha : a.val < j + 1 := by exact lt_of_le_of_lt hab hb
                have heqa : a = (⟨a.val, ha⟩ : Fin (j + 1)).castSucc := Fin.ext rfl
                have heqb : b = (⟨b.val, hb⟩ : Fin (j + 1)).castSucc := Fin.ext rfl
                dsimp only [f]
                rw [heqa, heqb, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hg.1.1 hab
              · have hbLt := b.isLt
                have hbeq : b = Fin.last (j + 1) := Fin.ext (by simp [Fin.val_last]; omega)
                rw [hbeq]; simp only [f, Fin.snoc_last]
                by_cases ha : a.val < j + 1
                · have heqa : a = (⟨a.val, ha⟩ : Fin (j + 1)).castSucc := Fin.ext rfl
                  rw [heqa, Fin.snoc_castSucc]
                  exact le_trans (hg.1.1 (show (⟨a.val, ha⟩ : Fin (j + 1)) ≤ ⟨j, by omega⟩ by simp [Fin.le_def]; omega)) hg.2
                · have haLt := a.isLt
                  have haeq : a = Fin.last (j + 1) := Fin.ext (by simp [Fin.val_last]; omega)
                  rw [haeq, Fin.snoc_last]
            · intro i
              by_cases hi : i.val < j + 1
              · have heqi : i = (⟨i.val, hi⟩ : Fin (j + 1)).castSucc := Fin.ext rfl
                rw [heqi]; simp only [f, Fin.snoc_castSucc, Fin.val_castSucc]; exact hg.1.2 _
              · have hiLt := i.isLt
                have hieq : i = Fin.last (j + 1) := Fin.ext (by simp [Fin.val_last]; omega)
                rw [hieq]; simp only [f, Fin.snoc_last, Fin.val_last]; omega
            · have hlast : (⟨j + 1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) := rfl
              rw [hlast]; simp only [f, Fin.snoc_last]
          · funext i; simp [f]
      simp only [Nat.add_sub_cancel]
      rw [hbij]
      -- Partition `{g ∈ IncBounded (j + 1) 0 | g j ≤ m}` by `r = g j ∈ range (min (m + 1) (j + 1))`
      let K := min m j
      have hmaps : ∀ g ∈ ((IncBounded (j + 1) 0).filter fun g => g ⟨j, by omega⟩ ≤ m),
          g ⟨j, by omega⟩ ∈ Finset.range (K + 1) := by
        intro g hg
        simp only [Finset.mem_filter, mem_IncBounded] at hg
        have hbd := hg.1.2 ⟨j, by omega⟩
        dsimp only at hbd
        rw [Finset.mem_range]; omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ r ∈ Finset.range (K + 1),
          ({g ∈ (IncBounded (j + 1) 0).filter (fun g => g ⟨j, by omega⟩ ≤ m) |
            g ⟨j, by omega⟩ = r}).card = G r (j - r) := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hEq : ({g ∈ (IncBounded (j + 1) 0).filter (fun g => g ⟨j, by omega⟩ ≤ m) |
            g ⟨j, by omega⟩ = r}) =
            (IncBounded (j + 1) 0).filter (fun g => g ⟨j, by omega⟩ = r) := by
          have hKm : K ≤ m := Nat.min_le_left m j
          ext g; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, h2⟩⟩
        rw [hEq]
        simpa using ih (by omega) r (by omega)
      rw [Finset.sum_congr rfl hfib]
      -- Now evaluate `∑_{r ≤ K} G r (j - r)`!
      have hsumG : ∀ k ≤ j, ∑ r ∈ Finset.range (k + 1), G r (j - r) =
          (j + 1 + k).choose k - (if k = 0 then 0 else (j + 1 + k).choose (k - 1)) := by
        intro k hk
        have hstep : ∀ r ∈ Finset.range (k + 1),
            G r (j - r) + (if r = 0 then 0 else (j + r).choose (r - 1)) = (j + r).choose r := by
          intro r hr
          rw [Finset.mem_range] at hr
          cases r with
          | zero => simp [G]
          | succ r =>
            simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hle := choose_pred_le (r + 1) (j - (r + 1)) (by omega)
            have heq : 2 * (r + 1) + (j - (r + 1)) = j + (r + 1) := by omega
            rw [heq] at hle ⊢
            exact Nat.sub_add_cancel hle
        have htot : ∑ r ∈ Finset.range (k + 1), G r (j - r) +
            ∑ r ∈ Finset.range (k + 1), (if r = 0 then 0 else (j + r).choose (r - 1)) =
            ∑ r ∈ Finset.range (k + 1), (j + r).choose r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hstep
        have hR := diag_hockey_stick j k
        have hL2 : ∑ r ∈ Finset.range (k + 1), (if r = 0 then 0 else (j + r).choose (r - 1)) =
            if k = 0 then 0 else (j + 1 + k).choose (k - 1) := by
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
            have h := diag_hockey_stick (j + 1) k'
            rw [show j + 1 + (k' + 1) = j + 1 + k' + 1 by omega, ← h]
            exact Finset.sum_congr rfl fun u _ => by congr 1; omega
        rw [hR, hL2] at htot
        rw [show j + k + 1 = j + 1 + k by omega] at htot
        omega
      rw [hsumG K (Nat.min_le_right m j)]
      by_cases hmj : m ≤ j
      · have hK : K = m := Nat.min_eq_left hmj
        rw [hK]
        cases m with
        | zero => simp [G]
        | succ m =>
          simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have h1 : 2 * (m + 1) + (j + 1 - (m + 1)) = j + 1 + (m + 1) := by omega
          rw [h1]
      · have hm_eq : m = j + 1 := by omega
        have hK : K = j := Nat.min_eq_right (by omega)
        subst hm_eq
        rw [hK]
        simp only [G, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, add_zero]
        -- Show `C(2j + 1, j) - C(2j + 1, j - 1) = C(2j + 2, j + 1) - C(2j + 2, j)`!
        cases j with
        | zero => decide
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hsym : (2 * (j + 1) + 1).choose (j + 2) = (2 * (j + 1) + 1).choose (j + 1) := by
            rw [← Nat.choose_symm (by omega : j + 1 ≤ 2 * (j + 1) + 1)]
            congr 1; omega
          have hp1 : (2 * (j + 2)).choose (j + 2) =
              (2 * (j + 1) + 1).choose (j + 1) + (2 * (j + 1) + 1).choose (j + 2) := by
            rw [show 2 * (j + 2) = (2 * (j + 1) + 1) + 1 by omega, Nat.choose_succ_succ]
          have hp2 : (2 * (j + 2)).choose (j + 1) =
              (2 * (j + 1) + 1).choose j + (2 * (j + 1) + 1).choose (j + 1) := by
            rw [show 2 * (j + 2) = (2 * (j + 1) + 1) + 1 by omega, Nat.choose_succ_succ]
          have h1 : j + 1 + 1 + (j + 1) = 2 * (j + 1) + 1 := by omega
          rw [h1, hp1, hp2, hsym]
          omega

/-! ## Step 3: Exact formula for `a n` -/

private lemma a_formula (n : ℕ) :
    a n = (IncBounded n 0).card + ∑ j ∈ Finset.Ico 2 n, (2 * j).choose (j - 2) := by
  let Aset := (invSeq n).filter fun e => ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e j < e i ∧ e j ≠ e k
  let NonIncA := Aset.filter fun e => ¬ Monotone e
  have hpart : Aset = IncBounded n 0 ∪ NonIncA := by
    ext e
    simp only [Aset, NonIncA, Finset.mem_union, Finset.mem_filter, mem_IncBounded,
        invSeq, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, add_zero]
    constructor
    · rintro ⟨hbd, hav⟩
      by_cases hm : Monotone e
      · exact Or.inl ⟨hm, hbd⟩
      · exact Or.inr ⟨⟨hbd, hav⟩, hm⟩
    · rintro (⟨hm, hbd⟩ | ⟨⟨hbd, hav⟩, _⟩)
      · refine ⟨hbd, ?_⟩
        rintro ⟨i, j, k, hij, _, hlt, _⟩
        exact absurd hlt (not_lt_of_ge (hm (le_of_lt hij)))
      · exact ⟨hbd, hav⟩
  have hdisj : Disjoint (IncBounded n 0) NonIncA := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h2).2 (mem_IncBounded.mp h1).1
  change Aset.card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  -- Show `NonIncA.card = ∑ j ∈ Ico 2 n, (2 * j).choose (j - 2)`
  -- Every `e ∈ NonIncA` has a unique first descent `j ∈ Ico 2 n`, a prefix `w ∈ IncBounded j 0`,
  -- and a constant tail value `v < w (j - 1)`.
  let lastVal (j : ℕ) (w : Fin j → ℕ) : ℕ := if h : 0 < j then w ⟨j - 1, by omega⟩ else 0
  let DomA : Finset ((j : ℕ) × ((w : Fin j → ℕ) × ℕ)) :=
    (Finset.Ico 2 n).sigma fun j =>
      (IncBounded j 0).sigma fun w => Finset.range (lastVal j w)
  have hDomA_card : DomA.card = ∑ j ∈ Finset.Ico 2 n, (2 * j).choose (j - 2) := by
    simp only [DomA, Finset.card_sigma, Finset.card_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hlv : ∀ w ∈ IncBounded j 0, lastVal j w = w ⟨j - 1, by omega⟩ := fun w _ =>
      dif_pos (by omega)
    rw [Finset.sum_congr rfl hlv]
    have hmaps : ∀ w ∈ IncBounded j 0, w ⟨j - 1, by omega⟩ ∈ Finset.range j := fun w hw => by
      have := (mem_IncBounded.mp hw).2 ⟨j - 1, by omega⟩
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Finset.range j,
        ∑ w ∈ (IncBounded j 0).filter (fun w => w ⟨j - 1, by omega⟩ = m), w ⟨j - 1, by omega⟩ =
        m * G m (j - 1 - m) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2),
          Finset.sum_const, smul_eq_mul, mul_comm, IncBounded_last_card j (by omega) m hm]
    rw [Finset.sum_congr rfl hfib]
    exact A_ballot_sum j hj.1
  rw [← hDomA_card]
  symm
  let mkA : ((j : ℕ) × ((w : Fin j → ℕ) × ℕ)) → (Fin n → ℕ) := fun ⟨j, ⟨w, v⟩⟩ i =>
    if h : i.val < j then w ⟨i.val, h⟩ else v
  apply Finset.card_bij (fun p _ => mkA p)
  · rintro ⟨j, ⟨w, v⟩⟩ hp
    simp only [DomA, Finset.mem_sigma, Finset.mem_Ico, mem_IncBounded, Finset.mem_range] at hp
    rcases hp with ⟨⟨hj2, hjn⟩, ⟨hwm, hwb⟩, hvlt⟩
    rw [show lastVal j w = w ⟨j - 1, by omega⟩ from dif_pos (by omega)] at hvlt
    simp only [NonIncA, Aset, Finset.mem_filter, invSeq, Fintype.mem_piFinset, Finset.mem_range,
        Nat.lt_succ_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [mkA]
      split_ifs with hi
      · have := hwb ⟨i.val, hi⟩; omega
      · have := hwb ⟨j - 1, by omega⟩; omega
    · rintro ⟨a, b, c, hab, hbc, hlt, hne⟩
      dsimp only [mkA] at hlt hne
      by_cases hb : b.val < j
      · have ha : a.val < j := lt_trans hab hb
        rw [dif_pos hb, dif_pos ha] at hlt
        exact absurd hlt (not_lt_of_ge (hwm (show (⟨a.val, ha⟩ : Fin j) ≤ ⟨b.val, hb⟩ by exact le_of_lt hab)))
      · have hc : ¬ c.val < j := by omega
        rw [dif_neg hb, dif_neg hc] at hne
        exact hne rfl
    · intro hmono
      have h1 := hmono (show (⟨j - 1, by omega⟩ : Fin n) ≤ ⟨j, hjn⟩ by simp [Fin.le_def])
      dsimp only [mkA] at h1
      rw [dif_pos (by omega), dif_neg (by omega)] at h1
      omega
  · rintro ⟨j₁, ⟨w₁, v₁⟩⟩ h₁ ⟨j₂, ⟨w₂, v₂⟩⟩ h₂ heq
    simp only [DomA, Finset.mem_sigma, Finset.mem_Ico, mem_IncBounded, Finset.mem_range] at h₁ h₂
    rcases h₁ with ⟨⟨hj12, hj1n⟩, ⟨hwm1, _⟩, hv1⟩
    rcases h₂ with ⟨⟨hj22, hj2n⟩, ⟨hwm2, _⟩, hv2⟩
    rw [show lastVal j₁ w₁ = w₁ ⟨j₁ - 1, by omega⟩ from dif_pos (by omega)] at hv1
    rw [show lastVal j₂ w₂ = w₂ ⟨j₂ - 1, by omega⟩ from dif_pos (by omega)] at hv2
    -- Show `j₁ = j₂`: both are the unique first descent!
    have hj_lt : ∀ {a b : ℕ} {wa : Fin a → ℕ} {va : ℕ} {wb : Fin b → ℕ} {vb : ℕ} (ha2 : 2 ≤ a),
        a < n → va < wa ⟨a - 1, by omega⟩ → Monotone wb → b < n → a < b →
        mkA ⟨a, ⟨wa, va⟩⟩ = mkA ⟨b, ⟨wb, vb⟩⟩ → False := by
      intro a b wa va wb vb ha2 han hva hwmb hbn hlt hE
      have e1 := congrFun hE ⟨a - 1, by omega⟩
      have e2 := congrFun hE ⟨a, by omega⟩
      dsimp only [mkA] at e1 e2
      rw [dif_pos (by omega), dif_pos (by omega)] at e1
      rw [dif_neg (by omega), dif_pos hlt] at e2
      have hle : wb ⟨a - 1, by omega⟩ ≤ wb ⟨a, hlt⟩ := hwmb (by simp [Fin.le_def])
      omega
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hj_lt hj12 hj1n hv1 hwm2 hj2n hlt heq
      · exact hj_lt hj22 hj2n hv2 hwm1 hj1n hlt heq.symm
    subst hj_eq
    have hw_eq : w₁ = w₂ := by
      funext i
      have e := congrFun heq ⟨i.val, lt_trans i.isLt hj1n⟩
      dsimp only [mkA] at e
      rw [dif_pos i.isLt, dif_pos i.isLt] at e
      exact e
    have hv_eq : v₁ = v₂ := by
      have e := congrFun heq ⟨j₁, hj1n⟩
      dsimp only [mkA] at e
      rw [dif_neg (by omega), dif_neg (by omega)] at e
      exact e
    subst hw_eq; subst hv_eq; rfl
  · intro e he
    simp only [NonIncA, Aset, Finset.mem_filter, invSeq, Fintype.mem_piFinset, Finset.mem_range,
        Nat.lt_succ_iff] at he
    rcases he with ⟨⟨hbd, hav⟩, hnotm⟩
    -- Find the least index `j : ℕ` with `j < n` and `∃ i < j, e j < e i`
    have hex : ∃ j : ℕ, ∃ hj : j < n, ∃ i : Fin n, i.val < j ∧ e ⟨j, hj⟩ < e i := by
      by_contra hall; push Not at hall
      apply hnotm; intro a b hab
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact hall b.val b.isLt a hlt
      · exact le_rfl
    let j := Nat.find hex
    rcases Nat.find_spec hex with ⟨hjn, i₀, hi0_lt, hi0_desc⟩
    have hj_min : ∀ a b : Fin n, a.val < b.val → b.val < j → e a ≤ e b := by
      intro a b hab hbj
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex hbj ⟨b.isLt, a, hab, hlt⟩
    -- Note `e 0 = 0`, so `j ≥ 2`!
    have he0 : e ⟨0, by omega⟩ = 0 := by have := hbd ⟨0, by omega⟩; dsimp only at this; omega
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      have hi00 : i₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi00, he0] at hi0_desc; omega
    -- Prefix `w : Fin j → ℕ` is in `IncBounded j 0`
    let w : Fin j → ℕ := fun t => e ⟨t.val, lt_trans t.isLt hjn⟩
    have hwm : Monotone w := by
      intro a b hab
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact hj_min _ _ hlt b.isLt
      · exact le_rfl
    have hwb : ∀ t : Fin j, w t ≤ t.val + 0 := fun t => by
      simpa using hbd ⟨t.val, lt_trans t.isLt hjn⟩
    -- `e j < w (j - 1)`
    have hvlt : e ⟨j, hjn⟩ < w ⟨j - 1, by omega⟩ := by
      have hle : e i₀ ≤ w ⟨j - 1, by omega⟩ := by
        have hi0_j : i₀.val < j := hi0_lt
        exact hwm (show (⟨i₀.val, hi0_j⟩ : Fin j) ≤ ⟨j - 1, by omega⟩ by simp [Fin.le_def]; omega)
      change e ⟨j, hjn⟩ < e i₀ at hi0_desc
      omega
    -- All `k ≥ j` have `e k = e j`
    have htail : ∀ k : Fin n, j ≤ k.val → e k = e ⟨j, hjn⟩ := by
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | heq
      · by_contra hne
        exact hav ⟨i₀, ⟨j, hjn⟩, k, hi0_lt, hlt, hi0_desc, Ne.symm hne⟩
      · congr 1; exact Fin.ext heq.symm
    refine ⟨⟨j, ⟨w, e ⟨j, hjn⟩⟩⟩, ?_, ?_⟩
    · simp only [DomA, Finset.mem_sigma, Finset.mem_Ico, mem_IncBounded, Finset.mem_range]
      refine ⟨⟨hj2, hjn⟩, ⟨hwm, hwb⟩, ?_⟩
      rwa [show lastVal j w = w ⟨j - 1, by omega⟩ from dif_pos (by omega)]
    · funext i
      dsimp only [mkA]
      split_ifs with hi
      · rfl
      · exact (htail i (by omega)).symm

/-! ## Step 4: Exact formula for `b n` -/

private lemma b_formula (n : ℕ) :
    b n = (IncBounded n 0).card + ∑ j ∈ Finset.Ico 2 n, (2 * j).choose (j - 2) := by
  let Bset := (invSeq n).filter fun e => ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e i < e j ∧ e k < e j ∧ e i ≠ e k
  let NonIncB := Bset.filter fun e => ¬ Monotone e
  have hpart : Bset = IncBounded n 0 ∪ NonIncB := by
    ext e
    simp only [Bset, NonIncB, Finset.mem_union, Finset.mem_filter, mem_IncBounded,
        invSeq, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, add_zero]
    constructor
    · rintro ⟨hbd, hav⟩
      by_cases hm : Monotone e
      · exact Or.inl ⟨hm, hbd⟩
      · exact Or.inr ⟨⟨hbd, hav⟩, hm⟩
    · rintro (⟨hm, hbd⟩ | ⟨⟨hbd, hav⟩, _⟩)
      · refine ⟨hbd, ?_⟩
        rintro ⟨i, j, k, _, hjk, _, hlt, _⟩
        exact absurd hlt (not_lt_of_ge (hm (le_of_lt hjk)))
      · exact ⟨hbd, hav⟩
  have hdisj : Disjoint (IncBounded n 0) NonIncB := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h2).2 (mem_IncBounded.mp h1).1
  change Bset.card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  -- Biject `NonIncB` with tuples `(k, M, P, f)` where:
  -- `k ∈ Ico 2 n`, `M ∈ Ico 1 k`, `P ∈ (Ico M k).powerset.filter Nonempty`, `f ∈ IncBounded (n - 1 - k) (k + 1 - M)`
  let DomB : Finset ((k : ℕ) × (M : ℕ) × Finset ℕ × (Fin (n - 1 - k) → ℕ)) :=
    (Finset.Ico 2 n).sigma fun k =>
      (Finset.Ico 1 k).sigma fun M =>
        ((Finset.Ico M k).powerset.filter Finset.Nonempty) ×ˢ IncBounded (n - 1 - k) (k + 1 - M)
  have hDomB_eq : NonIncB.card = DomB.card := by
    symm
    let mkB : ((k : ℕ) × (M : ℕ) × Finset ℕ × (Fin (n - 1 - k) → ℕ)) → (Fin n → ℕ) :=
      fun ⟨k, M, P, f⟩ i =>
        if i.val < k then (if i.val ∈ P then M else 0)
        else if h : k < i.val then M + f ⟨i.val - k - 1, by omega⟩
        else 0
    apply Finset.card_bij (fun p _ => mkB p)
    · rintro ⟨k, M, P, f⟩ hp
      simp only [DomB, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter,
          Finset.mem_powerset, mem_IncBounded] at hp
      rcases hp with ⟨⟨hk2, hkn⟩, ⟨hM1, hMk⟩, ⟨hPsub, hPne⟩, hfm, hfb⟩
      simp only [NonIncB, Bset, Finset.mem_filter, invSeq, Fintype.mem_piFinset, Finset.mem_range,
          Nat.lt_succ_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        dsimp only [mkB]
        split_ifs with hi1 hiP hi2
        · have := Finset.mem_Ico.mp (hPsub hiP); omega
        · omega
        · have := hfb ⟨i.val - k - 1, by omega⟩; dsimp only at this; omega
        · omega
      · rintro ⟨a, b, c, hab, hbc, h1, h2, hne⟩
        -- `c` must be `≤ k`, otherwise `mkB _ b ≤ mkB _ c`
        have hcle : c.val ≤ k := by
          by_contra hgt; push Not at hgt
          have hbc_le : mkB ⟨k, M, P, f⟩ b ≤ mkB ⟨k, M, P, f⟩ c := by
            dsimp only [mkB]
            rw [if_neg (by omega : ¬ c.val < k), dif_pos hgt]
            split_ifs with hb1 hbP hb2
            · omega
            · omega
            · exact Nat.add_le_add_left (hfm (show (⟨b.val - k - 1, _⟩ : Fin (n - 1 - k)) ≤ ⟨c.val - k - 1, _⟩ by
                simp [Fin.le_def]; omega)) M
            · omega
          omega
        -- Since `a < b < c ≤ k`, all three values are in `{0, M}`
        have hval0M : ∀ t : Fin n, t.val ≤ k → mkB ⟨k, M, P, f⟩ t = 0 ∨ mkB ⟨k, M, P, f⟩ t = M := fun t ht => by
          dsimp only [mkB]
          split_ifs with h1' h2' h3'
          · exact Or.inr rfl
          · exact Or.inl rfl
          · omega
          · exact Or.inl rfl
        rcases hval0M a (by omega) with ha | ha <;>
          rcases hval0M b (by omega) with hb | hb <;>
          rcases hval0M c hcle with hc | hc <;> omega
      · intro hmono
        rcases hPne with ⟨t₀, ht₀⟩
        have ht₀_b := Finset.mem_Ico.mp (hPsub ht₀)
        have hle := hmono (show (⟨t₀, by omega⟩ : Fin n) ≤ ⟨k, hkn⟩ by simp [Fin.le_def]; omega)
        dsimp only [mkB] at hle
        rw [if_pos ht₀_b.2, if_pos ht₀, if_neg (by omega : ¬ k < k), dif_neg (by omega : ¬ k < k)] at hle
        omega
    · rintro ⟨k₁, M₁, P₁, f₁⟩ h₁ ⟨k₂, M₂, P₂, f₂⟩ h₂ heq
      simp only [DomB, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter,
          Finset.mem_powerset, mem_IncBounded] at h₁ h₂
      rcases h₁ with ⟨⟨hk12, hk1n⟩, ⟨hM11, hM1k⟩, ⟨hP1sub, hP1ne⟩, hfm1, _⟩
      rcases h₂ with ⟨⟨hk22, hk2n⟩, ⟨hM21, hM2k⟩, ⟨hP2sub, hP2ne⟩, hfm2, _⟩
      -- Characterization of `k`: `k` is the maximum index `c` with `∃ b < c, e c < e b`!
      have hmax : ∀ (k M : ℕ) (P : Finset ℕ) (f : Fin (n - 1 - k) → ℕ),
          k < n → 1 ≤ M → P ⊆ Finset.Ico M k → P.Nonempty → Monotone f →
          ∀ c : Fin n, (∃ b : Fin n, b < c ∧ mkB ⟨k, M, P, f⟩ c < mkB ⟨k, M, P, f⟩ b) → c.val ≤ k := by
        intro k M P f hkn hM1 hPsub _ hfm c ⟨b, hbc, hlt⟩
        by_contra hgt; push Not at hgt
        have hle : mkB ⟨k, M, P, f⟩ b ≤ mkB ⟨k, M, P, f⟩ c := by
          dsimp only [mkB]
          rw [if_neg (by omega : ¬ c.val < k), dif_pos hgt]
          split_ifs with hb1 hbP hb2
          · omega
          · omega
          · exact Nat.add_le_add_left (hfm (show (⟨b.val - k - 1, _⟩ : Fin (n - 1 - k)) ≤ ⟨c.val - k - 1, _⟩ by
              simp [Fin.le_def]; omega)) M
          · omega
        omega
      have hdrop1 : ∃ b : Fin n, b < ⟨k₁, hk1n⟩ ∧ mkB ⟨k₁, M₁, P₁, f₁⟩ ⟨k₁, hk1n⟩ < mkB ⟨k₁, M₁, P₁, f₁⟩ b := by
        rcases hP1ne with ⟨t₀, ht₀⟩
        have ht₀_b := Finset.mem_Ico.mp (hP1sub ht₀)
        refine ⟨⟨t₀, by omega⟩, ht₀_b.2, ?_⟩
        dsimp only [mkB]
        rw [if_pos ht₀_b.2, if_pos ht₀, if_neg (by omega), dif_neg (by omega)]; omega
      have hdrop2 : ∃ b : Fin n, b < ⟨k₂, hk2n⟩ ∧ mkB ⟨k₂, M₂, P₂, f₂⟩ ⟨k₂, hk2n⟩ < mkB ⟨k₂, M₂, P₂, f₂⟩ b := by
        rcases hP2ne with ⟨t₀, ht₀⟩
        have ht₀_b := Finset.mem_Ico.mp (hP2sub ht₀)
        refine ⟨⟨t₀, by omega⟩, ht₀_b.2, ?_⟩
        dsimp only [mkB]
        rw [if_pos ht₀_b.2, if_pos ht₀, if_neg (by omega), dif_neg (by omega)]; omega
      have hk1_le : k₁ ≤ k₂ := hmax k₂ M₂ P₂ f₂ hk2n hM21 hP2sub hP2ne hfm2 ⟨k₁, hk1n⟩ (heq ▸ hdrop1)
      have hk2_le : k₂ ≤ k₁ := hmax k₁ M₁ P₁ f₁ hk1n hM11 hP1sub hP1ne hfm1 ⟨k₂, hk2n⟩ (heq.symm ▸ hdrop2)
      have hk_eq : k₁ = k₂ := le_antisymm hk1_le hk2_le
      subst hk_eq
      have hM_eq : M₁ = M₂ := by
        rcases hP1ne with ⟨t₀, ht₀⟩
        have ht₀_b := Finset.mem_Ico.mp (hP1sub ht₀)
        have e := congrFun heq ⟨t₀, by omega⟩
        dsimp only [mkB] at e
        rw [if_pos ht₀_b.2, if_pos ht₀, if_pos ht₀_b.2] at e
        split_ifs at e with h2
        · exact e
        · omega
      subst hM_eq
      have hP_eq : P₁ = P₂ := by
        ext t
        constructor <;> intro ht
        · have ht_b := Finset.mem_Ico.mp (hP1sub ht)
          have e := congrFun heq ⟨t, by omega⟩
          dsimp only [mkB] at e
          rw [if_pos ht_b.2, if_pos ht, if_pos ht_b.2] at e
          split_ifs at e with h2
          · exact h2
          · omega
        · have ht_b := Finset.mem_Ico.mp (hP2sub ht)
          have e := congrFun heq ⟨t, by omega⟩
          dsimp only [mkB] at e
          rw [if_pos ht_b.2, if_pos ht_b.2, if_pos ht] at e
          split_ifs at e with h1
          · exact h1
          · omega
      subst hP_eq
      have hf_eq : f₁ = f₂ := by
        funext i
        have e := congrFun heq ⟨k₁ + 1 + i.val, by omega⟩
        dsimp only [mkB] at e
        rw [if_neg (by omega), dif_pos (by omega), if_neg (by omega), dif_pos (by omega)] at e
        have hi_eq : (⟨k₁ + 1 + i.val - k₁ - 1, by omega⟩ : Fin (n - 1 - k₁)) = i := Fin.ext (by dsimp only; omega)
        rw [hi_eq] at e
        omega
      subst hf_eq; rfl
    · intro e he
      simp only [NonIncB, Bset, Finset.mem_filter, invSeq, Fintype.mem_piFinset, Finset.mem_range,
          Nat.lt_succ_iff] at he
      rcases he with ⟨⟨hbd, hav⟩, hnotm⟩
      -- Let `D` be the nonempty finset of indices `c : Fin n` with `∃ b < c, e c < e b`
      let D : Finset (Fin n) := Finset.univ.filter fun c => ∃ b : Fin n, b < c ∧ e c < e b
      have hDne : D.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hnotm; intro a b hab
        rcases lt_or_eq_of_le hab with hlt | rfl
        · by_contra hgt; push Not at hgt
          have : b ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hlt, hgt⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        · exact le_rfl
      let c_max : Fin n := D.max' hDne
      have hc_mem : c_max ∈ D := Finset.max'_mem D hDne
      have hc_max : ∀ c : Fin n, (∃ b : Fin n, b < c ∧ e c < e b) → c ≤ c_max := fun c hc =>
        Finset.le_max' D c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      rcases (Finset.mem_filter.mp hc_mem).2 with ⟨b₀, hb0_lt, hb0_desc⟩
      let k := c_max.val
      have hkn : k < n := c_max.isLt
      have he0 : e ⟨0, by omega⟩ = 0 := by have := hbd ⟨0, by omega⟩; dsimp only at this; omega
      have hb0_pos : 0 < b₀.val := by
        by_contra h0
        have : b₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this, he0] at hb0_desc; omega
      -- Show `e c_max = 0`!
      have hek0 : e c_max = 0 := by
        by_contra hne0
        exact hav ⟨⟨0, by omega⟩, b₀, c_max, hb0_pos, hb0_lt, by rw [he0]; omega, hb0_desc, by rw [he0]; omega⟩
      -- Let `M = e b₀`. Every `t < c_max` has `e t = 0 ∨ e t = M`!
      let M := e b₀
      have hM1 : 1 ≤ M := by omega
      have hMk : M < k := by
        have := hbd b₀; exact lt_of_le_of_lt this hb0_lt
      have hk2 : 2 ≤ k := by omega
      have hpre0M : ∀ t : Fin n, t < c_max → e t = 0 ∨ e t = M := by
        intro t ht
        by_cases ht0 : e t = 0
        · exact Or.inl ht0
        · right
          by_contra hneM
          rcases lt_trichotomy t b₀ with htb | rfl | hbt
          · rcases lt_or_gt_of_ne hneM with hlt | hgt
            · exact hav ⟨t, b₀, c_max, htb, hb0_lt, hlt, by rw [hek0]; omega, by rw [hek0]; omega⟩
            · have ht_pos : 0 < t.val := by
                by_contra h0; have : t = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this, he0] at ht0; exact ht0 rfl
              exact hav ⟨⟨0, by omega⟩, t, b₀, ht_pos, htb, by rw [he0]; omega, hgt, by rw [he0]; omega⟩
          · exact hneM rfl
          · rcases lt_or_gt_of_ne hneM with hlt | hgt
            · exact hav ⟨⟨0, by omega⟩, b₀, t, hb0_pos, hbt, by rw [he0]; omega, hlt, by rw [he0]; omega⟩
            · exact hav ⟨b₀, t, c_max, hbt, ht, hgt, by rw [hek0]; omega, by rw [hek0]; omega⟩
      -- Define `P = {t ∈ Ico M k | e ⟨t, _⟩ = M}`
      let P : Finset ℕ := (Finset.Ico M k).filter fun t =>
        if h : t < n then e ⟨t, h⟩ = M else False
      have hPsub : P ⊆ Finset.Ico M k := Finset.filter_subset _ _
      have hPne : P.Nonempty := ⟨b₀.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hbd b₀, hb0_lt⟩, by rw [dif_pos b₀.isLt]⟩⟩
      -- For `t > k`, `M ≤ e t` and `e` is monotone on `t > k`!
      have htail_ge : ∀ t : Fin n, k < t.val → M ≤ e t := by
        intro t ht
        by_contra hlt; push Not at hlt
        have := hc_max t ⟨b₀, lt_trans hb0_lt ht, hlt⟩
        exact absurd this (not_le_of_gt ht)
      have htail_mono : ∀ a b : Fin n, k < a.val → a ≤ b → e a ≤ e b := by
        intro a b ha hab
        rcases lt_or_eq_of_le hab with hlt | rfl
        · by_contra hgt; push Not at hgt
          have h1 := hc_max b ⟨a, hlt, hgt⟩
          have h2 : k < b.val := lt_trans ha hlt
          exact absurd h1 (not_le_of_gt h2)
        · exact le_rfl
      let f : Fin (n - 1 - k) → ℕ := fun i => e ⟨k + 1 + i.val, by omega⟩ - M
      have hf_mem : f ∈ IncBounded (n - 1 - k) (k + 1 - M) := by
        rw [mem_IncBounded]
        refine ⟨fun a b hab => Nat.sub_le_sub_right
            (htail_mono _ _ (by dsimp only; omega)
              (Fin.mk_le_mk.mpr (by have : a.val ≤ b.val := hab; omega))) M,
          fun i => ?_⟩
        have := hbd ⟨k + 1 + i.val, by omega⟩
        dsimp only [f] at *; omega
      refine ⟨⟨k, M, P, f⟩, ?_, ?_⟩
      · simp only [DomB, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter,
            Finset.mem_powerset]
        exact ⟨⟨hk2, hkn⟩, ⟨hM1, hMk⟩, ⟨hPsub, hPne⟩, hf_mem⟩
      · funext i
        dsimp only [mkB]
        split_ifs with hi1 hiP hi2
        · simp only [P, Finset.mem_filter, dif_pos i.isLt] at hiP
          exact hiP.2.symm
        · rcases hpre0M i hi1 with h0 | hM
          · exact h0.symm
          · exfalso; apply hiP
            simp only [P, Finset.mem_filter, Finset.mem_Ico, dif_pos i.isLt]
            exact ⟨⟨hM ▸ hbd i, hi1⟩, hM⟩
        · dsimp only [f]
          have heq_i : (⟨k + 1 + (i.val - k - 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [heq_i]
          exact Nat.add_sub_of_le (htail_ge i hi2)
        · have : i = c_max := Fin.ext (by omega)
          rw [this, hek0]
  rw [hDomB_eq]
  -- Evaluate `DomB.card` in terms of `G` and match `∑ j ∈ Ico 2 n, (2 * j).choose (j - 2)`!
  have hDomB_sum : DomB.card =
      ∑ k ∈ Finset.Ico 2 n, ∑ M ∈ Finset.Ico 1 k, (2 ^ (k - M) - 1) * G (n - 1 - k) (k + 1 - M) := by
    simp only [DomB, Finset.card_sigma, Finset.card_product, IncBounded_card]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun M _ => ?_
    congr 1
    have hpow : ((Finset.Ico M k).powerset.filter Finset.Nonempty).card =
        (Finset.Ico M k).powerset.card - 1 := by
      have hsplit : (Finset.Ico M k).powerset =
          ((Finset.Ico M k).powerset.filter Finset.Nonempty) ∪ {∅} := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_powerset]
        constructor
        · intro hs
          by_cases hne : s.Nonempty
          · exact Or.inl ⟨hs, hne⟩
          · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hne)
        · rintro (⟨hs, _⟩ | rfl)
          · exact hs
          · exact Finset.empty_subset _
      have hd : Disjoint ((Finset.Ico M k).powerset.filter Finset.Nonempty) {∅} := by
        rw [Finset.disjoint_singleton_right]
        intro h; exact Finset.not_nonempty_empty (Finset.mem_filter.mp h).2
      have hc := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hd, Finset.card_singleton] at hc
      omega
    rw [hpow, Finset.card_powerset, Nat.card_Ico]
  rw [hDomB_sum]
  -- Reindex by `r = n - 1 - k` and `t = k - M`:
  -- `∑_{k ∈ Ico 2 n} ∑_{M ∈ Ico 1 k} (2^(k-M) - 1) * G (n - 1 - k) (k + 1 - M)`
  -- `= ∑_{r < n - 2} ∑_{t ∈ Ico 1 (n - 1 - r)} (2^t - 1) * G r (t + 1)`
  -- Prove this equals `∑ j ∈ Ico 2 n, (2 * j).choose (j - 2)` by induction on `n`!
  have hreidx : ∀ N : ℕ,
      ∑ k ∈ Finset.Ico 2 N, ∑ M ∈ Finset.Ico 1 k, (2 ^ (k - M) - 1) * G (N - 1 - k) (k + 1 - M) =
      ∑ r ∈ Finset.range (N - 2), ∑ t ∈ Finset.Ico 1 (N - 1 - r), (2 ^ t - 1) * G r (t + 1) := by
    intro N
    by_cases hN : N ≤ 2
    · have h1 : Finset.Ico 2 N = ∅ := Finset.Ico_eq_empty (by omega)
      have h2 : Finset.range (N - 2) = ∅ := by rw [show N - 2 = 0 by omega]; rfl
      rw [h1, h2]; simp
    · apply Finset.sum_nbij (fun k => N - 1 - k)
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ h₁ k₂ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at h₁ h₂; dsimp only at heq; omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨N - 1 - r, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        apply Finset.sum_nbij (fun M => k - M)
        · intro M hM; rw [Finset.mem_Ico] at hM ⊢; omega
        · intro M₁ h₁ M₂ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_Ico] at h₁ h₂; dsimp only at heq; omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_Ico] at ht
          exact ⟨k - t, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro M hM; rw [Finset.mem_Ico] at hM
          rw [show k + 1 - M = k - M + 1 by omega]
  rw [hreidx n]
  clear hDomB_eq hDomB_sum hreidx DomB NonIncB Bset hpart hdisj
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < 2
    · have h1 : n + 1 - 2 = 0 := by omega
      have h2 : Finset.Ico 2 (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [h1, h2]; simp
    · push Not at hn
      have hIco : Finset.Ico 2 (n + 1) = insert n (Finset.Ico 2 n) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ← ih]
      have hLHS : ∑ r ∈ Finset.range (n + 1 - 2), ∑ t ∈ Finset.Ico 1 (n + 1 - 1 - r), (2 ^ t - 1) * G r (t + 1) =
          ∑ r ∈ Finset.range (n - 2), ∑ t ∈ Finset.Ico 1 (n - 1 - r), (2 ^ t - 1) * G r (t + 1) +
          ∑ r ∈ Finset.range (n - 1), (2 ^ (n - 1 - r) - 1) * G r (n - r) := by
        rw [show n + 1 - 2 = (n - 2) + 1 by omega, Finset.sum_range_succ,
            show n + 1 - 1 - (n - 2) = 2 by omega]
        have hlast : ∑ t ∈ Finset.Ico 1 2, (2 ^ t - 1) * G (n - 2) (t + 1) =
            (2 ^ (n - 1 - (n - 2)) - 1) * G (n - 2) (n - (n - 2)) := by
          have : Finset.Ico 1 2 = {1} := by decide
          rw [this, Finset.sum_singleton, show n - 1 - (n - 2) = 1 by omega, show n - (n - 2) = 2 by omega]
        rw [hlast]
        have hstep : ∀ r ∈ Finset.range (n - 2),
            ∑ t ∈ Finset.Ico 1 (n + 1 - 1 - r), (2 ^ t - 1) * G r (t + 1) =
            ∑ t ∈ Finset.Ico 1 (n - 1 - r), (2 ^ t - 1) * G r (t + 1) +
            (2 ^ (n - 1 - r) - 1) * G r (n - r) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hI : Finset.Ico 1 (n + 1 - 1 - r) = insert (n - 1 - r) (Finset.Ico 1 (n - 1 - r)) := by
            ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), add_comm, show n - 1 - r + 1 = n - r by omega]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_assoc]
        congr 1
        have hsplitR : ∑ r ∈ Finset.range (n - 1), (2 ^ (n - 1 - r) - 1) * G r (n - r) =
            ∑ r ∈ Finset.range (n - 2), (2 ^ (n - 1 - r) - 1) * G r (n - r) +
            (2 ^ (n - 1 - (n - 2)) - 1) * G (n - 2) (n - (n - 2)) := by
          conv_lhs => rw [show Finset.range (n - 1) = Finset.range ((n - 2) + 1) by congr 1; omega]
          rw [Finset.sum_range_succ]
        exact hsplitR.symm
      rw [hLHS, B_ballot_sum n hn, add_comm]

private theorem main_proof : ∀ n : ℕ, a n = b n := fun n => by
  rw [a_formula n, b_formula n]

end OMA.S_oeis_a279561

theorem OMA.solution : type_of% @OMA.S_oeis_a279561.main :=
  OMA.S_oeis_a279561.main_proof
