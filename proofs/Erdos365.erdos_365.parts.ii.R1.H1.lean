import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1

/-!
# Proof of Erdos365.erdos_365.parts.ii.R1.H1

Assume that for `m ≥ M` the number of `1 ≤ n ≤ 2^m` with `n` and `n + 1` powerful is at most
`m^k`. Take `C = 3^k`. For `x ≥ max (2^M) 3` put `m = ⌊log₂ x⌋ + 1`, so `x < 2^m` and
`m ≥ M`. The counted set for `x` is contained in the dyadic one, so its size is at most
`m^k`. From `2^(m-1) ≤ x` we get `(m - 1) log 2 ≤ log x`, and with `log 2 > 1/2`,
`log x ≥ log 3 > 1` this gives `m ≤ 3 log x`. Hence the count is at most
`(3 log x)^k = 3^k (log x)^k`.
-/

namespace OMAProof.Erdos365

lemma ncard_le (P : ℕ → Prop) {inst : DecidablePred P} (x m : ℕ) (hx : x < 2 ^ m) :
    {n : ℕ | 0 < n ∧ n ≤ x ∧ P n}.ncard ≤ ((Finset.Icc 1 (2 ^ m)).filter P).card := by
  have hsub : {n : ℕ | 0 < n ∧ n ≤ x ∧ P n} ⊆ ↑((Finset.Icc 1 (2 ^ m)).filter P) := by
    rintro n ⟨h0, hnx, hp⟩
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    exact ⟨⟨h0, by omega⟩, hp⟩
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

end OMAProof.Erdos365

open Filter OMAProof.Erdos365 in
theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R1.H1 := by
  rintro ⟨k, M, hM⟩
  refine ⟨3 ^ k, by positivity, k, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ M), eventually_ge_atTop 3] with x hxM hx3
  set n := Nat.log 2 x with hn
  set m := n + 1 with hm
  have hxm : x < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) x
  have hnx : 2 ^ n ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hMm : M ≤ m := by
    by_contra hc
    push Not at hc
    have : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hc.le
    omega
  have hcard := hM m hMm
  have hnc := le_trans (ncard_le (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1)) x m hxm) hcard
  have hncR : ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard : ℝ) ≤
      (m : ℝ) ^ k := by exact_mod_cast hnc
  have hx3R : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hlogx : 1 < Real.log x :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx3R)
  have hnlog : (n : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ n) ≤ x by exact_mod_cast hnx)
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hmle : (m : ℝ) ≤ 3 * Real.log x := by
    have : (n : ℝ) ≤ 2 * Real.log x := by nlinarith
    have hmn : (m : ℝ) = n + 1 := by rw [hm]; push_cast; ring
    rw [hmn]
    linarith
  calc ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard : ℝ)
      ≤ (m : ℝ) ^ k := hncR
    _ ≤ (3 * Real.log x) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hmle k
    _ = 3 ^ k * Real.log x ^ k := by rw [mul_pow]
