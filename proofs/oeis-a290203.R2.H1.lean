import OMAReductions.R_oeis_a290203_R2
import Mathlib

/-! Step H1 of reduction oeis-a290203.R2: Kummer's no-carry lemma. If the prime `Q` does not
divide `C(m, k)` (with `k ≤ m`), then `k % Q^j ≤ m % Q^j` for every `j`. By Kummer's theorem
(Mathlib's `padicValNat_choose`) the exponent of `Q` in `C(m, k)` counts the `i ≥ 1` with
`Q^i ≤ k % Q^i + (m - k) % Q^i`; it is `0`, so for `Q^j ≤ m` the two remainders add up to less
than `Q^j`, and `m % Q^j` is exactly their sum. For `Q^j > m` both sides are `k ≤ m`. -/

theorem OMA.solution : OMA.R_oeis_a290203_R2.H1 := by
  intro Q m k j hQ hkm hnd
  have : Fact Q.Prime := ⟨hQ⟩
  have hQ1 : 1 < Q := hQ.one_lt
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp only [pow_zero, Nat.mod_one, le_refl]
  by_cases hbig : m < Q ^ j
  · rw [Nat.mod_eq_of_lt hbig, Nat.mod_eq_of_lt (lt_of_le_of_lt hkm hbig)]
    exact hkm
  · push Not at hbig
    have hjlog : j ≤ Nat.log Q m := Nat.le_log_of_pow_le hQ1 hbig
    have hv : padicValNat Q (m.choose k) = 0 := padicValNat.eq_zero_of_not_dvd hnd
    rw [padicValNat_choose (b := Nat.log Q m + 1) hkm (Nat.lt_succ_self _)] at hv
    have hnot : ¬ Q ^ j ≤ k % Q ^ j + (m - k) % Q ^ j := by
      intro hc
      have hmem : j ∈ {i ∈ Finset.Ico 1 (Nat.log Q m + 1) | Q ^ i ≤ k % Q ^ i + (m - k) % Q ^ i} := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hj, by omega⟩, hc⟩
      rw [Finset.card_eq_zero] at hv
      rw [hv] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    push Not at hnot
    have hsplit : m = k + (m - k) := by omega
    have hmod : m % Q ^ j = k % Q ^ j + (m - k) % Q ^ j := by
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hnot]
    rw [hmod]
    exact Nat.le_add_right _ _
