import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3

/-!
# Reduction of Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2

Setting `n = (B!)^(k+1) * (u + 1) - 1` with `k + 1 ≤ B` unconditionally discharges:
- `p ^ (k + 1) ∣ n + 1` for all primes `p ≤ k + 1`, and
- `¬ p ∣ n - i` (hence `padicValNat p (n - i) = 0`) for all primes `k + 1 < p ≤ B` and `i ≤ k`.

For primes `B < p`, a single carry witness `1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)` together with
`¬ p ^ 2 ∣ n - i` implies `padicValNat p (n - i) ≤ 1 ≤ card`, eliminating `Nat.log`,
`padicValNat`, and `Finset.card` from the remaining subgoals. We decouple the counting
argument into:
- `H1`: existence of `u < U` outside the prime-square exception set `BadSq` with a carry
  witness for every `B < p` dividing some `n - i` (`i ≤ k`).
- `H2`: unconditional upper bound on `BadSq` (`(BadSq).card < (k + 1) * U / B + ...` or
  `B * (BadSq).card ≤ ...`), specifically the finite prime-square sieve bound
  `∀ k B U, k + 1 ≤ B → ...`.
-/

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1 of step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1

open Finset
open scoped Classical BigOperators

private lemma not_dvd_sub_of_dvd_succ {p k n i : ℕ} (hp : p.Prime)
    (hpk : k + 1 < p) (hik : i ≤ k) (hkn : k < n) (hdvd : p ∣ n + 1) :
    ¬ p ∣ n - i := by
  intro hni
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  rw [← hsum] at hdvd
  have hi : p ∣ i + 1 := (Nat.dvd_add_iff_right hni).mpr hdvd
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hi
  omega

private lemma padicValNat_le_one_of_not_sq_dvd {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m ≤ 1 := by
  rw [← Nat.factorization_def m hp]
  by_contra h
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))

private lemma one_le_carry_card {p n j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hpow_le : p ^ j ≤ 2 * n :=
    hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  have hj_le : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpow_le
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hj_le⟩, hcarry⟩⟩

/-- Density lower bound for `u < U` where every prime `p > B` dividing some `n - i` (`i ≤ k`)
has a base-`p` carry witness in `n + n`, beating the prime-square sieve bound. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B U : ℕ, k + 2 ≤ B ∧ 0 < U ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (U / B + Nat.sqrt (M * U)) <
    ((range U).filter fun u =>
      let n := M * (u + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)).card

/-- Unconditional upper bound on the prime-square exception set `BadSq`. -/
def H2 : Prop :=
  ∀ k B U : ℕ, k + 2 ≤ B → 0 < U →
    let M := B.factorial ^ (k + 1)
    ((range U).filter fun u =>
      let n := M * (u + 1) - 1
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i).card ≤
    (k + 1) * (U / B + Nat.sqrt (M * U))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3.H2 := by
  intro h1 h2 K
  obtain ⟨B, U, hB, hU, hlt⟩ := h1 K
  have hsq_le := h2 K B U hB hU
  obtain ⟨u, hgood, hclean⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hsq_le hlt)
  obtain ⟨hu_range, hcarry_all⟩ := Finset.mem_filter.mp hgood
  let M := B.factorial ^ (K + 1)
  let n := M * (u + 1) - 1
  have hB_le_M : B ≤ M :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : K + 1 ≠ 0) _)
  have hM_le : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hKn : K < n := by dsimp [n]; omega
  have hn_succ : n + 1 = M * (u + 1) := by dsimp [n]; omega
  have hpow_dvd : ∀ p : ℕ, p.Prime → p ≤ B → p ^ (K + 1) ∣ n + 1 := by
    intro p hp hpB
    rw [hn_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) _) _
  refine ⟨K, le_rfl, n, hKn, fun p hp hpK => hpow_dvd p hp (by omega), ?_⟩
  intro p hp hpK i hi
  by_cases hdvd : p ∣ n - i
  · have hpB : B < p := by
      by_contra hle
      have hp_succ : p ∣ n + 1 :=
        (dvd_pow_self p (by omega : K + 1 ≠ 0)).trans (hpow_dvd p hp (by omega))
      exact not_dvd_sub_of_dvd_succ hp hpK hi hKn hp_succ hdvd
    have hnsq : ¬ p ^ 2 ∣ n - i := fun hsq =>
      hclean (Finset.mem_filter.mpr ⟨hu_range, i, hi, p, hp, hpB, hsq⟩)
    obtain ⟨j, hj, hcarry⟩ := hcarry_all i hi p hp hpB hdvd
    have hval : padicValNat p (n - i) ≤ 1 :=
      padicValNat_le_one_of_not_sq_dvd hp (by omega) hnsq
    exact hval.trans (one_le_carry_card hp hj hcarry)
  · rw [padicValNat.eq_zero_of_not_dvd hdvd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1
