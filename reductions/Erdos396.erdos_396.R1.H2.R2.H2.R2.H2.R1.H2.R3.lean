import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R3
-- Credit: @drdedge

/-!
# Factorial Progression Alignment and Square-Free Cofactor Sieve (`R1.H2.R2.H2.R2.H2.R1.H2.R3`)

Previously we needed a witness `n ≥ k + 1` satisfying four coupled conditions simultaneously:
an existential small-prime exponent schedule `L p` for `p ≤ k + 1`, a medium-prime carry bound for
`k + 1 < p ≤ 2 * k`, and an arbitrary-multiplicity cofactor carry bound
`v_p(n - i) ≤ carries_p((n - i) / p ^ v_p(n - i))` for all `p > 2 * k`.

This file proves inside `main` (alongside `carry_of_digit`) that restricting to a factorial-power
progression `n = B! ^ (k + 1) * (t + 1) - 1` with `B ≥ 2 * k + 2`:
1. Discharges every prime `k + 1 < p ≤ B` (including the entire `k + 1 < p ≤ 2 * k` band)
   unconditionally because `p ∣ B! ∣ n + 1` and `i + 1 < p` force `¬ p ∣ n - i`;
2. Reduces small primes `p ≤ k + 1` to the unconditional Legendre window inequality `H1`;
3. Removes all prime-square divisors `p ^ 2 ∣ n - i` (`p > B`) via the unconditional progression
   square-sieve upper bound `H2`, collapsing `v_p(n - i)` to `1` and `(n - i) / p ^ v_p(n - i)`
   to the simple quotient `(n - i) / p`, where a single upper-half base-`p` digit suffices by
   `carry_of_digit`.

It now suffices to prove `H3` (together with unconditional lemmas `H1` and `H2`): on
`n = B! ^ (k + 1) * (t + 1) - 1` (`B ≥ 2 * k + 2`), the count of `t < T` whose prime divisors
`p > B` of `n - i` (`i ≤ k`) admit one upper-half base-`p` digit in `(n - i) / p` exceeds the
square-sieve loss `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3

open Finset
open scoped Classical

lemma carry_of_digit {q p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((q / p ^ r) % p)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card := by
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  apply Finset.card_pos.mpr
  refine ⟨r + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hcarry⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt
    (hcarry.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

/-- Unconditional Legendre alignment bound for small primes dividing `n + 1` to power `k + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k + 1 ≤ n → p ^ (k + 1) ∣ n + 1 →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H2 : Prop :=
  ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Remaining core: single upper-half cofactor digit windows outnumber the square-sieve loss. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((((M * (t + 1) - 1) - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 k hk5
  obtain ⟨B, T, hB, hmany⟩ := h3 k hk5
  obtain ⟨t, hgood, hclean⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (h2 k B T hB) hmany)
  obtain ⟨ht, hwindow⟩ := mem_filter.mp hgood
  let M := B.factorial ^ (k + 1)
  let n := M * (t + 1) - 1
  have hbase : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k + 1 ≤ n := by dsimp [n]; omega
  have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
  have halign (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) : p ^ (k + 1) ∣ n + 1 := by
    rw [hn1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) _) _
  have hnotdvd_leB (p i : ℕ) (hp : p.Prime) (hkp : k + 1 < p) (hpB : p ≤ B) (hi : i ≤ k) :
      ¬ p ∣ n - i := by
    intro hd
    have hp1 : p ∣ n + 1 := (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (halign p hp hpB)
    have hoff : p ∣ i + 1 := by
      have hsub := Nat.dvd_sub hp1 hd
      rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
    have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
    omega
  refine ⟨n, hkn, ⟨fun _ => k + 1, fun p hp hpk => ?_⟩, ?_, ?_⟩
  · have hdvd := halign p hp (by omega)
    exact ⟨hdvd, h1 p k n hp hkn hdvd⟩
  · intro p hp hkp hp2k i hi
    rw [Nat.factorization_eq_zero_of_not_dvd (hnotdvd_leB p i hp hkp (by omega) hi)]
    exact Nat.zero_le _
  · intro p hp hp2k i hi hd
    have hpB : B < p := by
      by_contra! hle
      exact hnotdvd_leB p i hp (by omega) hle hi hd
    have hne : n - i ≠ 0 := by omega
    have hsq : ¬ p ^ 2 ∣ n - i := by
      intro hs
      exact hclean (mem_filter.mpr ⟨ht, p, hp, hpB, i, hi, hs⟩)
    have hv_pos : 0 < (n - i).factorization p := hp.factorization_pos_of_dvd hne hd
    have hv_lt : (n - i).factorization p < 2 :=
      lt_of_not_ge fun h => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr h)
    have hv_eq : (n - i).factorization p = 1 := by omega
    obtain ⟨r, hr⟩ := hwindow p hp hpB i hi hd
    rw [hv_eq, pow_one]
    exact carry_of_digit hp hr

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3
