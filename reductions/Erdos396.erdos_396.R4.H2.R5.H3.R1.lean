import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5

-- Reduction Erdos396.erdos_396.R4.H2.R5.H3.R1 of step Erdos396.erdos_396.R4.H2.R5.H3
-- Credit: @TheBarLab

/-!
# Primorial Medium-Prime Elimination and Cofactor Base-`p` Digit Carry Reduction for `Erdos396.R4.H2.R5.H3`

We reduce `OMA.R_Erdos396_erdos_396_R4_H2_R5.H3` by proving unconditionally:
1. **Primorial medium-prime elimination** (`primorial_not_dvd_window`):
   Multiplying `(k + 2)! ^ (k + 1)` by the primorial `P_B = ∏ p ∈ (Ioc (k + 2) B).filter Nat.Prime, p`
   gives a `B`-smooth modulus `M = (k + 2)! ^ (k + 1) * P_B` such that for every `t : ℕ`,
   `n = M * (t + 1) - 1` has `¬ p ∣ n - i` for all primes `k + 1 < p ≤ B` and all `i ≤ k`.
2. **Base-`p` digit carry theorem** (`high_digit_gives_carry`, `cofactor_digit_gives_one_le_carry`):
   Whenever `p` is prime, `k + 1 < p`, `i ≤ k`, `p ∣ n - i`, and the cofactor `(n - i) / p` has a
   base-`p` digit `r` with `p ≤ 2 * ((((n - i) / p) / p ^ r) % p)`, the position `j = r + 2` lies
   in `[1, Nat.log p (2 * n)]` and satisfies `p ^ j ≤ 2 * (n % p ^ j)`, guaranteeing at least one
   Kummer carry.

This splits `OMA.R_Erdos396_erdos_396_R4_H2_R5.H3` into two genuine pieces:
- `H1`: Prime-square sieve bound for `B`-smooth shifted progressions `M * (t + 1) - 1 - i`.
- `H2`: Existence of a cofactor high-base-`p`-digit survivor set `G ⊆ range T` larger than the
  prime-square sieve bad set above a smooth cutoff `B ≥ k + 2`.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1

open scoped BigOperators Classical
open Finset

/-- Prime-square sieve bound for `B`-smooth moduli `M` on shifted windows `M * (t + 1) - 1 - i`. -/
def H1 : Prop :=
  ∀ k B M T : ℕ, k + 1 < M → 2 ≤ B → k < B →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad

/-- Cofactor high-base-`p`-digit survivor set beating the prime-square sieve bound above `B ≥ k + 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k + 2 ≤ B ∧
    let M := (k + 2).factorial ^ (k + 1) *
      ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

/-- A base-`p` digit of `n` at least `p / 2` produces a Kummer carry at position `r + 1`. -/
lemma high_digit_gives_carry {p n r : ℕ} (hp : p.Prime)
    (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    r + 1 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
  have hp1 : 1 < p := hp.one_lt
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hdig_le : (n / p ^ r) % p ≤ n / p ^ r := Nat.mod_le _ _
  have hpow_le_2n : p ^ (r + 1) ≤ 2 * n := by
    calc p ^ (r + 1)
        = p * p ^ r := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
      _ ≤ (2 * (n / p ^ r)) * p ^ r :=
          Nat.mul_le_mul_right (p ^ r) (Nat.mul_le_mul_left 2 hdig_le)
      _ = 2 * ((n / p ^ r) * p ^ r) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ r))
  have hlog : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp1 hpow_le_2n
  have hmod_ge : ((n / p ^ r) % p) * p ^ r ≤ n % p ^ (r + 1) := by
    set q := (n / p ^ r) / p
    set d := (n / p ^ r) % p
    set rem := n % p ^ r
    have hdiv1 : n = p ^ r * (n / p ^ r) + rem := (Nat.div_add_mod n (p ^ r)).symm
    have hdiv2 : n / p ^ r = p * q + d := (Nat.div_add_mod (n / p ^ r) p).symm
    have hn_eq : n = d * p ^ r + rem + p ^ (r + 1) * q := by
      rw [hdiv1, hdiv2, pow_succ']
      ring
    have hd_lt : d < p := Nat.mod_lt _ hp.pos
    have hrem_lt : rem < p ^ r := Nat.mod_lt _ hpr_pos
    have hlt_pow : d * p ^ r + rem < p ^ (r + 1) := by
      have h1 : (d + 1) * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hd_lt
      rw [pow_succ']
      linarith [Nat.add_mul d 1 (p ^ r)]
    have hmod_eq : n % p ^ (r + 1) = d * p ^ r + rem := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pow]
    rw [hmod_eq]
    exact Nat.le_add_right _ _
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1)
        = p * p ^ r := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hmod_ge
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩

/-- A high base-`p` digit in the cofactor `(n - i) / p` (`i < p`) forces at least one Kummer carry. -/
lemma cofactor_digit_gives_one_le_carry {p k n i r : ℕ} (hp : p.Prime)
    (hkp : k + 1 < p) (hik : i ≤ k) (hkn : k < n) (hdvd : p ∣ n - i)
    (hdig : p ≤ 2 * ((((n - i) / p) / p ^ r) % p)) :
    1 ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hn_eq : n = i + p * ((n - i) / p) := by
    have h1 : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hnp : n / p = (n - i) / p := by
    conv_lhs => rw [hn_eq]
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega : i < p), zero_add]
  have hshift : n / p ^ (r + 1) = ((n - i) / p) / p ^ r := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hnp]
  have hdig' : p ≤ 2 * ((n / p ^ (r + 1)) % p) := by rwa [hshift]
  exact Finset.card_pos.mpr ⟨r + 2, high_digit_gives_carry hp hdig'⟩

/-- The augmented factorial-power primorial modulus is positive, larger than `k + 1`, and `B`-smooth. -/
lemma modulus_properties {k B : ℕ} (hkB : k + 2 ≤ B) :
    let P := ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
    let M := (k + 2).factorial ^ (k + 1) * P
    0 < P ∧ k + 1 < M ∧ ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := by
  intro P M
  have hPpos : 0 < P :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hfact_ge : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
  have hpow_ge : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) :=
    Nat.le_self_pow (by omega : k + 1 ≠ 0) _
  have hMgt : k + 1 < M := by
    have h1 : (k + 2).factorial ^ (k + 1) ≤ M := Nat.le_mul_of_pos_right _ hPpos
    omega
  refine ⟨hPpos, hMgt, ?_⟩
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with hfact | hprim
  · have h1 := hp.dvd_of_dvd_pow hfact
    have h2 := hp.dvd_factorial.mp h1
    omega
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
    obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    rw [heq]
    exact (Finset.mem_Ioc.mp hqIoc).2

/-- Every prime `p` with `k + 1 < p ≤ B` divides `M * (t + 1)` and hence never divides `M * (t + 1) - 1 - i` for `i ≤ k`. -/
lemma primorial_not_dvd_window {k B t i p : ℕ} (hp : p.Prime)
    (hkp : k + 1 < p) (hpB : p ≤ B) (hik : i ≤ k) :
    let M := (k + 2).factorial ^ (k + 1) *
      ∏ q ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, q
    ¬ p ∣ M * (t + 1) - 1 - i := by
  intro M hdvd
  have hPpos : 0 < ∏ q ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, q :=
    Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have hMgt : k + 1 < M := (modulus_properties (by omega : k + 2 ≤ B)).2.1
  have hMt : k + 1 < M * (t + 1) := lt_of_lt_of_le hMgt (Nat.le_mul_of_pos_right M (by omega))
  have hpM : p ∣ M := by
    by_cases hpeq : p = k + 2
    · rw [hpeq]
      have h1 : k + 2 ∣ (k + 2).factorial := Nat.dvd_factorial (by omega) le_rfl
      have h2 : k + 2 ∣ (k + 2).factorial ^ (k + 1) := h1.trans (dvd_pow_self _ (by omega))
      exact h2.mul_right _
    · have hp_mem : p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpB⟩, hp⟩
      exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp_mem).mul_left _
  have hpMt : p ∣ M * (t + 1) := hpM.mul_right (t + 1)
  have hsum : (M * (t + 1) - 1 - i) + (i + 1) = M * (t + 1) := by omega
  have hpi : p ∣ i + 1 := (Nat.dvd_add_iff_right hdvd).mpr (hsum.symm ▸ hpMt)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpi
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R5.H3 := by
  intro hsieve hsurv k
  obtain ⟨B, hB2, hkB, T, G, hGT, hGcard, hGdig⟩ := hsurv k
  let P := ∏ p ∈ (Finset.Ioc (k + 2) B).filter Nat.Prime, p
  let M := (k + 2).factorial ^ (k + 1) * P
  obtain ⟨hPpos, hMgt, hMsmooth⟩ := modulus_properties hkB
  obtain ⟨bad, hbad_card, hbad_spec⟩ := hsieve k B M T hMgt hB2 (by omega) hMsmooth
  have hnot_sub : ¬ G ⊆ bad := by
    intro hsub
    have := Finset.card_le_card hsub
    dsimp [M, P] at hbad_card
    omega
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  refine ⟨P * (t + 1), Nat.mul_pos hPpos (by omega), ?_⟩
  have hmul_eq : P * (t + 1) * (k + 2).factorial ^ (k + 1) = M * (t + 1) := by
    dsimp [M]; ring
  dsimp only
  rw [hmul_eq]
  intro p hp hkp i hik hdvd
  have hBp : B < p := by
    by_contra hle
    push Not at hle
    exact primorial_not_dvd_window hp hkp hle hik hdvd
  have hMt : k + 1 < M * (t + 1) := lt_of_lt_of_le hMgt (Nat.le_mul_of_pos_right M (by omega))
  have hkn : k < M * (t + 1) - 1 := by omega
  have hnot_sq : ¬ p ^ 2 ∣ M * (t + 1) - 1 - i := fun hsq =>
    ht_not_bad (hbad_spec t htT i hik p hp hBp hsq)
  have hfac_le1 : (M * (t + 1) - 1 - i).factorization p ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ (M * (t + 1) - 1 - i).factorization p := by omega
    exact hnot_sq ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
  obtain ⟨r, hr⟩ := hGdig t htG i hik p hp hBp hdvd
  have hcarry1 := cofactor_digit_gives_one_le_carry hp hkp hik hkn hdvd hr
  exact hfac_le1.trans hcarry1

end OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1
