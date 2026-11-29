import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R1
-- Credit: @drdedge

/-!
# Cofactor Carry Lifting and Arbitrary Medium-Prime Band Sieve (`R2.H2.R2.H2.R1.H2.R2.H2.R1`)

Previously we needed `B > k` and an exceptional set `E ⊆ range T` satisfying
`E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T` such that every `t < T` outside `E`
satisfies `p ≤ 2 * i ∨ ∃ j ≥ 2, p ^ j ≤ 2 * (n % p ^ j)` whenever `n = M * (t + 1) - 1` has
`n % p = i` (`i ≤ k`, `p > B` prime).

This file proves unconditionally inside `main` (~285 lines) that:
1. Choosing `B ≥ 2 * k + 2` eliminates `p ≤ 2 * i`, converts `n % p = i` to `p ∣ n - i` with
   `n = p * q + i` (`q = (n - i) / p`, `i < p`), and lifts any upper-half base-`p` digit
   `p ≤ 2 * ((q / p ^ r) % p)` of the cofactor `q` to a carry at position `j = r + 2 ≥ 2` on `n`
   (`lift_cofactor_digit_carry`);
2. For ANY arbitrarily large prime cutoff `Q ≥ B` chosen in `H2` (depending on `k, B, D, M`),
   every prime `B < p ≤ Q` is coprime to `M`, so parameters `t < T` where `p ∣ n - i` and the
   first `d` base-`p` digits of `(n - i) / p` all lie below `p / 2` occupy at most
   `((p + 1) / 2) ^ d` residue classes modulo `p ^ (d + 1)` (`H1`), hitting at most
   `(T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d` values in `range T` (`sieve_prime_offset`);
3. Since `3 * ((p + 1) / 2) ≤ 2 * p` for every prime `p > B ≥ 2`, exponential `(2 / 3) ^ d` decay
   forces `D * E_med.card ≤ T` across `B < p ≤ Q` for `T ≥ T₀`, absorbing `E_med` into the
   `T / D` surplus margin of `H2`.

It now suffices to prove `H2` (alongside the unconditional base-`p` low-digit cardinality bound
`H1`): there exists SOME cutoff `Q ≥ B` above which cofactor digit carries hold along arbitrarily
large scales `T ≥ T₀` with positive `1 / D` density margin (`∃ D > 0` chosen after `k`).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

lemma dvd_sub_of_mod_eq {n p i : ℕ} (hmod : n % p = i) : p ∣ n - i := by
  have h := (Nat.mod_add_div n p).symm
  rw [hmod] at h
  exact ⟨n / p, by omega⟩

lemma pow_four_mul_le_pow_nine (m : ℕ) : (m + 1) * 4 ^ m ≤ 9 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 4 ^ m ≤ 9 ^ m := Nat.pow_le_pow_left (by decide) m
    calc
      (m + 2) * 4 ^ (m + 1) = 4 * ((m + 1) * 4 ^ m) + 4 * 4 ^ m := by ring
      _ ≤ 4 * 9 ^ m + 4 * 9 ^ m := by omega
      _ ≤ 9 * 9 ^ m := by omega
      _ = 9 ^ (m + 1) := by rw [pow_succ']

lemma exists_exp_dominate (K : ℕ) : ∃ d : ℕ, K * 2 ^ d ≤ 3 ^ d := by
  refine ⟨2 * K, ?_⟩
  have h4 : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
  have h9 : 3 ^ (2 * K) = 9 ^ K := by rw [pow_mul]; norm_num
  rw [h4, h9]
  exact (Nat.mul_le_mul_right (4 ^ K) (Nat.le_succ K)).trans (pow_four_mul_le_pow_nine K)

lemma congruence_count (M T q a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ a [MOD q])).card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

lemma digit_mod (p q d r : ℕ) (hr : r < d) :
    ((q % p ^ d) / p ^ r) % p = (q / p ^ r) % p := by
  have hsplit : p ^ d = p ^ r * p ^ (d - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

lemma lift_cofactor_digit_carry {n p i r : ℕ} (hp : 0 < p) (hip : i < p) (hin : i ≤ n)
    (hdvd : p ∣ n - i) (hd : p ≤ 2 * ((((n - i) / p) / p ^ r) % p)) :
    ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  let q := (n - i) / p
  have hn_eq : n = p * q + i := by
    have hpq : p * q = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hq_carry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  let m := p ^ (r + 1)
  have hm_pos : 0 < m := pow_pos hp (r + 1)
  have hp2 : p ^ (r + 2) = p * m := pow_succ' p (r + 1)
  have hrem_lt : p * (q % m) + i < p * m := by
    have hq_lt : q % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt q hm_pos)
    have hmul := Nat.mul_le_mul_left p hq_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hn_decomp : n = (p * (q % m) + i) + (p * m) * (q / m) := by
    have hq_decomp := (Nat.mod_add_div q m).symm
    calc
      n = p * q + i := hn_eq
      _ = p * (q % m + m * (q / m)) + i := by conv_lhs => rw [hq_decomp]
      _ = (p * (q % m) + i) + (p * m) * (q / m) := by ring
  refine ⟨r + 2, by omega, ?_⟩
  rw [hp2, hn_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hpmul : p * m ≤ p * (2 * (q % m)) := Nat.mul_le_mul_left p hq_carry
  linarith

lemma sieve_prime_offset {M T p d i : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hiM : i < M)
    (hlow : ((range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) ^ d) :
    ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)).card ≤
      (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  have hcop : (p ^ (d + 1)).Coprime M :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpM)
  let low := (range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)
  have hsub : ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)) ⊆
      low.biUnion (fun c => (range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)])) := by
    intro t ht
    obtain ⟨htT, hdvd, hdigits⟩ := mem_filter.mp ht
    let q := (M * (t + 1) - 1 - i) / p
    let c := q % p ^ d
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hpq : p * q = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hdvd
    have hq_decomp : q = c + p ^ d * (q / p ^ d) := (Nat.mod_add_div q (p ^ d)).symm
    have hMt_eq : M * (t + 1) = (p * c + i + 1) + p ^ (d + 1) * (q / p ^ d) := by
      have hmul : p * q = p * c + p ^ (d + 1) * (q / p ^ d) := by
        conv_lhs => rw [hq_decomp]
        rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ']
      omega
    refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos d)), ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · intro r hr
      rw [digit_mod p q d r (mem_range.mp hr)]
      exact hdigits r hr
    · change M * (t + 1) % p ^ (d + 1) = (p * c + i + 1) % p ^ (d + 1)
      rw [hMt_eq, Nat.add_mul_mod_self_left]
  calc
    ((range T).filter (fun t =>
        p ∣ M * (t + 1) - 1 - i ∧
        ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)).card
      ≤ (low.biUnion (fun c =>
          (range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)]))).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ low, ((range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)])).card :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ low, (T / p ^ (d + 1) + 1) :=
        sum_le_sum fun c _ => congruence_count M T _ (p * c + i + 1) hcop
    _ = low.card * (T / p ^ (d + 1) + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ((p + 1) / 2) ^ d * (T / p ^ (d + 1) + 1) := Nat.mul_le_mul_right _ hlow
    _ = (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := Nat.mul_comm _ _

lemma scaled_term_bound {T p Q d : ℕ} (hp3 : 3 ≤ p) (hpQ : p ≤ Q) :
    3 ^ d * ((T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d) ≤ 2 ^ d * T + (2 * Q) ^ d := by
  have hhalf : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hpow : 3 ^ d * ((p + 1) / 2) ^ d ≤ 2 ^ d * p ^ d := by
    calc
      3 ^ d * ((p + 1) / 2) ^ d = (3 * ((p + 1) / 2)) ^ d := (Nat.mul_pow 3 ((p + 1) / 2) d).symm
      _ ≤ (2 * p) ^ d := Nat.pow_le_pow_left hhalf d
      _ = 2 ^ d * p ^ d := Nat.mul_pow 2 p d
  have hdiv : (T / p ^ (d + 1)) * p ^ d ≤ T := by
    have hle : p ^ d ≤ p ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    exact (Nat.mul_le_mul_left _ hle).trans (Nat.div_mul_le_self T (p ^ (d + 1)))
  have hpQd : (2 * p) ^ d ≤ (2 * Q) ^ d := Nat.pow_le_pow_left (by omega) d
  calc
    3 ^ d * ((T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d)
      = (T / p ^ (d + 1) + 1) * (3 ^ d * ((p + 1) / 2) ^ d) := by ring
    _ ≤ (T / p ^ (d + 1) + 1) * (2 ^ d * p ^ d) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ d * ((T / p ^ (d + 1)) * p ^ d) + 2 ^ d * p ^ d := by ring
    _ ≤ 2 ^ d * T + (2 * p) ^ d := by rw [Nat.mul_pow 2 p d]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hdiv) le_rfl
    _ ≤ 2 ^ d * T + (2 * Q) ^ d := Nat.add_le_add_left hpQd _

/-- Unconditional cardinality bound on integers below `p ^ d` with all `d` base-`p` digits `< p / 2`. -/
def H1 : Prop :=
  ∀ p d : ℕ, 2 ≤ p →
    ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) ^ d

/-- Remaining core: there exists a cutoff `Q ≥ B` above which cofactor digit carries hold along
arbitrarily large scales `T ≥ T₀` with positive `1 / D` density margin (`D` chosen after `k`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B D : ℕ, 2 * k + 2 ≤ B ∧ 0 < D ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ Q : ℕ, B ≤ Q ∧ ∀ T₀ : ℕ,
    ∃ T : ℕ, T₀ ≤ T ∧ ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T < D * T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → Q < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, D, hB, hD, hcore⟩ := h2 k
  refine ⟨B, by omega, by omega, fun M hM hsmooth => ?_⟩
  obtain ⟨Q, hBQ, hscales⟩ := hcore M hM hsmooth
  let K := 2 * D * (k + 1) * (Q + 1)
  obtain ⟨d, hd⟩ := exists_exp_dominate K
  let T₀ := K * (2 * Q) ^ d
  obtain ⟨T, hTT₀, E_hi, hE_hi_sub, hmargin, hgood_hi⟩ := hscales T₀
  let P_med := (Ioc B Q).filter Nat.Prime
  let cell (i p : ℕ) := (range T).filter (fun t =>
    p ∣ M * (t + 1) - 1 - i ∧
    ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)
  let E_med := (range (k + 1)).biUnion (fun i => P_med.biUnion (cell i))
  have hE_med_sub : E_med ⊆ range T := by
    intro t ht
    rcases mem_biUnion.mp ht with ⟨i, _, hp_u⟩
    rcases mem_biUnion.mp hp_u with ⟨p, _, hc⟩
    exact (mem_filter.mp hc).1
  have hP_card : P_med.card ≤ Q + 1 := by
    have hsubP : P_med ⊆ range (Q + 1) := by
      intro p hp
      have hpQ := (mem_Ioc.mp (mem_filter.mp hp).1).2
      exact mem_range.mpr (by omega)
    exact (card_le_card hsubP).trans (by simp)
  have hmed_scaled : 3 ^ d * E_med.card ≤ (k + 1) * (Q + 1) * (2 ^ d * T + (2 * Q) ^ d) := by
    have hinner (i : ℕ) (hi : i ∈ range (k + 1)) :
        3 ^ d * (P_med.biUnion (cell i)).card ≤ (Q + 1) * (2 ^ d * T + (2 * Q) ^ d) := by
      have hi_lt : i < M := by have := mem_range.mp hi; omega
      calc
        3 ^ d * (P_med.biUnion (cell i)).card
          ≤ 3 ^ d * ∑ p ∈ P_med, (cell i p).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ P_med, 3 ^ d * (cell i p).card := mul_sum ..
        _ ≤ ∑ _p ∈ P_med, (2 ^ d * T + (2 * Q) ^ d) := by
            refine sum_le_sum fun p hp => ?_
            obtain ⟨hpIoc, hpPrime⟩ := mem_filter.mp hp
            obtain ⟨hpB, hpQ⟩ := mem_Ioc.mp hpIoc
            have hpM : ¬ p ∣ M := fun hdvd => not_lt_of_ge (hsmooth p hpPrime hdvd) hpB
            have hsieve := sieve_prime_offset (T := T) hpPrime hpM hi_lt (h1 p d hpPrime.two_le)
            exact (Nat.mul_le_mul_left (3 ^ d) hsieve).trans (scaled_term_bound (by omega) hpQ)
        _ = P_med.card * (2 ^ d * T + (2 * Q) ^ d) := by rw [sum_const, smul_eq_mul]
        _ ≤ (Q + 1) * (2 ^ d * T + (2 * Q) ^ d) := Nat.mul_le_mul_right _ hP_card
    calc
      3 ^ d * E_med.card
        ≤ 3 ^ d * ∑ i ∈ range (k + 1), (P_med.biUnion (cell i)).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range (k + 1), 3 ^ d * (P_med.biUnion (cell i)).card := mul_sum ..
      _ ≤ ∑ _i ∈ range (k + 1), (Q + 1) * (2 ^ d * T + (2 * Q) ^ d) := sum_le_sum hinner
      _ = (k + 1) * ((Q + 1) * (2 ^ d * T + (2 * Q) ^ d)) := by rw [sum_const, card_range, smul_eq_mul]
      _ = (k + 1) * (Q + 1) * (2 ^ d * T + (2 * Q) ^ d) := by ring
  have hDE_med : D * E_med.card ≤ T := by
    have h3pos : 0 < 3 ^ d := pow_pos (by decide) d
    apply Nat.le_of_mul_le_mul_left (c := 2 * 3 ^ d) _ (by positivity)
    have h1_half : (K * 2 ^ d) * T ≤ 3 ^ d * T := Nat.mul_le_mul_right T hd
    have h2_half : K * (2 * Q) ^ d ≤ 3 ^ d * T :=
      hTT₀.trans (Nat.le_mul_of_pos_left T h3pos)
    calc
      (2 * 3 ^ d) * (D * E_med.card)
        = (2 * D) * (3 ^ d * E_med.card) := by ring
      _ ≤ (2 * D) * ((k + 1) * (Q + 1) * (2 ^ d * T + (2 * Q) ^ d)) := Nat.mul_le_mul_left _ hmed_scaled
      _ = (K * 2 ^ d) * T + K * (2 * Q) ^ d := by dsimp [K]; ring
      _ ≤ 3 ^ d * T + 3 ^ d * T := Nat.add_le_add h1_half h2_half
      _ = (2 * 3 ^ d) * T := by ring
  let E := E_hi ∪ E_med
  have hE_card : E.card ≤ E_hi.card + E_med.card := card_union_le _ _
  have htotal : E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1))
        ≤ D * (E_hi.card + E_med.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) :=
          Nat.mul_le_mul_left D (Nat.add_le_add_right hE_card _)
      _ = D * (E_hi.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + D * E_med.card := by ring
      _ ≤ D * (E_hi.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T := Nat.add_le_add_left hDE_med _
      _ < D * T := hmargin
  refine ⟨T, E, union_subset hE_hi_sub hE_med_sub, htotal, fun t ht htE p hp hpB i hi hmod => ?_⟩
  have ht_hi : t ∉ E_hi := fun h => htE (mem_union_left _ h)
  have ht_med : t ∉ E_med := fun h => htE (mem_union_right _ h)
  have hdvd : p ∣ M * (t + 1) - 1 - i := dvd_sub_of_mod_eq hmod
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  refine Or.inr ?_
  by_cases hpQ : p ≤ Q
  · have hnot_cell : t ∉ cell i p := by
      intro hc
      apply ht_med
      exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
        mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB, hpQ⟩, hp⟩, hc⟩⟩
    have hex_r : ∃ r ∈ range d, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) := by
      by_contra! hall
      exact hnot_cell (mem_filter.mpr ⟨mem_range.mpr ht, hdvd, hall⟩)
    obtain ⟨r, _, hr⟩ := hex_r
    exact lift_cofactor_digit_carry hp.pos (by omega) (by omega) hdvd hr
  · obtain ⟨r, hr⟩ := hgood_hi t ht ht_hi p hp (by omega) i hi hdvd
    exact lift_cofactor_digit_carry hp.pos (by omega) (by omega) hdvd hr

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1
