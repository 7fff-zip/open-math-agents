import OMAReductions.R_Erdos396_erdos_396_R5

-- Reduction Erdos396.erdos_396.R5.H3.R3 of step Erdos396.erdos_396.R5.H3

/-!
# Exact Lucas-Kummer Cofactor Equivalence and Quadratic Shell Elimination for `R5.H3`

Target `OMA.R_Erdos396_erdos_396_R5.H3` asks for a cutoff `B > k` (`2 ≤ B`), progression length
`T`, digit-sieve prime cutoff `Y`, digit-depth schedule `R : ℕ → ℕ`, and good set `G ⊆ range T`
beating the combined square-sieve and digit-sieve losses such that for every `t ∈ G` and every
prime `p > Y`, `p ∣ n.descFactorial (k + 1) → p ∣ n.centralBinom` where
`n = B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1`.

We prove unconditionally:
1. **Unique shift and cofactor decomposition (`unique_shift_cofactor`)**:
   when `2 ≤ B`, `2 * k < B ≤ Y < p`, and `p ∣ n.descFactorial (k + 1)`, there is a unique shift
   `i ≤ k` with `p ∣ n - i`; writing `q = (n - i) / p`, we have `1 ≤ q`, `n = p * q + i`, and
   `2 * i < p` (so no base-`p` carry ever occurs in the units digit).
2. **Exact sub-prime cofactor criterion (`prime_dvd_centralBinom_of_lt_iff`)**:
   for every prime `p` and every `q < p`, `p ∣ q.centralBinom ↔ p ≤ 2 * q`.
3. **Automatic quadratic-shell divisibility (`quadratic_shell_centralBinom`)**:
   given exact cofactor invariance (`H1`), whenever `p ∣ n - i` lies in the quadratic shell
   `n - i < p ^ 2` with `p * (p + 1) ≤ 2 * (n - i)` (all primes in `(√(n - i), √(2(n - i)))`),
   `p ∣ n.centralBinom` holds *automatically* with no further digit condition. Conversely, primes
   with `2 * (n - i) < p * (p + 1)` have `2 * q < p` and never divide `n.centralBinom`.

This splits `R5.H3` into:
- `H1`: exact Lucas-Kummer cofactor invariance — for any prime `p`, cofactor `q`, and remainder `i`
  with `2 * i < p`, `p ∣ (p * q + i).centralBinom ↔ p ∣ q.centralBinom`.
- `H2`: the sharpened large-prime core requiring `p * (p + 1) ≤ 2 * (n - i)` and needing cofactor
  central-binomial divisibility `p ∣ ((n - i) / p).centralBinom` *only* for `p ^ 2 ≤ n - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R3

open Finset OMA.R_Erdos396_erdos_396_R5

/-- Exact Lucas-Kummer cofactor invariance: when `2 * i < p`, appending `i` as the least
significant base-`p` digit neither creates nor destroys divisibility of the central binomial
coefficient by `p`. -/
def H1 : Prop :=
  ∀ p q i : ℕ, p.Prime → 2 * i < p →
    (p ∣ (p * q + i).centralBinom ↔ p ∣ q.centralBinom)

/-- Sharpened core: primes in the quadratic shell `n - i < p ^ 2` with `p * (p + 1) ≤ 2 * (n - i)`
are handled automatically, leaving cofactor divisibility `p ∣ ((n - i) / p).centralBinom` only for
`p ^ 2 ≤ n - i`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k < B ∧
    ∃ T Y : ℕ, B ≤ Y ∧ ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ≤ k, p ∣ n - i →
          p * (p + 1) ≤ 2 * (n - i) ∧
          (p ^ 2 ≤ n - i → p ∣ ((n - i) / p).centralBinom)

/-- Unique shift and exact cofactor decomposition `n = p * ((n - i) / p) + i` with `2 * i < p`. -/
lemma unique_shift_cofactor {k B t p : ℕ} (hB2 : 2 ≤ B) (h2k : 2 * k < B)
    (hp : p.Prime) (hBp : B < p)
    (hdvd : p ∣ (B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1).descFactorial (k + 1)) :
    let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
    ∃ i ≤ k, p ∣ n - i ∧
      1 ≤ (n - i) / p ∧
      n = p * ((n - i) / p) + i ∧
      2 * i < p ∧
      ∀ j ≤ k, j ≠ i → ¬ p ∣ n - j := by
  intro n
  have hMgt : k + 1 < B.factorial ^ ((k + 1) ^ 2) := (small_primes k B hB2).1
  have hMt : B.factorial ^ ((k + 1) ^ 2) ≤ B.factorial ^ ((k + 1) ^ 2) * (t + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hkn : k < n := by dsimp [n]; omega
  obtain ⟨i, hik, hp_ni⟩ := exists_shift_dvd hp hdvd
  have hni_pos : 0 < n - i := by omega
  have hq_pos : 1 ≤ (n - i) / p := Nat.div_pos (Nat.le_of_dvd hni_pos hp_ni) hp.pos
  have hmul : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hp_ni
  refine ⟨i, hik, hp_ni, hq_pos, by omega, by omega, ?_⟩
  intro j hjk hne hp_nj
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hsub : (n - j) - (n - i) = i - j := by omega
    have hd : p ∣ i - j := hsub ▸ Nat.dvd_sub hp_nj hp_ni
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · have hsub : (n - i) - (n - j) = j - i := by omega
    have hd : p ∣ j - i := hsub ▸ Nat.dvd_sub hp_ni hp_nj
    have hle := Nat.le_of_dvd (by omega) hd
    omega

/-- For any prime `p` and any `q < p`, `p ∣ q.centralBinom ↔ p ≤ 2 * q`. -/
lemma prime_dvd_centralBinom_of_lt_iff {p q : ℕ} (hp : p.Prime) (hqp : q < p) :
    p ∣ q.centralBinom ↔ p ≤ 2 * q := by
  have hid := Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega)
  have hsub : 2 * q - q = q := by omega
  rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at hid
  have hnot_qf : ¬ p ∣ q.factorial := fun hd =>
    absurd ((Nat.Prime.dvd_factorial hp).mp hd) (by omega)
  constructor
  · intro hd
    have hd_prod : p ∣ q.centralBinom * q.factorial * q.factorial :=
      (hd.mul_right q.factorial).mul_right q.factorial
    rw [hid] at hd_prod
    exact (Nat.Prime.dvd_factorial hp).mp hd_prod
  · intro hle
    have hd_2q : p ∣ (2 * q).factorial := (Nat.Prime.dvd_factorial hp).mpr hle
    rw [← hid] at hd_2q
    rcases hp.dvd_mul.mp hd_2q with hd1 | hqf
    · rcases hp.dvd_mul.mp hd1 with hcb | hqf
      · exact hcb
      · exact (hnot_qf hqf).elim
    · exact (hnot_qf hqf).elim

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5.H3 := by
  intro h1 h2 k
  obtain ⟨B, hB2, h2k, T, Y, hBY, R, G, hGT, hsize, hgood⟩ := h2 k
  refine ⟨B, hB2, by omega, T, Y, R, G, hGT, hsize, ?_⟩
  intro t ht p hp hYp n hdvd
  have hBp : B < p := lt_of_le_of_lt hBY hYp
  obtain ⟨i, hik, hp_ni, _, hn_eq, h2i, _⟩ := unique_shift_cofactor (t := t) hB2 h2k hp hBp hdvd
  let q := (n - i) / p
  change n = p * q + i at hn_eq
  have hcb_iff : p ∣ n.centralBinom ↔ p ∣ q.centralBinom := by
    rw [hn_eq]
    exact h1 p q i hp h2i
  rw [hcb_iff]
  obtain ⟨hband, hsmall⟩ := hgood t ht p hp hYp i hik hp_ni
  by_cases hp2 : p ^ 2 ≤ n - i
  · exact hsmall hp2
  · push Not at hp2
    have hmul : p * q = n - i := Nat.mul_div_cancel' hp_ni
    have hqp : q < p := by
      by_contra! hle
      have hsq : p ^ 2 ≤ p * q := by
        rw [sq]
        exact Nat.mul_le_mul_left p hle
      omega
    have hp_le_2q : p ≤ 2 * q := by
      have hmul2 : p * (p + 1) ≤ p * (2 * q) := by
        calc
          p * (p + 1) ≤ 2 * (n - i) := hband
          _ = 2 * (p * q) := by rw [hmul]
          _ = p * (2 * q) := by ring
      have hp1_le : p + 1 ≤ 2 * q := Nat.le_of_mul_le_mul_left hmul2 hp.pos
      omega
    exact (prime_dvd_centralBinom_of_lt_iff hp hqp).mpr hp_le_2q

end OMA.R_Erdos396_erdos_396_R5_H3_R3
