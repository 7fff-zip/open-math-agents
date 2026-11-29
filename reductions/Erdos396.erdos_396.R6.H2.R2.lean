import OMAReductions.R_Erdos396_erdos_396_R6

-- Reduction Erdos396.erdos_396.R6.H2.R2 of step Erdos396.erdos_396.R6.H2

/-!
# All-Digit Base-`p` Kummer Criterion and Multi-Shell Dyadic Elimination for `Erdos396.R6.H2`

Target `OMA.R_Erdos396_erdos_396_R6.H2` asks for `B > k` (`2 ≤ B`), positive density `δ > 0`, and,
uniformly in `d, A`, scales `Q, T` and a good set `G ⊆ range T` (`δ * T ≤ |G|`) on the progression
`n = M * (t + 1) - 1` (`M = (k + 1)! * primorial B`) such that every prime `p > Q` dividing
`n.descFactorial (k + 1)` also divides `n.centralBinom`.

We prove unconditionally:
1. **Unique shift and base-`p` quotient alignment (`shift_div_pow_eq`)**:
   when `2 ≤ B`, `2 * k < B ≤ Q < p`, and `p ∣ n.descFactorial (k + 1)`, there is a shift `i ≤ k`
   with `p ∣ n - i`, `2 * i < p`, and `n / p ^ s = (n - i) / p ^ s` for every `s ≥ 1` (while the
   units digit `n % p = i` satisfies `2 * (n % p) < p` and never triggers a carry).
2. **Automatic multi-shell dyadic elimination (`dyadic_shell_large_digit`)**:
   via the all-digit Kummer equivalence (`H1`), whenever `n - i` lies in *any* upper dyadic shell
   `p ^ (m + 1) * (p + 1) ≤ 2 * (n - i)` with `n - i < p ^ (m + 2)` (`m ≥ 0`, including the entire
   outer quadratic shell `m = 0`), the leading base-`p` digit `((n - i) / p ^ (m + 1)) % p` is
   automatically `≥ ⌈p / 2⌉`, forcing `p ∣ n.centralBinom` with no further digit condition.

This splits `R6.H2` into:
- `H1`: exact all-digit Kummer base-`p` criterion — for every prime `p` and `n : ℕ`,
  `p ∣ n.centralBinom ↔ ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)`.
- `H2`: the sharpened large-prime core with `2 * k < B`, requiring `p * (p + 1) ≤ 2 * (n - i)` and
  needing a large cofactor digit `p ≤ 2 * (((n - i) / p ^ s) % p)` (`s ≥ 1`) *only* when
  `p ^ 2 ≤ n - i` and `n - i` avoids every upper dyadic shell `[⌈p ^ (m + 1) (p + 1) / 2⌉, p ^ (m + 2))`.
-/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R2

open Finset Nat

/-- Exact all-digit Kummer base-`p` criterion for the central binomial coefficient: a prime `p`
divides `n.centralBinom` if and only if at least one base-`p` digit `(n / p ^ r) % p` is `≥ ⌈p / 2⌉`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (p ∣ n.centralBinom ↔ ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p))

/-- Sharpened large-prime core: primes in every upper dyadic shell
`p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) < 2 * p ^ (m + 2)` (`m ≥ 0`, including all of `n - i < p ^ 2`)
are handled automatically, leaving a base-`p` cofactor digit witness `s ≥ 1` only outside all
upper dyadic shells for `p ^ 2 ≤ n - i`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k < B ∧
    let M := (k + 1).factorial * primorial B
    ∃ δ : ℝ, 0 < δ ∧ ∀ d A : ℕ, ∃ Q T : ℕ, B ≤ Q ∧ A ≤ Q ∧
      M * A ^ 2 + A + 2 ≤ T ∧ Q ^ (2 * d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ δ * (T : ℝ) ≤ G.card ∧
        ∀ t ∈ G, ∀ p : ℕ, p.Prime → Q < p →
          let n := M * (t + 1) - 1
          ∀ i ≤ k, p ∣ n - i →
            p * (p + 1) ≤ 2 * (n - i) ∧
            (p ^ 2 ≤ n - i →
              (∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2))) →
              ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p))

lemma exists_shift_of_dvd_descFactorial {n m p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n.descFactorial m) :
    ∃ i < m, p ∣ n - i := by
  induction m with
  | zero =>
    rw [Nat.descFactorial_zero] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with hlast | hprev
    · exact ⟨m, Nat.lt_succ_self m, hlast⟩
    · obtain ⟨i, him, hpi⟩ := ih hprev
      exact ⟨i, Nat.lt_succ_of_lt him, hpi⟩

lemma shift_div_pow_eq {n i p s : ℕ} (hp : 0 < p) (hi_lt : i < p) (hp_ni : p ∣ n - i)
    (hin : i ≤ n) (hs1 : 1 ≤ s) :
    n / p ^ s = (n - i) / p ^ s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hmul : (n - i) / p * p = n - i := Nat.div_mul_cancel hp_ni
  have hn_eq : n = i + ((n - i) / p) * p := by omega
  have hdiv1 : n / p = (n - i) / p := by
    conv_lhs => rw [hn_eq]
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi_lt, zero_add]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul, ← pow_succ']

/-- Any upper dyadic shell `p ^ (m + 1) * (p + 1) ≤ 2 * a` with `a < p ^ (m + 2)` forces the
leading base-`p` digit `(a / p ^ (m + 1)) % p` to be at least `⌈p / 2⌉`. -/
lemma dyadic_shell_large_digit {a p m : ℕ} (hp : 0 < p)
    (hlow : p ^ (m + 1) * (p + 1) ≤ 2 * a) (hhigh : a < p ^ (m + 2)) :
    p ≤ 2 * ((a / p ^ (m + 1)) % p) := by
  let ps := p ^ (m + 1)
  have hps_pos : 0 < ps := pow_pos hp (m + 1)
  let q := a / ps
  let rem := a % ps
  have hrem_lt : rem < ps := Nat.mod_lt a hps_pos
  have ha_eq : ps * q + rem = a := Nat.div_add_mod a ps
  have hqp : q < p := by
    by_contra! hge
    have hpow : p ^ (m + 2) = ps * p := by dsimp [ps]; exact pow_succ p (m + 1)
    have hle1 : ps * p ≤ ps * q := Nat.mul_le_mul_left ps hge
    have hle2 : ps * q ≤ a := by omega
    omega
  have hlt_mul : ps * (p + 1) < ps * (2 * q + 2) := by
    change p ^ (m + 1) * (p + 1) ≤ 2 * a at hlow
    change ps * (p + 1) ≤ 2 * a at hlow
    nlinarith
  have hlt_lin : p + 1 < 2 * q + 2 := Nat.lt_of_mul_lt_mul_left hlt_mul
  have hmod_eq : q % p = q := Nat.mod_eq_of_lt hqp
  change p ≤ 2 * (q % p)
  rw [hmod_eq]
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, h2k, hB_rest⟩ := h2 k
  let M := (k + 1).factorial * primorial B
  obtain ⟨δ, hδ, hcore⟩ := hB_rest
  have hprim2 : 2 ≤ primorial B := by simpa using primorial_mono hB2
  have hM_gt : k + 1 < M := by
    have h := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hprim2
    dsimp [M]; omega
  refine ⟨B, hB2, by omega, δ, hδ, fun d A => ?_⟩
  obtain ⟨Q, T, hBQ, hAQ, hT, hQdT, G, hGT, hGcard, hgood⟩ := hcore d A
  refine ⟨Q, T, hBQ, hAQ, hT, hQdT, G, hGT, hGcard, ?_⟩
  intro t ht p hp hQp hdvd
  let n := M * (t + 1) - 1
  change p ∣ n.descFactorial (k + 1) at hdvd
  change p ∣ n.centralBinom
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k < n := by dsimp [n]; omega
  obtain ⟨i, hik_lt, hp_ni⟩ := exists_shift_of_dvd_descFactorial hp hdvd
  have hik : i ≤ k := by omega
  have hin : i ≤ n := by omega
  have hi_lt_p : i < p := by omega
  obtain ⟨hband, hdeep⟩ := hgood t ht p hp hQp i hik hp_ni
  rw [h1 p n hp]
  by_cases hp2 : p ^ 2 ≤ n - i
  · by_cases hshell : ∃ m : ℕ, p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2)
    · obtain ⟨m, hm_low, hm_high⟩ := hshell
      have hdig := dyadic_shell_large_digit hp.pos hm_low hm_high
      refine ⟨m + 1, ?_⟩
      rw [shift_div_pow_eq hp.pos hi_lt_p hp_ni hin (by omega)]
      exact hdig
    · push Not at hshell
      have hshell' : ∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2)) := by
        intro m ⟨h1m, h2m⟩
        exact absurd h2m (not_lt.mpr (hshell m h1m))
      obtain ⟨s, hs1, hdig⟩ := hdeep hp2 hshell'
      refine ⟨s, ?_⟩
      rw [shift_div_pow_eq hp.pos hi_lt_p hp_ni hin hs1]
      exact hdig
  · push Not at hp2
    have hm0_low : p ^ (0 + 1) * (p + 1) ≤ 2 * (n - i) := by simpa using hband
    have hm0_high : n - i < p ^ (0 + 2) := by simpa using hp2
    have hdig := dyadic_shell_large_digit hp.pos hm0_low hm0_high
    refine ⟨1, ?_⟩
    rw [shift_div_pow_eq hp.pos hi_lt_p hp_ni hin le_rfl]
    simpa using hdig

end OMA.R_Erdos396_erdos_396_R6_H2_R2
