import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1

/-!
# Dyadic digit sieve for carries on a factorial progression

For `y ≥ 2 * k + 1` and a prime `p > y` dividing `n - i` (`i ≤ k`) at
`n = (y!)² (t + 1) - 1`, any bad prime with `p² ≤ 2 * n` and all cofactor
residues in the lower half satisfies `n / p = (n - i) / p`, `p² ≤ n - i`, and
every base-`p` digit of `(n - i) / p` lies strictly below `p / 2`.

Combining Chebyshev's dyadic prime count (`m * |{p ∈ (2^m, 2^(m+1)]}| ≤ 2 * 2^m`)
with an adaptive base-`p` digit sieve modulo `p^(L+1)` (using coprimality of
`(y!)²` and `p^(L+1)`), we prove unconditionally that for any fixed `D ≥ 1`
there is an explicit exponent `E = 4 * (K + 2)` such that all primes with
`p^E ≤ n - i` account for at most `X / D` values of `t < X`. This splits the
target bound into:
- `H1`: positive asymptotic lower density of `√(2n)`-smooth `(k + 1)`-blocks;
- `H2`: relative bad-block bound restricted to large primes in the polynomial
  window `max Z (n - i)^(1/E) < p ≤ (n - i)^(1/2)`, where the cofactor
  `(n - i) / p` has at most `E - 1` base-`p` digits.
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H2.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H2
-- Credit: @OjusSinghal

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R1

open Finset
open scoped Classical

/-- On each sufficiently deep factorial progression, the `√(2n)`-smooth
`(k + 1)`-blocks have positive lower asymptotic density. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ Y : ℕ, ∀ y ≥ Y, ∃ c X₀ : ℕ, 1 ≤ c ∧ ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    X ≤ c * smooth.card

/-- Among `√(2n)`-smooth `(k + 1)`-blocks, bound the fraction carrying a large
prime divisor `p > Z` in the polynomial window `p² ≤ n - i < p^E` whose cofactor
`(n - i) / p` has all `E - 1` base-`p` digits strictly below `p / 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ d Y : ℕ, ∀ y ≥ Y, ∀ E : ℕ, 2 ≤ E → ∃ Z : ℕ, y ≤ Z ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let badLarge := smooth.filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p : ℕ, p.Prime ∧ Z < p ∧ ∃ i ≤ k, p ∣ n - i ∧ p ^ 2 ≤ n - i ∧
        n - i < p ^ E ∧ ∀ r < E - 1, 2 * (((n - i) / p / p ^ r) % p) < p
    (d + 1) * badLarge.card ≤ d * smooth.card

section

private theorem shift_le_factorial_sq_mul {y k t i : ℕ}
    (hy : 2 * k + 1 ≤ y) (hi : i ≤ k) :
    i + 1 ≤ y.factorial ^ 2 * (t + 1) := by
  have hyf : y ≤ y.factorial := Nat.self_le_factorial y
  have hsq : 2 * k + 1 ≤ y.factorial ^ 2 := by nlinarith
  have hmul : y.factorial ^ 2 ≤ y.factorial ^ 2 * (t + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  omega

private theorem lt_factorial_sq_sub {y k t i : ℕ}
    (hy : 2 * k + 1 ≤ y) (hy2 : 2 ≤ y) (hi : i ≤ k) :
    t < y.factorial ^ 2 * (t + 1) - 1 - i := by
  have hyf : y ≤ y.factorial := Nat.self_le_factorial y
  have hsq : 2 * k + 2 ≤ y.factorial ^ 2 := by nlinarith
  have hmul : y.factorial ^ 2 * (t + 1) = y.factorial ^ 2 * t + y.factorial ^ 2 := by ring
  have ht : t ≤ y.factorial ^ 2 * t := Nat.le_mul_of_pos_left t (by nlinarith)
  omega

private theorem cofactor_eq_and_sq_le {y k t i p : ℕ}
    (hy : 2 * k + 1 ≤ y) (hi : i ≤ k) (hp : p.Prime) (hpy : y < p)
    (hdiv : p ∣ y.factorial ^ 2 * (t + 1) - 1 - i)
    (hsq2 : p ^ 2 ≤ 2 * (y.factorial ^ 2 * (t + 1) - 1))
    (hlow : ∀ j : ℕ, 2 * (((y.factorial ^ 2 * (t + 1) - 1) / p) % p ^ j) < p ^ j) :
    (y.factorial ^ 2 * (t + 1) - 1) / p = (y.factorial ^ 2 * (t + 1) - 1 - i) / p ∧
      p ^ 2 ≤ y.factorial ^ 2 * (t + 1) - 1 - i := by
  set n := y.factorial ^ 2 * (t + 1) - 1
  have hsub : i + 1 ≤ y.factorial ^ 2 * (t + 1) := shift_le_factorial_sq_mul hy hi
  have hin : i ≤ n := by omega
  obtain ⟨m, hm⟩ := hdiv
  have hn_eq : n = i + p * m := by omega
  have hdiv_n : n / p = m := by
    rw [hn_eq, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega : i < p), zero_add]
  have hdiv_ni : (n - i) / p = m := by
    rw [hm, Nat.mul_div_cancel_left m hp.pos]
  refine ⟨by rw [hdiv_n, hdiv_ni], ?_⟩
  rw [hm]
  have hpm : p ≤ m := by
    by_contra hlt
    have hmp : m < p := Nat.lt_of_not_ge hlt
    have h1 := hlow 1
    rw [pow_one, hdiv_n, Nat.mod_eq_of_lt hmp] at h1
    have h2 : 2 * m + 1 ≤ p := by omega
    have h3 : p * (2 * m + 1) ≤ p ^ 2 := by
      calc p * (2 * m + 1) ≤ p * p := Nat.mul_le_mul_left p h2
      _ = p ^ 2 := (sq p).symm
    have h4 : 2 * n < p * (2 * m + 1) := by
      have h2i : 2 * i < p := by omega
      nlinarith
    omega
  calc p ^ 2 = p * p := sq p
    _ ≤ p * m := Nat.mul_le_mul_left p hpm

private theorem low_digits_of_low_suffixes {p m : ℕ} (hp : 0 < p)
    (hlow : ∀ j : ℕ, 2 * (m % p ^ j) < p ^ j) (r : ℕ) :
    2 * ((m / p ^ r) % p) < p := by
  have h := hlow (r + 1)
  have hpr : 0 < p ^ r := pow_pos hp r
  have hdiv : (m / p ^ r) % p = m % p ^ (r + 1) / p ^ r := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have hmul : (m / p ^ r) % p * p ^ r ≤ m % p ^ (r + 1) := by
    rw [hdiv]
    exact Nat.div_mul_le_self _ _
  have hlt : 2 * ((m / p ^ r) % p) * p ^ r < p * p ^ r := by
    calc 2 * ((m / p ^ r) % p) * p ^ r
        = 2 * ((m / p ^ r) % p * p ^ r) := by ring
      _ ≤ 2 * (m % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hmul
      _ < p ^ (r + 1) := h
      _ = p * p ^ r := pow_succ' p r
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem card_low_digits_le {p : ℕ} (hp : 0 < p) :
    ∀ L : ℕ,
      ((range (p ^ L)).filter fun m => ∀ r < L, 2 * ((m / p ^ r) % p) < p).card ≤
        ((p + 1) / 2) ^ L
  | 0 => by
      calc ((range (p ^ 0)).filter _).card ≤ (range (p ^ 0)).card := card_filter_le _ _
        _ = 1 := by simp
        _ = ((p + 1) / 2) ^ 0 := by simp
  | L + 1 => by
      set S := (range (p ^ (L + 1))).filter fun m => ∀ r < L + 1, 2 * ((m / p ^ r) % p) < p
      set V := (range (p ^ L)).filter fun m => ∀ r < L, 2 * ((m / p ^ r) % p) < p
      have hcard : S.card ≤ (range ((p + 1) / 2) ×ˢ V).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m % p, m / p)) ?_ ?_
        · intro m hm
          obtain ⟨hmr, hmd⟩ := mem_filter.mp hm
          have hmlt : m < p ^ (L + 1) := mem_range.mp hmr
          refine mem_product.mpr ⟨?_, ?_⟩
          · refine mem_range.mpr ?_
            dsimp only
            have h0 := hmd 0 (Nat.succ_pos L)
            simp only [pow_zero, Nat.div_one] at h0
            omega
          · refine mem_filter.mpr ⟨mem_range.mpr ?_, fun r hr => ?_⟩
            · dsimp only
              rw [pow_succ] at hmlt
              exact (Nat.div_lt_iff_lt_mul hp).mpr hmlt
            · dsimp only
              have hstep : m / p / p ^ r = m / p ^ (r + 1) := by
                rw [Nat.div_div_eq_div_mul, ← pow_succ']
              rw [hstep]
              exact hmd (r + 1) (Nat.succ_lt_succ hr)
        · intro m₁ _ m₂ _ hEq
          have h1 : m₁ % p = m₂ % p := congrArg Prod.fst hEq
          have h2 : m₁ / p = m₂ / p := congrArg Prod.snd hEq
          rw [← Nat.div_add_mod m₁ p, ← Nat.div_add_mod m₂ p, h1, h2]
      calc S.card ≤ (range ((p + 1) / 2) ×ˢ V).card := hcard
        _ = ((p + 1) / 2) * V.card := by rw [card_product, card_range]
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ L := Nat.mul_le_mul_left _ (card_low_digits_le hp L)
        _ = ((p + 1) / 2) ^ (L + 1) := (pow_succ' _ _).symm

private theorem card_bad_prime_shift_le {y k i p L X : ℕ}
    (hy : 2 * k + 1 ≤ y) (hi : i ≤ k) (hp : p.Prime) (hpy : y < p) :
    ((range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      p ∣ n - i ∧ ∀ r < L, 2 * (((n - i) / p / p ^ r) % p) < p).card
      ≤ (X / p ^ (L + 1) + 1) * ((p + 1) / 2) ^ L := by
  set Q := p ^ (L + 1)
  set M := y.factorial ^ 2
  set S := (range X).filter fun t =>
    let n := M * (t + 1) - 1
    p ∣ n - i ∧ ∀ r < L, 2 * (((n - i) / p / p ^ r) % p) < p
  set V := (range (p ^ L)).filter fun m => ∀ r < L, 2 * ((m / p ^ r) % p) < p
  have hQpos : 0 < Q := pow_pos hp.pos (L + 1)
  have hcop : M.Coprime Q := by
    have hndvd : ¬ p ∣ y.factorial := by
      rw [hp.dvd_factorial]
      omega
    have hcp : y.factorial.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    exact (hcp.pow_left 2).pow_right (L + 1)
  have hpQ : p ∣ Q := dvd_pow_self p (Nat.succ_ne_zero L)
  have hcard : S.card ≤ (range (X / Q + 1) ×ˢ V).card := by
    refine Finset.card_le_card_of_injOn
      (fun t => (t / Q, ((M * (t + 1) - 1 - i) % Q) / p)) ?_ ?_
    · intro t ht
      obtain ⟨htr, htdvd, htdig⟩ := mem_filter.mp ht
      have htX : t < X := mem_range.mp htr
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right htX.le)
      · have hmodlt : (M * (t + 1) - 1 - i) % Q < p ^ L * p := by
          simpa [Q, pow_succ] using Nat.mod_lt (M * (t + 1) - 1 - i) hQpos
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hmodlt
      · intro r hr
        dsimp only
        have hqeq : ((M * (t + 1) - 1 - i) % Q) / p = ((M * (t + 1) - 1 - i) / p) % p ^ L := by
          dsimp only [Q]
          rw [pow_succ', Nat.mod_mul_right_div_self]
        rw [hqeq]
        set m := (M * (t + 1) - 1 - i) / p
        have hLsplit : p ^ L = p ^ r * p ^ (L - r) := by
          rw [← pow_add, Nat.add_sub_of_le hr.le]
        have hstep : (m % p ^ L) / p ^ r = (m / p ^ r) % p ^ (L - r) := by
          rw [hLsplit, Nat.mod_mul_right_div_self]
        rw [hstep, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : L - r ≠ 0))]
        exact htdig r hr
    · intro t₁ ht₁ t₂ ht₂ hEq
      have hdvd₁ : p ∣ M * (t₁ + 1) - 1 - i := (mem_filter.mp ht₁).2.1
      have hdvd₂ : p ∣ M * (t₂ + 1) - 1 - i := (mem_filter.mp ht₂).2.1
      have hqEq : t₁ / Q = t₂ / Q := congrArg Prod.fst hEq
      have hrEq : ((M * (t₁ + 1) - 1 - i) % Q) / p = ((M * (t₂ + 1) - 1 - i) % Q) / p :=
        congrArg Prod.snd hEq
      have hpdvd₁ : p ∣ (M * (t₁ + 1) - 1 - i) % Q := (Nat.dvd_mod_iff hpQ).mpr hdvd₁
      have hpdvd₂ : p ∣ (M * (t₂ + 1) - 1 - i) % Q := (Nat.dvd_mod_iff hpQ).mpr hdvd₂
      have hmodEq : (M * (t₁ + 1) - 1 - i) % Q = (M * (t₂ + 1) - 1 - i) % Q := by
        rw [← Nat.mul_div_cancel' hpdvd₁, ← Nat.mul_div_cancel' hpdvd₂, hrEq]
      have hmeqSub : (M * (t₁ + 1) - 1 - i) ≡ (M * (t₂ + 1) - 1 - i) [MOD Q] := hmodEq
      have hsub₁ : M * (t₁ + 1) - 1 - i + (i + 1) = M * (t₁ + 1) := by
        have h : i + 1 ≤ M * (t₁ + 1) := shift_le_factorial_sq_mul (t := t₁) hy hi
        omega
      have hsub₂ : M * (t₂ + 1) - 1 - i + (i + 1) = M * (t₂ + 1) := by
        have h : i + 1 ≤ M * (t₂ + 1) := shift_le_factorial_sq_mul (t := t₂) hy hi
        omega
      have hmeqMul : M * (t₁ + 1) ≡ M * (t₂ + 1) [MOD Q] := by
        rw [← hsub₁, ← hsub₂]
        exact hmeqSub.add_right (i + 1)
      have hmeqSucc : t₁ + 1 ≡ t₂ + 1 [MOD Q] :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm hmeqMul
      have hmeqT : t₁ % Q = t₂ % Q := Nat.ModEq.add_right_cancel' 1 hmeqSucc
      rw [← Nat.div_add_mod t₁ Q, ← Nat.div_add_mod t₂ Q, hqEq, hmeqT]
  calc S.card ≤ (range (X / Q + 1) ×ˢ V).card := hcard
    _ = (X / Q + 1) * V.card := by rw [card_product, card_range]
    _ ≤ (X / Q + 1) * ((p + 1) / 2) ^ L := Nat.mul_le_mul_left _ (card_low_digits_le hp.pos L)

private theorem dyadic_prime_card_bound {m : ℕ} :
    m * ((Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ m := by
  set N := 2 ^ m
  set S := (Ioc N (2 * N)).filter Nat.Prime
  have h2N : 2 ^ (m + 1) = 2 * N := pow_succ' 2 m
  rw [h2N]
  have hdvd : ∀ p ∈ S, p ∣ (2 * N).choose N := by
    intro p hpS
    obtain ⟨hpI, hp⟩ := mem_filter.mp hpS
    obtain ⟨hp_gt, hp_le⟩ := mem_Ioc.mp hpI
    have hfac : (2 * N).choose N * N.factorial * N.factorial = (2 * N).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : N ≤ 2 * N)
      have hsub : 2 * N - N = N := by omega
      simpa [hsub] using h
    have hp2N : p ∣ (2 * N).factorial := hp.dvd_factorial.mpr hp_le
    have hpN : ¬ p ∣ N.factorial := by
      rw [hp.dvd_factorial]
      omega
    rw [← hfac] at hp2N
    rcases hp.dvd_mul.mp hp2N with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hpN
    · exact absurd h2 hpN
  have hprod_dvd : (∏ p ∈ S, p) ∣ (2 * N).choose N := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ (2 * N).choose N) →
        (∏ p ∈ T, p) ∣ (2 * N).choose N := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
          intro hpr hd
          rw [Finset.prod_insert ha]
          have hap : a.Prime := hpr a (mem_insert_self a s)
          have hcop_as : a.Coprime (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hap (hpr p (mem_insert_of_mem hp))).mpr fun h => ha (h ▸ hp)
          exact hcop_as.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self a s))
            (ih (fun p hp => hpr p (mem_insert_of_mem hp))
              (fun p hp => hd p (mem_insert_of_mem hp)))
    exact haux S (fun p hp => (mem_filter.mp hp).2) hdvd
  have hprod_le : ∏ p ∈ S, p ≤ (2 * N).choose N :=
    Nat.le_of_dvd (Nat.choose_pos (by omega : N ≤ 2 * N)) hprod_dvd
  have hchoose_le : (2 * N).choose N ≤ 2 ^ (2 * N) := by
    rw [← Nat.sum_range_choose (2 * N)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hpow_le : 2 ^ (m * S.card) ≤ ∏ p ∈ S, p := by
    rw [pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hpS => (mem_Ioc.mp (mem_filter.mp hpS).1).1.le
  have h2pow : 2 ^ (m * S.card) ≤ 2 ^ (2 * N) := hpow_le.trans (hprod_le.trans hchoose_le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow

private theorem geom_sum_two_three_eq (K : ℕ) :
    ∀ d : ℕ, (∑ L ∈ Icc K (K + d), 3 ^ (K + d - L) * 2 ^ L) + 2 ^ (K + d + 1) =
      3 ^ (d + 1) * 2 ^ K
  | 0 => by
      simp only [add_zero, Icc_self, sum_singleton, Nat.sub_self, pow_zero, one_mul]
      ring
  | d + 1 => by
      have hmem : K + d + 1 ∉ Icc K (K + d) := by simp
      have hIcc : Icc K (K + (d + 1)) = insert (K + d + 1) (Icc K (K + d)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hzero : K + (d + 1) - (K + d + 1) = 0 := by omega
      rw [hIcc, sum_insert hmem, hzero, pow_zero, one_mul]
      have hshift :
          ∑ L ∈ Icc K (K + d), 3 ^ (K + (d + 1) - L) * 2 ^ L =
            3 * ∑ L ∈ Icc K (K + d), 3 ^ (K + d - L) * 2 ^ L := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun L hL => ?_
        have hLe : L ≤ K + d := (mem_Icc.mp hL).2
        have hsub : K + (d + 1) - L = (K + d - L) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      rw [hshift]
      have ih := geom_sum_two_three_eq K d
      have hpow2 : 2 ^ (K + (d + 1) + 1) = 2 * 2 ^ (K + d + 1) := by
        have h : K + (d + 1) + 1 = (K + d + 1) + 1 := by omega
        rw [h, pow_succ']
      have hpow3 : 3 ^ (d + 1 + 1) = 3 * 3 ^ (d + 1) := pow_succ' 3 (d + 1)
      rw [hpow2, hpow3]
      linarith

private theorem exists_pow_three_ge_mul_pow_two :
    ∀ A : ℕ, ∃ K : ℕ, 2 ≤ K ∧ A * 2 ^ K ≤ 3 ^ K := by
  have haux : ∀ n : ℕ, n * 2 ^ (2 * n) ≤ 3 ^ (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        cases n with
        | zero => norm_num
        | succ n =>
            have h2 : 2 ^ (2 * (n + 2)) = 4 * 2 ^ (2 * (n + 1)) := by
              have : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
              rw [this, pow_add]
              ring
            have h3 : 3 ^ (2 * (n + 2)) = 9 * 3 ^ (2 * (n + 1)) := by
              have : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
              rw [this, pow_add]
              ring
            rw [h2, h3]
            have hlin : 4 * (n + 2) ≤ 9 * (n + 1) := by omega
            calc (n + 2) * (4 * 2 ^ (2 * (n + 1)))
                = (4 * (n + 2)) * 2 ^ (2 * (n + 1)) := by ring
              _ ≤ (9 * (n + 1)) * 2 ^ (2 * (n + 1)) := Nat.mul_le_mul_right _ hlin
              _ = 9 * ((n + 1) * 2 ^ (2 * (n + 1))) := by ring
              _ ≤ 9 * 3 ^ (2 * (n + 1)) := Nat.mul_le_mul_left 9 ih
  intro A
  refine ⟨2 * max A 1, ?_, ?_⟩
  · have : 1 ≤ max A 1 := le_max_right A 1
    omega
  · calc A * 2 ^ (2 * max A 1)
        ≤ max A 1 * 2 ^ (2 * max A 1) := Nat.mul_le_mul_right _ (le_max_left A 1)
      _ ≤ 3 ^ (2 * max A 1) := haux (max A 1)

private theorem block_sum_bound {y k i L X M : ℕ}
    (hy : 2 * k + 1 ≤ y) (hi : i ≤ k) (hMX : 2 ^ M ≤ X) :
    3 ^ L * ∑ m ∈ (Icc 1 M).filter (fun m => (L + 2) * (m + 1) ≤ M ∧ M < (L + 3) * (m + 1)),
      ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun p => p.Prime ∧ y < p),
        ((range X).filter fun t =>
          let n := y.factorial ^ 2 * (t + 1) - 1
          p ∣ n - i ∧ ∀ r < L, 2 * (((n - i) / p / p ^ r) % p) < p).card
      ≤ 8 * 2 ^ L * X := by
  set blk := (Icc 1 M).filter fun m => (L + 2) * (m + 1) ≤ M ∧ M < (L + 3) * (m + 1)
  let A : ℕ → ℕ := fun m =>
    ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun p => p.Prime ∧ y < p),
      ((range X).filter fun t =>
        let n := y.factorial ^ 2 * (t + 1) - 1
        p ∣ n - i ∧ ∀ r < L, 2 * (((n - i) / p / p ^ r) % p) < p).card
  have hAm : ∀ m ∈ blk, m * (3 ^ L * A m) ≤ 4 * 2 ^ L * X := by
    intro m hm
    obtain ⟨hmI, hmLo, _⟩ := mem_filter.mp hm
    set Sm := (Ioc (2 ^ m) (2 ^ (m + 1))).filter fun p => p.Prime ∧ y < p
    have hperP : ∀ p ∈ Sm, 2 ^ m * (3 ^ L * ((range X).filter fun t =>
        let n := y.factorial ^ 2 * (t + 1) - 1
        p ∣ n - i ∧ ∀ r < L, 2 * (((n - i) / p / p ^ r) % p) < p).card) ≤ 2 * 2 ^ L * X := by
      intro p hpS
      obtain ⟨hpI, hp, hpy⟩ := mem_filter.mp hpS
      obtain ⟨hp_gt, hp_le⟩ := mem_Ioc.mp hpI
      have hcard := card_bad_prime_shift_le (L := L) (X := X) hy hi hp hpy
      have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm1
      have hp3 : 3 ≤ p := by omega
      have h32 : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
      have hpow32 : 3 ^ L * ((p + 1) / 2) ^ L ≤ 2 ^ L * p ^ L := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left h32 L
      have hpL2 : p ^ (L + 2) ≤ X := by
        calc p ^ (L + 2) ≤ (2 ^ (m + 1)) ^ (L + 2) := Nat.pow_le_pow_left hp_le (L + 2)
          _ = 2 ^ ((L + 2) * (m + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmLo
          _ ≤ X := hMX
      have hpL1 : p ^ (L + 1) ≤ X :=
        (Nat.le_mul_of_pos_right (p ^ (L + 1)) hp.pos).trans (by rwa [← pow_succ])
      have hquot : p ^ (L + 1) * (X / p ^ (L + 1) + 1) ≤ 2 * X := by
        have h1 : 1 ≤ X / p ^ (L + 1) := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by simpa using hpL1)
        have h2 : p ^ (L + 1) * (X / p ^ (L + 1)) ≤ X := Nat.mul_div_le X (p ^ (L + 1))
        nlinarith
      calc 2 ^ m * (3 ^ L * ((range X).filter _).card)
          ≤ p * (3 ^ L * ((range X).filter _).card) := Nat.mul_le_mul_right _ hp_gt.le
        _ ≤ p * (3 ^ L * ((X / p ^ (L + 1) + 1) * ((p + 1) / 2) ^ L)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
        _ = p * (X / p ^ (L + 1) + 1) * (3 ^ L * ((p + 1) / 2) ^ L) := by ring
        _ ≤ p * (X / p ^ (L + 1) + 1) * (2 ^ L * p ^ L) := Nat.mul_le_mul_left _ hpow32
        _ = 2 ^ L * (p ^ (L + 1) * (X / p ^ (L + 1) + 1)) := by rw [pow_succ']; ring
        _ ≤ 2 ^ L * (2 * X) := Nat.mul_le_mul_left _ hquot
        _ = 2 * 2 ^ L * X := by ring
    have hsumP : 2 ^ m * (3 ^ L * A m) ≤ Sm.card * (2 * 2 ^ L * X) := by
      dsimp only [A]
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ p ∈ Sm, 2 ^ m * (3 ^ L * ((range X).filter _).card)
          ≤ ∑ _p ∈ Sm, (2 * 2 ^ L * X) := Finset.sum_le_sum hperP
        _ = Sm.card * (2 * 2 ^ L * X) := by rw [Finset.sum_const, smul_eq_mul]
    have hSm_le : m * Sm.card ≤ 2 * 2 ^ m := by
      have hsub : Sm ⊆ (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime := by
        intro p hpS
        obtain ⟨hpI, hp, _⟩ := mem_filter.mp hpS
        exact mem_filter.mpr ⟨hpI, hp⟩
      exact (Nat.mul_le_mul_left m (Finset.card_le_card hsub)).trans dyadic_prime_card_bound
    have hmul : 2 ^ m * (m * (3 ^ L * A m)) ≤ 2 ^ m * (4 * 2 ^ L * X) := by
      calc 2 ^ m * (m * (3 ^ L * A m))
          = m * (2 ^ m * (3 ^ L * A m)) := by ring
        _ ≤ m * (Sm.card * (2 * 2 ^ L * X)) := Nat.mul_le_mul_left m hsumP
        _ = (m * Sm.card) * (2 * 2 ^ L * X) := by ring
        _ ≤ (2 * 2 ^ m) * (2 * 2 ^ L * X) := Nat.mul_le_mul_right _ hSm_le
        _ = 2 ^ m * (4 * 2 ^ L * X) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide : 0 < 2) m)
  by_cases hne : blk.Nonempty
  · set mmin := blk.min' hne
    set mmax := blk.max' hne
    have hmmin : mmin ∈ blk := Finset.min'_mem blk hne
    have hmmax : mmax ∈ blk := Finset.max'_mem blk hne
    have hMpos : 0 < M := by
      have h1 := (mem_filter.mp hmmin).2.1
      have h2 := (mem_Icc.mp (mem_filter.mp hmmin).1).1
      nlinarith
    have hfirst : 3 ^ L * A mmin ≤ 4 * 2 ^ L * X := by
      have hm1 : 1 ≤ mmin := (mem_Icc.mp (mem_filter.mp hmmin).1).1
      calc 3 ^ L * A mmin = 1 * (3 ^ L * A mmin) := (one_mul _).symm
        _ ≤ mmin * (3 ^ L * A mmin) := Nat.mul_le_mul_right _ hm1
        _ ≤ 4 * 2 ^ L * X := hAm mmin hmmin
    have hrest_each : ∀ m ∈ blk.erase mmin, M * (3 ^ L * A m) ≤ 8 * (L + 3) * 2 ^ L * X := by
      intro m hm
      have hmb : m ∈ blk := mem_of_mem_erase hm
      have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hmb).1).1
      have hMlt : M < (L + 3) * (m + 1) := (mem_filter.mp hmb).2.2
      have hMle : M ≤ 2 * (L + 3) * m := by nlinarith
      calc M * (3 ^ L * A m)
          ≤ (2 * (L + 3) * m) * (3 ^ L * A m) := Nat.mul_le_mul_right _ hMle
        _ = 2 * (L + 3) * (m * (3 ^ L * A m)) := by ring
        _ ≤ 2 * (L + 3) * (4 * 2 ^ L * X) := Nat.mul_le_mul_left _ (hAm m hmb)
        _ = 8 * (L + 3) * 2 ^ L * X := by ring
    have hcard_erase : (L + 2) * (L + 3) * (blk.erase mmin).card ≤ M := by
      have hsub : blk ⊆ Icc mmin mmax := fun m hm =>
        mem_Icc.mpr ⟨Finset.min'_le blk m hm, Finset.le_max' blk m hm⟩
      have hcle : blk.card ≤ mmax + 1 - mmin := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      have herase_card : (blk.erase mmin).card = blk.card - 1 := Finset.card_erase_of_mem hmmin
      have hle_diff : (blk.erase mmin).card ≤ mmax - mmin := by omega
      have hlo : (L + 2) * (mmax + 1) ≤ M := (mem_filter.mp hmmax).2.1
      have hhi : M < (L + 3) * (mmin + 1) := (mem_filter.mp hmmin).2.2
      have hmle : mmin ≤ mmax := Finset.min'_le blk mmax hmmax
      have h1 : (L + 2) * (L + 3) * (mmax + 1) ≤ (L + 3) * M := by nlinarith
      have h2 : (L + 2) * M < (L + 2) * (L + 3) * (mmin + 1) := by nlinarith
      have hdiff : (L + 2) * (L + 3) * (mmax - mmin) ≤ M := by
        have heq : (L + 2) * (L + 3) * (mmax - mmin) + (L + 2) * (L + 3) * (mmin + 1) =
            (L + 2) * (L + 3) * (mmax + 1) := by
          rw [← mul_add, show mmax - mmin + (mmin + 1) = mmax + 1 by omega]
        have hMsplit : (L + 3) * M = (L + 2) * M + M := by ring
        linarith
      exact (Nat.mul_le_mul_left _ hle_diff).trans hdiff
    have hrest_sum : M * (3 ^ L * ∑ m ∈ blk.erase mmin, A m) ≤
        (blk.erase mmin).card * (8 * (L + 3) * 2 ^ L * X) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ m ∈ blk.erase mmin, M * (3 ^ L * A m)
          ≤ ∑ _m ∈ blk.erase mmin, (8 * (L + 3) * 2 ^ L * X) := Finset.sum_le_sum hrest_each
        _ = (blk.erase mmin).card * (8 * (L + 3) * 2 ^ L * X) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hrest : 3 ^ L * ∑ m ∈ blk.erase mmin, A m ≤ 4 * 2 ^ L * X := by
      have hMmul : M * ((L + 2) * (3 ^ L * ∑ m ∈ blk.erase mmin, A m)) ≤
          M * (8 * 2 ^ L * X) := by
        calc M * ((L + 2) * (3 ^ L * ∑ m ∈ blk.erase mmin, A m))
            = (L + 2) * (M * (3 ^ L * ∑ m ∈ blk.erase mmin, A m)) := by ring
          _ ≤ (L + 2) * ((blk.erase mmin).card * (8 * (L + 3) * 2 ^ L * X)) :=
              Nat.mul_le_mul_left _ hrest_sum
          _ = ((L + 2) * (L + 3) * (blk.erase mmin).card) * (8 * 2 ^ L * X) := by ring
          _ ≤ M * (8 * 2 ^ L * X) := Nat.mul_le_mul_right _ hcard_erase
      have hLmul : (L + 2) * (3 ^ L * ∑ m ∈ blk.erase mmin, A m) ≤ 8 * 2 ^ L * X :=
        Nat.le_of_mul_le_mul_left hMmul hMpos
      have h2mul : 2 * (3 ^ L * ∑ m ∈ blk.erase mmin, A m) ≤ 2 * (4 * 2 ^ L * X) := by
        calc 2 * (3 ^ L * ∑ m ∈ blk.erase mmin, A m)
            ≤ (L + 2) * (3 ^ L * ∑ m ∈ blk.erase mmin, A m) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 8 * 2 ^ L * X := hLmul
          _ = 2 * (4 * 2 ^ L * X) := by ring
      exact Nat.le_of_mul_le_mul_left h2mul (by decide : 0 < 2)
    have hsplit : ∑ m ∈ blk, A m = A mmin + ∑ m ∈ blk.erase mmin, A m :=
      (Finset.add_sum_erase blk A hmmin).symm
    change 3 ^ L * ∑ m ∈ blk, A m ≤ 8 * 2 ^ L * X
    rw [hsplit, mul_add]
    linarith
  · have hemp : blk = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change 3 ^ L * ∑ m ∈ blk, A m ≤ 8 * 2 ^ L * X
    rw [hemp, Finset.sum_empty, mul_zero]
    exact Nat.zero_le _

private theorem power_prime_bad_bound {k D : ℕ} (hk : 6 ≤ k) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ y : ℕ, 2 * k + 1 ≤ y → ∀ X : ℕ,
      max (y.factorial ^ 2) (2 ^ (K + 2)) ≤ X →
      D * ((range X).filter fun t =>
        let n := y.factorial ^ 2 * (t + 1) - 1
        ∃ p : ℕ, p.Prime ∧ y < p ∧ ∃ i ≤ k, p ∣ n - i ∧ p ^ (4 * (K + 2)) ≤ n - i ∧
          ∀ r : ℕ, 2 * (((n - i) / p / p ^ r) % p) < p).card ≤ X := by
  obtain ⟨K, hK2, hKpow⟩ := exists_pow_three_ge_mul_pow_two (24 * (k + 1) * D)
  refine ⟨K, hK2, fun y hy X hX => ?_⟩
  have hXf : y.factorial ^ 2 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ^ (K + 2) ≤ X := (le_max_right _ _).trans hX
  set M := Nat.log 2 X
  have hXpos : 0 < X := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) (K + 2)) hX2
  have hMX : 2 ^ M ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
  have hXltM : X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hKM2 : K + 2 ≤ M := Nat.le_log_of_pow_le (by decide : 1 < 2) hX2
  have hKM : K ≤ M := by omega
  set badP := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ ∃ i ≤ k, p ∣ n - i ∧ p ^ (4 * (K + 2)) ≤ n - i ∧
      ∀ r : ℕ, 2 * (((n - i) / p / p ^ r) % p) < p
  let B : ℕ → ℕ → ℕ → Finset ℕ := fun i L p =>
    (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      p ∣ n - i ∧ ∀ r < L, 2 * (((n - i) / p / p ^ r) % p) < p
  let blk : ℕ → Finset ℕ := fun L =>
    (Icc 1 M).filter fun m => (L + 2) * (m + 1) ≤ M ∧ M < (L + 3) * (m + 1)
  let Sm : ℕ → Finset ℕ := fun m =>
    (Ioc (2 ^ m) (2 ^ (m + 1))).filter fun p => p.Prime ∧ y < p
  have hsub : badP ⊆ (range (k + 1)).biUnion fun i =>
      (Icc K M).biUnion fun L => (blk L).biUnion fun m => (Sm m).biUnion fun p => B i L p := by
    intro t ht
    obtain ⟨htr, p, hp, hpy, i, hi, hdiv, hpE, hdig⟩ := mem_filter.mp ht
    have htX : t < X := mem_range.mp htr
    have hni_le_X2 : y.factorial ^ 2 * (t + 1) - 1 - i ≤ X ^ 2 := by
      have h1 : y.factorial ^ 2 * (t + 1) - 1 - i ≤ y.factorial ^ 2 * (t + 1) := by omega
      have h2 : y.factorial ^ 2 * (t + 1) ≤ X * X := Nat.mul_le_mul hXf htX
      simpa [sq] using h1.trans h2
    have hp2K : p ^ (2 * (K + 2)) ≤ X := by
      have hsq : (p ^ (2 * (K + 2))) ^ 2 ≤ X ^ 2 := by
        calc (p ^ (2 * (K + 2))) ^ 2 = p ^ (4 * (K + 2)) := by rw [← pow_mul]; ring_nf
          _ ≤ y.factorial ^ 2 * (t + 1) - 1 - i := hpE
          _ ≤ X ^ 2 := hni_le_X2
      nlinarith
    set m := Nat.log 2 p
    have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ p)
    have h2m_le : 2 ^ m ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have h2m_lt : 2 ^ m < p := by
      refine lt_of_le_of_ne h2m_le ?_
      intro heq
      have h2dvd : 2 ∣ p := by
        rw [← heq]
        exact dvd_pow_self 2 (by omega : m ≠ 0)
      have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
      omega
    have hp_le2m : p ≤ 2 ^ (m + 1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    have hKmM : (K + 2) * (m + 1) ≤ M := by
      have hpow : 2 ^ ((K + 2) * (m + 1)) < 2 ^ (M + 1) := by
        calc 2 ^ ((K + 2) * (m + 1))
            ≤ 2 ^ (2 * m * (K + 2)) :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by nlinarith)
          _ = (2 ^ m) ^ (2 * (K + 2)) := by rw [← pow_mul]; ring_nf
          _ < p ^ (2 * (K + 2)) := Nat.pow_lt_pow_left h2m_lt (by omega)
          _ ≤ X := hp2K
          _ < 2 ^ (M + 1) := hXltM
      have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
      omega
    set L := M / (m + 1) - 2
    have hdiv_ge : K + 2 ≤ M / (m + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hKmM
    have hL2 : L + 2 = M / (m + 1) := by omega
    have hL_ge : K ≤ L := by omega
    have hL_le : L ≤ M := (Nat.sub_le _ _).trans (Nat.div_le_self M (m + 1))
    have hm_leM : m ≤ M := by nlinarith
    have hLo : (L + 2) * (m + 1) ≤ M := by
      rw [hL2]
      exact Nat.div_mul_le_self M (m + 1)
    have hHi : M < (L + 3) * (m + 1) := by
      have hq : M < (M / (m + 1) + 1) * (m + 1) := by
        have hrem := Nat.mod_lt M (Nat.succ_pos m)
        have hdm := Nat.div_add_mod M (m + 1)
        nlinarith
      have hL3 : L + 3 = M / (m + 1) + 1 := by omega
      rwa [hL3]
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    refine mem_biUnion.mpr ⟨L, mem_Icc.mpr ⟨hL_ge, hL_le⟩, ?_⟩
    refine mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_leM⟩, hLo, hHi⟩, ?_⟩
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2m_lt, hp_le2m⟩, hp, hpy⟩, ?_⟩
    exact mem_filter.mpr ⟨htr, hdiv, fun r _ => hdig r⟩
  have hcard_le : badP.card ≤ ∑ i ∈ range (k + 1),
      ∑ L ∈ Icc K M, ∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card := by
    calc badP.card
        ≤ ((range (k + 1)).biUnion fun i =>
            (Icc K M).biUnion fun L => (blk L).biUnion fun m =>
              (Sm m).biUnion fun p => B i L p).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ range (k + 1), ((Icc K M).biUnion fun L =>
            (blk L).biUnion fun m => (Sm m).biUnion fun p => B i L p).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ L ∈ Icc K M, ((blk L).biUnion fun m =>
            (Sm m).biUnion fun p => B i L p).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ L ∈ Icc K M, ∑ m ∈ blk L,
            ((Sm m).biUnion fun p => B i L p).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ L ∈ Icc K M, ∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hperI : ∀ i ∈ range (k + 1),
      3 ^ K * (∑ L ∈ Icc K M, ∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card) ≤ 24 * 2 ^ K * X := by
    intro i hiR
    have hi : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hiR)
    have hMsum : 3 ^ M * (∑ L ∈ Icc K M, ∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card) ≤
        3 ^ (M - K) * (24 * 2 ^ K * X) := by
      rw [Finset.mul_sum]
      have hterm : ∀ L ∈ Icc K M,
          3 ^ M * (∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card) ≤
            (3 ^ (M - L) * 2 ^ L) * (8 * X) := by
        intro L hL
        have hLM : L ≤ M := (mem_Icc.mp hL).2
        have h3M : 3 ^ M = 3 ^ (M - L) * 3 ^ L := by
          rw [← pow_add, Nat.sub_add_cancel hLM]
        have hblk := block_sum_bound (L := L) hy hi hMX
        calc 3 ^ M * (∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card)
            = 3 ^ (M - L) * (3 ^ L * (∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card)) := by
                rw [h3M, mul_assoc]
          _ ≤ 3 ^ (M - L) * (8 * 2 ^ L * X) := Nat.mul_le_mul_left _ hblk
          _ = (3 ^ (M - L) * 2 ^ L) * (8 * X) := by ring
      have hgeom : ∑ L ∈ Icc K M, 3 ^ (M - L) * 2 ^ L ≤ 3 * 3 ^ (M - K) * 2 ^ K := by
        have heq := geom_sum_two_three_eq K (M - K)
        have hKadd : K + (M - K) = M := Nat.add_sub_of_le hKM
        rw [hKadd, pow_succ' 3 (M - K)] at heq
        linarith
      calc ∑ L ∈ Icc K M, 3 ^ M * (∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card)
          ≤ ∑ L ∈ Icc K M, (3 ^ (M - L) * 2 ^ L) * (8 * X) := Finset.sum_le_sum hterm
        _ = (∑ L ∈ Icc K M, 3 ^ (M - L) * 2 ^ L) * (8 * X) := (Finset.sum_mul ..).symm
        _ ≤ (3 * 3 ^ (M - K) * 2 ^ K) * (8 * X) := Nat.mul_le_mul_right _ hgeom
        _ = 3 ^ (M - K) * (24 * 2 ^ K * X) := by ring
    have h3M : 3 ^ M = 3 ^ (M - K) * 3 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hKM]
    rw [h3M, mul_assoc] at hMsum
    exact Nat.le_of_mul_le_mul_left hMsum (pow_pos (by decide : 0 < 3) (M - K))
  have h3K_bad : 3 ^ K * badP.card ≤ (k + 1) * (24 * 2 ^ K * X) := by
    calc 3 ^ K * badP.card
        ≤ 3 ^ K * ∑ i ∈ range (k + 1),
            ∑ L ∈ Icc K M, ∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∑ i ∈ range (k + 1),
            3 ^ K * (∑ L ∈ Icc K M, ∑ m ∈ blk L, ∑ p ∈ Sm m, (B i L p).card) := Finset.mul_sum ..
      _ ≤ ∑ _i ∈ range (k + 1), (24 * 2 ^ K * X) := Finset.sum_le_sum hperI
      _ = (k + 1) * (24 * 2 ^ K * X) := by rw [Finset.sum_const, card_range, smul_eq_mul]
  have h3K_mul : 3 ^ K * (D * badP.card) ≤ 3 ^ K * X := by
    calc 3 ^ K * (D * badP.card)
        = D * (3 ^ K * badP.card) := by ring
      _ ≤ D * ((k + 1) * (24 * 2 ^ K * X)) := Nat.mul_le_mul_left D h3K_bad
      _ = (24 * (k + 1) * D * 2 ^ K) * X := by ring
      _ ≤ 3 ^ K * X := Nat.mul_le_mul_right X hKpow
  exact Nat.le_of_mul_le_mul_left h3K_mul (pow_pos (by decide : 0 < 3) K)

end

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨Y₁, h1⟩ := h1 k hk
  obtain ⟨d, Y₂, h2⟩ := h2 k hk
  refine ⟨2 * d + 1, max (2 * k + 1) (max Y₁ Y₂), fun y hy => ?_⟩
  have hyk : 2 * k + 1 ≤ y := (le_max_left _ _).trans hy
  have hy1 : Y₁ ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy2 : Y₂ ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  obtain ⟨c, X₁, hc1, hdense⟩ := h1 y hy1
  obtain ⟨K, hK2, hpow⟩ := power_prime_bad_bound (D := c * (4 * d + 4)) hk
  set E := 4 * (K + 2)
  have hE2 : 2 ≤ E := by omega
  obtain ⟨Z, hZy, X₂, hlarge⟩ := h2 y hy2 E hE2
  refine ⟨max X₁ (max X₂ (max (y.factorial ^ 2) (max (2 ^ (K + 2)) (c * (4 * d + 4) * Z ^ E)))),
    fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXf : y.factorial ^ 2 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXK : 2 ^ (K + 2) ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXZ : c * (4 * d + 4) * Z ^ E ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  let smooth := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
  let bad := smooth.filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ≤ 2 * n ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ j : ℕ, 2 * ((n / p) % p ^ j) < p ^ j
  let badLarge := smooth.filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ Z < p ∧ ∃ i ≤ k, p ∣ n - i ∧ p ^ 2 ≤ n - i ∧
      n - i < p ^ E ∧ ∀ r < E - 1, 2 * (((n - i) / p / p ^ r) % p) < p
  let badPower := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ ∃ i ≤ k, p ∣ n - i ∧ p ^ E ≤ n - i ∧
      ∀ r : ℕ, 2 * (((n - i) / p / p ^ r) % p) < p
  have hsub : bad ⊆ badLarge ∪ (badPower ∪ range (Z ^ E)) := by
    intro t ht
    obtain ⟨htSmooth, p, hp, hpy, hsq2, ⟨i, hi, hdiv⟩, hlow⟩ := mem_filter.mp ht
    have htX : t ∈ range X := (mem_filter.mp htSmooth).1
    have ⟨hcof, hsq⟩ := cofactor_eq_and_sq_le hyk hi hp hpy hdiv hsq2 hlow
    have hdig : ∀ r : ℕ, 2 * (((y.factorial ^ 2 * (t + 1) - 1 - i) / p / p ^ r) % p) < p := by
      intro r
      rw [← hcof]
      exact low_digits_of_low_suffixes hp.pos hlow r
    by_cases hpE : p ^ E ≤ y.factorial ^ 2 * (t + 1) - 1 - i
    · exact mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨htX, p, hp, hpy, i, hi, hdiv, hpE, hdig⟩))
    · have hpElt : y.factorial ^ 2 * (t + 1) - 1 - i < p ^ E := Nat.lt_of_not_ge hpE
      by_cases hpZ : Z < p
      · exact mem_union_left _
          (mem_filter.mpr ⟨htSmooth, p, hp, hpZ, i, hi, hdiv, hsq, hpElt, fun r _ => hdig r⟩)
      · have hpZle : p ≤ Z := Nat.le_of_not_gt hpZ
        have ht_lt : t < Z ^ E := by
          calc t < y.factorial ^ 2 * (t + 1) - 1 - i := lt_factorial_sq_sub hyk (by omega) hi
            _ < p ^ E := hpElt
            _ ≤ Z ^ E := Nat.pow_le_pow_left hpZle E
        exact mem_union_right _ (mem_union_right _ (mem_range.mpr ht_lt))
  have hbad_le : bad.card ≤ badLarge.card + badPower.card + Z ^ E := by
    calc bad.card
        ≤ (badLarge ∪ (badPower ∪ range (Z ^ E))).card := Finset.card_le_card hsub
      _ ≤ badLarge.card + (badPower ∪ range (Z ^ E)).card := Finset.card_union_le _ _
      _ ≤ badLarge.card + (badPower.card + (range (Z ^ E)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = badLarge.card + badPower.card + Z ^ E := by rw [card_range]; omega
  have hsm_dense : X ≤ c * smooth.card := hdense X hX1
  have hbadL : (d + 1) * badLarge.card ≤ d * smooth.card := hlarge X hX2
  have hbadP_X : c * (4 * d + 4) * badPower.card ≤ X := hpow y hyk X (max_le hXf hXK)
  have hbadP : (4 * d + 4) * badPower.card ≤ smooth.card := by
    have hmul : c * ((4 * d + 4) * badPower.card) ≤ c * smooth.card := by
      calc c * ((4 * d + 4) * badPower.card)
          = c * (4 * d + 4) * badPower.card := by ring
        _ ≤ X := hbadP_X
        _ ≤ c * smooth.card := hsm_dense
    exact Nat.le_of_mul_le_mul_left hmul hc1
  have hbadZ : (4 * d + 4) * Z ^ E ≤ smooth.card := by
    have hmul : c * ((4 * d + 4) * Z ^ E) ≤ c * smooth.card := by
      calc c * ((4 * d + 4) * Z ^ E)
          = c * (4 * d + 4) * Z ^ E := by ring
        _ ≤ X := hXZ
        _ ≤ c * smooth.card := hsm_dense
    exact Nat.le_of_mul_le_mul_left hmul hc1
  change (2 * d + 1 + 1) * bad.card ≤ (2 * d + 1) * smooth.card
  nlinarith

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R1
