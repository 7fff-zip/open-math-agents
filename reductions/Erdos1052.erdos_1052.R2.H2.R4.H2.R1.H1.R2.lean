import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R2

Step `H1` of `Erdos1052.erdos_1052.R2.H2.R4.H2.R1` asks for finiteness of odd primes `p` such that
the cyclotomic quotient `x_p = (2 ^ (2 ^ k * p) + 1) / (2 ^ (2 ^ k) + 1)` passes both the
multiplicative expansion test (`f`) and the marked valuation test (`g`).

We establish three unconditional cyclotomic and reciprocity laws before splitting unramified
indices into prime quotients (`H1`, generalized Wagstaff primes) and composite quotients (`H2`):
1. **Unconditional elimination of ramified primes `p ∣ 2 ^ (2 ^ k) + 1`**:
   those primes form a subset of `(2 ^ (2 ^ k) + 1).primeFactors`, which is unconditionally finite.
2. **Primitive-prime-divisor congruence `2 * p ∣ q - 1` (`2 * p + 1 ≤ q`)**:
   when `¬ p ∣ B + 1` (`B = 2 ^ (2 ^ k)`), expanding `(B + 1) * ∑_{j < p} (-B)^j = B ^ p + 1` over
   `ℤ` shows `¬ q ∣ B + 1` for every prime `q ∣ x_p` (otherwise `0 ≡ x_p ≡ p (mod q)` forces `q = p`,
   contradicting `(B : ZMod p) ^ p = B`). Lifting `(B : ZMod q)` to a unit `u : (ZMod q)ˣ`, we prove
   `u ^ (2 * p) = 1`, `u ^ 2 ≠ 1`, and `u ^ p = -1 ≠ 1`, so `orderOf u = 2 * p`, whence Lagrange's
   theorem gives `2 * p ∣ q - 1` and `2 * p + 1 ≤ q`.
3. **Quadratic reciprocity & composite square bound (`(2 * p + 1) ^ 2 ≤ x_p` when `¬ x_p.Prime`)**:
   - Every prime divisor `q ∣ x_p` satisfies `q % 8 ≠ 7`, `q % 4 = 1` when `1 ≤ k`, and `q % 8 = 1`
     when `2 ≤ k`.
   - Since `B ≥ 2` and `p ≥ 3`, `x_p ≥ 3`; thus if `¬ x_p.Prime` (`H2`), `x_p = d * (x_p / d)` with
     two proper divisors `> 1`, each having a prime factor `≥ 2 * p + 1`, forcing
     `(2 * p + 1) ^ 2 ≤ x_p`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2

open scoped BigOperators

private theorem alt_geom_sum_int (b : ℤ) :
    ∀ n : ℕ, (b + 1) * (∑ j ∈ Finset.range n, (-b) ^ j) = 1 - (-b) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem ramified_primes_finite (k : ℕ) :
    {p : ℕ | p.Prime ∧ p ∣ 2 ^ (2 ^ k : ℕ) + 1}.Finite := by
  set M := 2 ^ (2 ^ k : ℕ) + 1
  have hM0 : M ≠ 0 := by positivity
  refine M.primeFactors.finite_toSet.subset ?_
  rintro p ⟨hp, hdvd⟩
  exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hM0⟩)

private theorem no_odd_period {a q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd_odd : Odd d) (hper : (2 : ZMod q) ^ d = 1) (hdvd : q ∣ 2 ^ a + 1) : False := by
  have hneg : (2 : ZMod q) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have heq : (1 : ZMod q) = -1 := calc
    (1 : ZMod q) = ((2 : ZMod q) ^ d) ^ a := by rw [hper, one_pow]
    _ = ((2 : ZMod q) ^ a) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (-1 : ZMod q) ^ d := by rw [hneg]
    _ = -1 := hd_odd.neg_one_pow
  have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination heq
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))

private theorem unramified_prime_divisor_laws {k p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hnotB : ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1) (hq : q.Prime)
    (hqx : q ∣ (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) :
    2 * p ∣ q - 1 ∧ 2 * p + 1 ≤ q ∧ q % 8 ≠ 7 ∧
    (1 ≤ k → q % 4 = 1) ∧ (2 ≤ k → q % 8 = 1) := by
  set B := 2 ^ (2 ^ k : ℕ)
  set a := (2 ^ k) * p
  set x := (2 ^ a + 1) / (B + 1)
  have hBM : B + 1 ∣ 2 ^ a + 1 := by
    have hd : B + 1 ∣ B ^ p + 1 := by
      simpa only [one_pow] using hp_odd.nat_add_dvd_pow_add_pow B 1
    simpa only [B, a, pow_mul] using hd
  have hqa : q ∣ 2 ^ a + 1 := hqx.trans ⟨B + 1, (Nat.div_mul_cancel hBM).symm⟩
  have ha_pos : 1 ≤ a := Nat.mul_pos (by positivity) hp.pos
  have hseed_odd : Odd (2 ^ a + 1) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    have hexp : a = (a - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hseed_odd
    obtain ⟨v, hv⟩ := hqa
    omega
  have hqp : q ≠ p := by
    rintro rfl
    have : Fact q.Prime := ⟨hp⟩
    have hz : ((B ^ q + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr (by simpa only [B, a, pow_mul] using hqa)
    push_cast at hz
    rw [ZMod.pow_card] at hz
    exact hnotB ((ZMod.natCast_eq_zero_iff (B + 1) q).mp (by push_cast; exact hz))
  have : Fact q.Prime := ⟨hq⟩
  have hx_int : (x : ℤ) = ∑ j ∈ Finset.range p, (-(B : ℤ)) ^ j := by
    apply mul_left_cancel₀ (by positivity : ((B : ℤ) + 1) ≠ 0)
    have hmul_nat : (B + 1) * x = B ^ p + 1 := by
      have hm := Nat.mul_div_cancel' hBM
      simpa only [B, a, x, pow_mul] using hm
    have hmul_int : ((B : ℤ) + 1) * (x : ℤ) = (B : ℤ) ^ p + 1 := by exact_mod_cast hmul_nat
    rw [hmul_int, alt_geom_sum_int (B : ℤ) p]
    have hneg_pow : (-(B : ℤ)) ^ p = -((B : ℤ) ^ p) := hp_odd.neg_pow (B : ℤ)
    linarith
  have hnot_qB : ¬ q ∣ B + 1 := by
    intro hqB
    have hBz : (B : ZMod q) = -1 := by
      have hz : ((B + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqB
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hxz0 : (x : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff x q).mpr hqx
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hx_int
    push_cast at hcast
    rw [hxz0, hBz, neg_neg] at hcast
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((ZMod.natCast_eq_zero_iff p q).mp hcast.symm))
  have hBp_neg1 : (B : ZMod q) ^ p = -1 := by
    have hz : ((B ^ p + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr (by simpa only [B, a, pow_mul] using hqa)
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hB2p_1 : (B : ZMod q) ^ (2 * p) = 1 := by
    rw [mul_comm 2 p, pow_mul, hBp_neg1]
    norm_num
  have h2p_pos : 1 ≤ 2 * p := by have := hp.two_le; omega
  let u : (ZMod q)ˣ := Units.mkOfMulEqOne (B : ZMod q) ((B : ZMod q) ^ (2 * p - 1)) (by
    rw [← pow_succ', show 2 * p - 1 + 1 = 2 * p by omega, hB2p_1])
  have hu_val : (u : ZMod q) = (B : ZMod q) := rfl
  have hu_pow_2p : u ^ (2 * p) = 1 := by
    ext
    push_cast
    exact hB2p_1
  have hdvd_2p : orderOf u ∣ 2 * p := orderOf_dvd_of_pow_eq_one hu_pow_2p
  have hnot_dvd_2 : ¬ orderOf u ∣ 2 := by
    intro hd2
    have hu2 : u ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
    -- Wait: let's use orderOf_dvd_iff_pow_eq_one!
    have hB2 : (B : ZMod q) ^ 2 = 1 := by
      have hval := congrArg (Units.val : (ZMod q)ˣ → ZMod q) hu2
      simpa [hu_val] using hval
    have hfac : ((B : ZMod q) - 1) * ((B : ZMod q) + 1) = 0 := by
      linear_combination hB2
    rcases mul_eq_zero.mp hfac with hB1 | hBneg1
    · have hBeq1 : (B : ZMod q) = 1 := sub_eq_zero.mp hB1
      rw [hBeq1, one_pow] at hBp_neg1
      have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hBp_neg1
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
    · exact hnot_qB ((ZMod.natCast_eq_zero_iff (B + 1) q).mp (by push_cast; exact hBneg1))
  have hnot_dvd_p : ¬ orderOf u ∣ p := by
    intro hdp
    have hup : u ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hdp
    have hBp1 : (B : ZMod q) ^ p = 1 := by
      have hval := congrArg (Units.val : (ZMod q)ˣ → ZMod q) hup
      simpa [hu_val] using hval
    rw [hBp1] at hBp_neg1
    have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hBp_neg1
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
  have hord_eq : orderOf u = 2 * p := by
    have hp2_ne : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
    have hcop2 : Nat.Coprime (orderOf u) 2 ∨ 2 ∣ orderOf u := by
      by_cases h2d : 2 ∣ orderOf u
      · exact Or.inr h2d
      · exact Or.inl (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
    rcases hcop2 with hcop | ⟨m, hm⟩
    · exfalso
      exact hnot_dvd_p (hcop.dvd_of_dvd_mul_left hdvd_2p)
    · have hm_dvd_p : m ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hm ▸ hdvd_2p)
      rcases hp.eq_one_or_self_of_dvd m hm_dvd_p with rfl | rfl
      · exfalso
        exact hnot_dvd_2 ⟨1, by omega⟩
      · exact hm
  have h2p_qm1 : 2 * p ∣ q - 1 := by
    have hd_card : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rwa [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hd_card
  have hqm1_pos : 1 ≤ q - 1 := by have := hq.two_le; omega
  have h2p1_le : 2 * p + 1 ≤ q := by
    have hle := Nat.le_of_dvd hqm1_pos h2p_qm1
    omega
  have hmod8 : q % 8 ≠ 7 := by
    intro h7
    obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hy
      have hz2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hy
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
    have hpow : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
      rw [hy, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hy0
    exact no_odd_period hq hq2 (Nat.odd_iff.mpr (by omega)) hpow hqa
  have hmod4_of_ge1 : 1 ≤ k → q % 4 = 1 := by
    intro hk1
    have ha_ev : a = 2 * (2 ^ (k - 1) * p) := by
      dsimp [a]
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    let y : ZMod q := (2 : ZMod q) ^ (2 ^ (k - 1) * p)
    have hy2 : y ^ 2 = -1 := by
      have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqa
      push_cast at hz
      rw [ha_ev, mul_comm 2, pow_mul] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hy0 : y ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by decide)] at hy2
      have hz1 : ((1 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hy2
      exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp hz1)
    have hferm : (-1 : ZMod q) ^ ((q - 1) / 2) = 1 := by
      calc (-1 : ZMod q) ^ ((q - 1) / 2)
          = (y ^ 2) ^ ((q - 1) / 2) := by rw [hy2]
        _ = y ^ (q - 1) := by
            rw [← pow_mul]
            obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
            congr 1
            omega
        _ = 1 := ZMod.pow_card_sub_one_eq_one hy0
    have hev_half : Even ((q - 1) / 2) := by
      rcases Nat.even_or_odd ((q - 1) / 2) with he | ho
      · exact he
      · exfalso
        rw [ho.neg_one_pow] at hferm
        have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -hferm
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
    obtain ⟨v, hv⟩ := hev_half
    omega
  refine ⟨h2p_qm1, h2p1_le, hmod8, hmod4_of_ge1, fun hk2 => ?_⟩
  have ha_4 : a = 4 * (2 ^ (k - 2) * p) := by
    dsimp [a]
    have hk_eq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk_eq, pow_add]
    ring
  have hz4 : ((2 : ZMod q) ^ (2 ^ (k - 2) * p)) ^ 4 = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqa
    push_cast at hz
    rw [ha_4, mul_comm 4, pow_mul] at hz
    exact eq_neg_of_add_eq_zero_left hz
  generalize (2 : ZMod q) ^ (2 ^ (k - 2) * p) = z at hz4
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨z - z ^ 3, ?_⟩
    linear_combination (2 - z ^ 2) * hz4
  rcases (ZMod.exists_sq_eq_two_iff hq2).mp hsq2 with h1 | h7
  · exact h1
  · exact absurd h7 hmod8

private theorem quot_ge_three (k : ℕ) {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    3 ≤ (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) := by
  set B := 2 ^ (2 ^ k : ℕ)
  have hB2 : 2 ≤ B :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow)
  have hBsq : 4 ≤ B ^ 2 := by nlinarith
  have hBcube : 3 * (B + 1) ≤ B ^ 3 + 1 := by
    rw [show B ^ 3 = B * B ^ 2 by ring]
    nlinarith
  have hB3_le : 3 * (B + 1) ≤ B ^ p + 1 :=
    le_trans hBcube (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hp3) 1)
  have hB3_le' : 3 * (B + 1) ≤ 2 ^ ((2 ^ k) * p) + 1 := by
    simpa only [B, pow_mul] using hB3_le
  exact (Nat.le_div_iff_mul_le (by omega : 0 < B + 1)).mpr hB3_le'

private theorem sq_le_of_composite {k p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hnotB : ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1)
    (hcomp : ¬ ((2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)).Prime) :
    (2 * p + 1) ^ 2 ≤ (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1) := by
  set x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hx3 : 3 ≤ x := quot_ge_three k hp_odd hp3
  obtain ⟨d, hd_dvd, hd2, hdx⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ x) hcomp
  have hm := Nat.mul_div_cancel' hd_dvd
  have hquot_gt1 : 1 < x / d := by
    by_contra! hle1
    have hle_d : d * (x / d) ≤ d * 1 := Nat.mul_le_mul_left d hle1
    omega
  obtain ⟨q₁, hq₁_pr, hq₁_d⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  obtain ⟨q₂, hq₂_pr, hq₂_qd⟩ := Nat.exists_prime_and_dvd (by omega : x / d ≠ 1)
  have hq₁_x : q₁ ∣ x := hq₁_d.trans hd_dvd
  have hq₂_x : q₂ ∣ x := hq₂_qd.trans (Nat.div_dvd_of_dvd hd_dvd)
  have h1 : 2 * p + 1 ≤ q₁ := (unramified_prime_divisor_laws hp hp_odd hnotB hq₁_pr hq₁_x).2.1
  have h2 : 2 * p + 1 ≤ q₂ := (unramified_prime_divisor_laws hp hp_odd hnotB hq₂_pr hq₂_x).2.1
  have hd_ge : 2 * p + 1 ≤ d := h1.trans (Nat.le_of_dvd (by omega) hq₁_d)
  have hqd_ge : 2 * p + 1 ≤ x / d := h2.trans (Nat.le_of_dvd (by omega) hq₂_qd)
  calc (2 * p + 1) ^ 2
      = (2 * p + 1) * (2 * p + 1) := sq _
    _ ≤ d * (x / d) := Nat.mul_le_mul hd_ge hqd_ge
    _ = x := hm

/-- Prime cyclotomic quotients `x_p = (2 ^ (2 ^ k * p) + 1) / (2 ^ (2 ^ k) + 1)` (`x_p.Prime`, `2 * p ∣ x_p - 1`, `x_p % 8 ≠ 7`, `x_p % 4 = 1` for `k ≥ 1`, `x_p % 8 = 1` for `k ≥ 2`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, {p : ℕ | p.Prime ∧ Odd p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
      let x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      x.Prime ∧ 2 * p ∣ x - 1 ∧ x % 8 ≠ 7 ∧
      (1 ≤ k → x % 4 = 1) ∧ (2 ≤ k → x % 8 = 1) ∧
      (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1 + q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1 + q)) →
        g x ≤ 2 * g c)}.Finite

/-- Composite cyclotomic quotients `x_p` (`¬ x_p.Prime`, `(2 * p + 1) ^ 2 ≤ x_p`, and every prime factor `q ∣ x_p` satisfies `2 * p ∣ q - 1`, `q % 8 ≠ 7`, `q % 4 = 1` for `k ≥ 1`, `q % 8 = 1` for `k ≥ 2`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, {p : ℕ | p.Prime ∧ Odd p ∧ ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 ∧
      let x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      ¬ x.Prime ∧ (2 * p + 1) ^ 2 ≤ x ∧
      (∀ q : ℕ, q.Prime → q ∣ x →
        2 * p ∣ q - 1 ∧ 2 * p + 1 ≤ q ∧ q % 8 ≠ 7 ∧
        (1 ≤ k → q % 4 = 1) ∧ (2 ≤ k → q % 8 = 1)) ∧
      (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1 + q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1 + q)) →
        g x ≤ 2 * g c)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H1 := by
  intro h1 h2 c hc hpow k
  refine ((ramified_primes_finite k).union ((h1 c hc hpow k).union (h2 c hc hpow k))).subset ?_
  rintro p ⟨hp, hp_odd, hpass1, hpass2⟩
  by_cases hram : p ∣ 2 ^ (2 ^ k : ℕ) + 1
  · exact Or.inl ⟨hp, hram⟩
  · set x := (2 ^ ((2 ^ k) * p) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
    by_cases hx_pr : x.Prime
    · obtain ⟨hd, _, h8, hm4, hm8⟩ :=
        unramified_prime_divisor_laws hp hp_odd hram hx_pr dvd_rfl
      exact Or.inr (Or.inl ⟨hp, hp_odd, hram, hx_pr, hd, h8, hm4, hm8, hpass1, hpass2⟩)
    · exact Or.inr (Or.inr ⟨hp, hp_odd, hram, hx_pr,
        sq_le_of_composite hp hp_odd hram hx_pr,
        fun q hq hqx => unramified_prime_divisor_laws hp hp_odd hram hq hqx,
        hpass1, hpass2⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R2
