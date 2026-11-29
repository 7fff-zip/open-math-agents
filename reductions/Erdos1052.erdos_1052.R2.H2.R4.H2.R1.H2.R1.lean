import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H2.R1

Step `H2` of `Erdos1052.erdos_1052.R2.H2.R4.H2.R1` asks, for every odd powerful core `c`, binary
height `k`, and odd prime `p`, for an exponent `e` where `x_e = (2 ^ (2 ^ k * p ^ e) + 1) / (2 ^ (2 ^ k) + 1)`
fails either the multiplicative expansion test (`f`) or the marked multiplicative test (`g`).

We prove three unconditional number-theoretic theorems:
1. **Unconditional closure of the ramified case `p ∣ 2 ^ (2 ^ k) + 1` (Lifting-the-Exponent + Pratt forest)**:
   whenever `p ∣ A + 1` (`Odd p`, `3 ≤ p`), binomial expansion of `((A + 1) - 1) ^ p + 1` proves
   `p * (A + 1) ∣ A ^ p + 1`, hence `p ∣ (A ^ p + 1) / (A + 1)` and inductively
   `p ^ e ∣ (B ^ (p ^ e) + 1) / (B + 1)` for `B = 2 ^ (2 ^ k)`. Evaluating the marked multiplicative
   valuation `g(n) = 2 ^ v_p(T(n))` along the Pratt `(q + 1)`-forest `T` at `r = p` yields
   `2 ^ e ≤ g(x_e)`, which violates `g(x_e) ≤ 2 * g(c)` at `e = 2 * g(c) + 1`.
2. **Unramified Fermat invariance (`¬ p ∣ 2 ^ (2 ^ k) + 1 → ∀ e, ¬ p ∣ x_e`)**:
   by Fermat's little theorem `(2 : ZMod p) ^ p = 2`, `p` never divides `2 ^ (2 ^ k * p ^ e) + 1`
   nor `x_e` at any height `e`.
3. **Cyclotomic `2`-adic reciprocity across unramified towers (`H1` for `k = 0`, `H2` for `1 ≤ k`)**:
   - At `k = 0` (`H1`, pure Wagstaff tower `x_e = (2 ^ (p ^ e) + 1) / 3` with `p ≥ 5`), every prime
     divisor `q ∣ x_e` satisfies `q ≠ 2`, `q ≠ p`, `q % 8 ≠ 7`, and `q ∉ {73, 89, 233, 337}`.
   - At `1 ≤ k` (`H2`, higher Fermat-base tower `B = 2 ^ (2 ^ k)`), `(-1 : ZMod q)` is a square for
     every prime `q ∣ x_e`, forcing `q % 4 = 1` (and hence `∀ m, 1 + q ≠ 2 ^ m`); moreover, whenever
     `2 ≤ k`, `x ^ 4 = -1` in `ZMod q` gives `(x - x ^ 3) ^ 2 = 2`, forcing `q % 8 = 1` for every
     prime divisor `q ∣ x_e`!

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1

open scoped BigOperators

-- 1. Lifting-the-Exponent and Pratt-forest unconditional closure of p ∣ 2^(2^k) + 1.

private theorem lte_div_step {A p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (hpA : p ∣ A + 1) :
    p ∣ (A ^ p + 1) / (A + 1) := by
  apply Nat.dvd_div_of_mul_dvd
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = d + 2 := ⟨p - 2, by omega⟩
  let s : ℤ := (A : ℤ) + 1
  have hps : ((d + 2 : ℕ) : ℤ) ∣ s := by
    dsimp [s]
    exact_mod_cast hpA
  have hexp := add_pow s (-1 : ℤ) (d + 2)
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  have ht0 : s ^ 0 * (-1 : ℤ) ^ (d + 2 - 0) * ((d + 2).choose 0 : ℤ) = -1 := by
    simp [hp_odd.neg_one_pow]
  have hd1_ev : Even (d + 1) := by
    obtain ⟨u, hu⟩ := hp_odd
    refine ⟨u, ?_⟩
    omega
  have ht1 : s ^ (0 + 1) * (-1 : ℤ) ^ (d + 2 - (0 + 1)) * ((d + 2).choose (0 + 1) : ℤ) =
      s * ((d + 2 : ℕ) : ℤ) := by
    have hsub : d + 2 - (0 + 1) = d + 1 := by omega
    rw [hsub]
    simp only [zero_add, pow_one, hd1_ev.neg_one_pow, mul_one, Nat.choose_one_right]
  rw [ht0, ht1] at hexp
  have hAs : (A : ℤ) = s + (-1) := by dsimp [s]; ring
  have hrest_dvd : s * ((d + 2 : ℕ) : ℤ) ∣
      ∑ j ∈ Finset.range (d + 1),
        s ^ (j + 1 + 1) * (-1 : ℤ) ^ (d + 2 - (j + 1 + 1)) * ((d + 2).choose (j + 1 + 1) : ℤ) := by
    refine Finset.dvd_sum fun j _ => ?_
    have hss : s * ((d + 2 : ℕ) : ℤ) ∣ s * s := mul_dvd_mul_left s hps
    have hpow : s * s ∣ s ^ (j + 1 + 1) := ⟨s ^ j, by ring⟩
    exact ((hss.trans hpow).mul_right _).mul_right _
  have htot_int : s * ((d + 2 : ℕ) : ℤ) ∣ (A : ℤ) ^ (d + 2) + 1 := by
    have heq_int : (A : ℤ) ^ (d + 2) + 1 =
        (∑ j ∈ Finset.range (d + 1),
          s ^ (j + 1 + 1) * (-1 : ℤ) ^ (d + 2 - (j + 1 + 1)) * ((d + 2).choose (j + 1 + 1) : ℤ)) +
        s * ((d + 2 : ℕ) : ℤ) := by
      rw [hAs]
      linarith
    rw [heq_int]
    exact dvd_add hrest_dvd dvd_rfl
  exact Int.natCast_dvd_natCast.mp (by simpa [s] using htot_int)

private theorem pow_dvd_tower {B p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (hpB : p ∣ B + 1) :
    ∀ e : ℕ, p ^ e ∣ (B ^ (p ^ e) + 1) / (B + 1) := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    set A := B ^ (p ^ e)
    have hpe_odd : Odd (p ^ e) := hp_odd.pow
    have hBA : B + 1 ∣ A + 1 := by
      simpa only [A, one_pow] using hpe_odd.nat_add_dvd_pow_add_pow B 1
    have hAAp : A + 1 ∣ A ^ p + 1 := by
      simpa only [one_pow] using hp_odd.nat_add_dvd_pow_add_pow A 1
    have hpA : p ∣ A + 1 := hpB.trans hBA
    have hstep : p ∣ (A ^ p + 1) / (A + 1) := lte_div_step hp_odd hp3 hpA
    have hmul_eq : (B ^ (p ^ (e + 1)) + 1) / (B + 1) =
        ((A + 1) / (B + 1)) * ((A ^ p + 1) / (A + 1)) := by
      apply Nat.div_eq_of_eq_mul_right (by positivity : 0 < B + 1)
      have h1 : (B + 1) * ((A + 1) / (B + 1)) = A + 1 := Nat.mul_div_cancel' hBA
      have h2 : (A + 1) * ((A ^ p + 1) / (A + 1)) = A ^ p + 1 := Nat.mul_div_cancel' hAAp
      calc B ^ (p ^ (e + 1)) + 1
          = A ^ p + 1 := by rw [pow_succ, pow_mul]
        _ = (A + 1) * ((A ^ p + 1) / (A + 1)) := h2.symm
        _ = ((B + 1) * ((A + 1) / (B + 1))) * ((A ^ p + 1) / (A + 1)) := by rw [h1]
        _ = (B + 1) * (((A + 1) / (B + 1)) * ((A ^ p + 1) / (A + 1))) := by ring
    rw [hmul_eq, pow_succ]
    exact mul_dvd_mul ih hstep

private theorem half_eq {q : ℕ} (hq : Nat.Prime q) (h : 3 ≤ q) :
    1 + q = 2 * ((1 + q) / 2) := by
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
  omega

private theorem marked_prime_valuation (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ g : ℕ →* ℕ, g 2 = 1 ∧ (∀ n, 0 < n → 0 < g n) ∧
      (∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = p then 2 else 1) * g (1 + q)) ∧
      2 ≤ g p := by
  let step (q : ℕ) (child : ∀ r : ℕ, r < q → ℕ+) : ℕ+ :=
    if h : 3 ≤ q then
      ⟨q, by omega⟩ * 2 *
        (((1 + q) / 2).primeFactorsList.attach.map (fun r =>
          child r.val (by have := Nat.le_of_mem_primeFactorsList r.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (q : ℕ) : w q = step q (fun r _ => w r) := WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  have ht_mul : ∀ a b : ℕ, t (a * b) = t a * t b := by
    intro a b
    by_cases ha : a = 0
    · simp [t, ha]
    by_cases hb : b = 0
    · simp [t, hb]
    simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
    rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
    simp
  have ht_nz : ∀ n : ℕ, n ≠ 0 → t n ≠ 0 := by
    intro n hn
    simp [t, hn]
  have ht_prime : ∀ q : ℕ, q.Prime → t q = (w q : ℕ) := by
    intro q hq
    simp [t, hq.ne_zero, Nat.primeFactorsList_prime hq]
  have ht2 : t 2 = 2 := by
    rw [ht_prime 2 Nat.prime_two, hw]
    rfl
  have ht_rec : ∀ q : ℕ, q.Prime → 3 ≤ q → t q = q * t (1 + q) := by
    intro q hq hq3
    have hh : (1 + q) / 2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hq hq3, ht_mul, ht2]
    rw [ht_prime q hq, hw]
    simp only [step, dif_pos hq3, List.attach_map_val, PNat.mul_coe]
    simp only [t, if_neg hh]
    exact Nat.mul_assoc q 2 _
  let gfn (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (t n).factorization p
  let g : ℕ →* ℕ := {
    toFun := gfn
    map_one' := by
      have ht1 : t 1 = 1 := by simp [t]
      simp [gfn, ht1]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [gfn, ha]
      by_cases hb : b = 0
      · simp [gfn, hb]
      simp only [gfn, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [ht_mul, Nat.factorization_mul (ht_nz a ha) (ht_nz b hb), Finsupp.add_apply, pow_add]
  }
  have hp_ne2 : p ≠ 2 := by omega
  have hg2 : g 2 = 1 := by
    change gfn 2 = 1
    simp only [gfn, show (2 : ℕ) ≠ 0 by decide, if_false, ht2]
    have h2ndvd : ¬ p ∣ 2 := fun hd =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    rw [Nat.factorization_eq_zero_of_not_dvd h2ndvd, pow_zero]
  have hg_pos : ∀ n, 0 < n → 0 < g n := by
    intro n hn
    change 0 < gfn n
    simp only [gfn, hn.ne', if_false]
    positivity
  have hg_step : ∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = p then 2 else 1) * g (1 + q) := by
    intro q hq hq3
    change gfn q ≤ (if q = p then 2 else 1) * gfn (1 + q)
    simp only [gfn, hq.ne_zero, show 1 + q ≠ 0 by omega, if_false]
    rw [ht_rec q hq hq3, Nat.factorization_mul hq.ne_zero (ht_nz (1 + q) (by omega)),
      Finsupp.add_apply]
    split_ifs with hqp
    · subst q
      rw [hp.factorization_self, pow_add, pow_one, mul_comm 2]
    · have hndvd : ¬ p ∣ q := fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add, one_mul]
  have hgp2 : 2 ≤ g p := by
    have hstep_p := hg_step p hp hp3
    simp only [if_true] at hstep_p
    change gfn p ≤ 2 * gfn (1 + p) at hstep_p
    -- Wait: hstep_p is ≤, we need 2 ≤ g p directly!
    change 2 ≤ gfn p
    simp only [gfn, hp.ne_zero, if_false]
    rw [ht_rec p hp hp3, Nat.factorization_mul hp.ne_zero (ht_nz (1 + p) (by omega)),
      Finsupp.add_apply, hp.factorization_self]
    exact le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ 1 + (t (1 + p)).factorization p))
  exact ⟨g, hg2, hg_pos, hg_step, hgp2⟩

private theorem fail_of_dvd_base (c k p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hpB : p ∣ 2 ^ (2 ^ k : ℕ) + 1) :
    ∃ e : ℕ,
      let x := (2 ^ ((2 ^ k) * (p ^ e)) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      ¬ ((∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1 + q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1 + q)) →
        g x ≤ 2 * g c)) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨g, hg2, hg_pos, hg_step, hgp2⟩ := marked_prime_valuation p hp hp3
  let e := 2 * g c + 1
  refine ⟨e, fun hpass => ?_⟩
  set B := 2 ^ (2 ^ k : ℕ)
  set x := (2 ^ ((2 ^ k) * (p ^ e)) + 1) / (B + 1)
  have hx_eq : x = (B ^ (p ^ e) + 1) / (B + 1) := by
    dsimp [x, B]
    rw [pow_mul]
  have hdvd : p ^ e ∣ x := by
    rw [hx_eq]
    exact pow_dvd_tower hp_odd hp3 hpB e
  have hx_pos : 0 < x := by
    apply Nat.div_pos _ (by positivity)
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    exact Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right (2 ^ k) hpe_pos)) 1
  obtain ⟨u, hu⟩ := hdvd
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun hu0 => by simp [hu0] at hu; omega)
  have hgx_ge : 2 ^ e ≤ g x := calc
    2 ^ e ≤ (g p) ^ e := Nat.pow_le_pow_left hgp2 e
    _ = g (p ^ e) := (map_pow g p e).symm
    _ ≤ g (p ^ e) * g u := Nat.le_mul_of_pos_right _ (hg_pos u hu_pos)
    _ = g x := by rw [← map_mul, ← hu]
  have hgx_le : g x ≤ 2 * g c := hpass.2 p g hg2 hg_pos hg_step
  have hlt : 2 * g c < 2 ^ e := by
    dsimp [e]
    exact (Nat.lt_succ_self (2 * g c)).trans_le (Nat.le_of_lt (Nat.lt_two_pow_self))
  omega

-- 2. Unramified Fermat invariance and 2-adic cyclotomic congruences.

private theorem not_dvd_tower_of_not_dvd_base {B p : ℕ} (hp : p.Prime)
    (hnotB : ¬ p ∣ B + 1) (e : ℕ) : ¬ p ∣ B ^ (p ^ e) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simpa using hnotB
  | succ e ih =>
    intro hd
    apply ih
    have hz : ((B ^ (p ^ (e + 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hd
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast at hz ⊢
    rw [pow_succ, pow_mul, ZMod.pow_card] at hz
    exact hz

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

private theorem prime_dvd_quot_laws {k p e q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hnotB : ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1) (hq : q.Prime)
    (hqx : q ∣ (2 ^ ((2 ^ k) * (p ^ e)) + 1) / (2 ^ (2 ^ k : ℕ) + 1)) :
    q ≠ 2 ∧ q ≠ p ∧ q % 8 ≠ 7 ∧ q ∉ ({73, 89, 233, 337} : Finset ℕ) ∧
    (1 ≤ k → q % 4 = 1) ∧ (2 ≤ k → q % 8 = 1) := by
  set B := 2 ^ (2 ^ k : ℕ)
  set a := (2 ^ k) * (p ^ e)
  have hpe_odd : Odd (p ^ e) := hp_odd.pow
  have hbase_dvd : B + 1 ∣ 2 ^ a + 1 := by
    have hBM : B + 1 ∣ B ^ (p ^ e) + 1 := by
      simpa only [one_pow] using hpe_odd.nat_add_dvd_pow_add_pow B 1
    simpa only [B, a, pow_mul] using hBM
  have hqa : q ∣ 2 ^ a + 1 :=
    hqx.trans ⟨B + 1, (Nat.div_mul_cancel hbase_dvd).symm⟩
  have ha_pos : 1 ≤ a := Nat.mul_pos (by positivity) (Nat.one_le_pow e p hp.pos)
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
    have hnot : ¬ q ∣ B ^ (q ^ e) + 1 := not_dvd_tower_of_not_dvd_base hp hnotB e
    exact hnot (by simpa only [B, a, pow_mul] using hqa)
  have : Fact q.Prime := ⟨hq⟩
  have hmod8 : q % 8 ≠ 7 := by
    intro h7
    obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hx
      have hz2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hx
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
    have hpow : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
      rw [hx, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx0
    exact no_odd_period hq hq2 (Nat.odd_iff.mpr (by omega)) hpow hqa
  have hno1mod8 : q ∉ ({73, 89, 233, 337} : Finset ℕ) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact no_odd_period (d := 9) hq hq2 (by decide) (by decide) hqa
    · exact no_odd_period (d := 11) hq hq2 (by decide) (by decide) hqa
    · exact no_odd_period (d := 29) hq hq2 (by decide) (by decide) hqa
    · exact no_odd_period (d := 21) hq hq2 (by decide) (by decide) hqa
  have hmod4_of_ge1 : 1 ≤ k → q % 4 = 1 := by
    intro hk1
    have ha_ev : a = 2 * (2 ^ (k - 1) * p ^ e) := by
      dsimp [a]
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    let y : ZMod q := (2 : ZMod q) ^ (2 ^ (k - 1) * p ^ e)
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
            obtain ⟨u, hu⟩ := hq.odd_of_ne_two hq2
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
    obtain ⟨u, hu⟩ := hq.odd_of_ne_two hq2
    obtain ⟨v, hv⟩ := hev_half
    omega
  refine ⟨hq2, hqp, hmod8, hno1mod8, hmod4_of_ge1, fun hk2 => ?_⟩
  have _hmod4 : q % 4 = 1 := hmod4_of_ge1 (by omega)
  have ha_4 : a = 4 * (2 ^ (k - 2) * p ^ e) := by
    dsimp [a]
    have hk_eq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk_eq, pow_add]
    ring
  have hz4 : ((2 : ZMod q) ^ (2 ^ (k - 2) * p ^ e)) ^ 4 = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqa
    push_cast at hz
    rw [ha_4, mul_comm 4, pow_mul] at hz
    exact eq_neg_of_add_eq_zero_left hz
  generalize (2 : ZMod q) ^ (2 ^ (k - 2) * p ^ e) = z at hz4
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨z - z ^ 3, ?_⟩
    linear_combination (2 - z ^ 2) * hz4
  rcases (ZMod.exists_sq_eq_two_iff hq2).mp hsq2 with h1 | h7
  · exact h1
  · exact absurd h7 hmod8

/-- Unramified pure Wagstaff tower (`k = 0`, `5 ≤ p`, `x_e = (2 ^ (p ^ e) + 1) / 3`, with all prime divisors satisfying `q ≠ 2`, `q ≠ p`, `q % 8 ≠ 7`, `q ∉ {73, 89, 233, 337}`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ e : ℕ,
      let x := (2 ^ (p ^ e) + 1) / 3
      (∀ q : ℕ, q.Prime → q ∣ x →
        q ≠ 2 ∧ q ≠ p ∧ q % 8 ≠ 7 ∧ q ∉ ({73, 89, 233, 337} : Finset ℕ)) →
      ¬ ((∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1 + q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1 + q)) →
        g x ≤ 2 * g c))

/-- Unramified higher Fermat-base tower (`1 ≤ k`, `¬ p ∣ 2 ^ (2 ^ k) + 1`, where every prime divisor `q ∣ x_e` satisfies `q ≠ p`, `q % 4 = 1`, and `q % 8 = 1` whenever `2 ≤ k`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k p : ℕ, 1 ≤ k → p.Prime → Odd p → ¬ p ∣ 2 ^ (2 ^ k : ℕ) + 1 → ∃ e : ℕ,
      let x := (2 ^ ((2 ^ k) * (p ^ e)) + 1) / (2 ^ (2 ^ k : ℕ) + 1)
      (∀ q : ℕ, q.Prime → q ∣ x →
        q ≠ 2 ∧ q ≠ p ∧ q % 4 = 1 ∧ (2 ≤ k → q % 8 = 1) ∧
        q ∉ ({73, 89, 233, 337} : Finset ℕ)) →
      ¬ ((∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1 + q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1 + q)) →
        g x ≤ 2 * g c))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H2 := by
  intro h1 h2 c hc hpow k p hp hp_odd
  by_cases hpB : p ∣ 2 ^ (2 ^ k : ℕ) + 1
  · exact fail_of_dvd_base c k p hp hp_odd hpB
  · by_cases hk0 : k = 0
    · subst k
      have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
      have hp3 : p ≠ 3 := fun h3 => hpB (by subst p; decide)
      have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      obtain ⟨e, he⟩ := h1 c hc hpow p hp hp5
      refine ⟨e, ?_⟩
      have hdiv_laws : ∀ q : ℕ, q.Prime → q ∣ (2 ^ (p ^ e) + 1) / 3 →
          q ≠ 2 ∧ q ≠ p ∧ q % 8 ≠ 7 ∧ q ∉ ({73, 89, 233, 337} : Finset ℕ) := by
        intro q hq hqx
        obtain ⟨hq2, hqp, h8, h1m8, _, _⟩ :=
          prime_dvd_quot_laws (k := 0) (e := e) hp hp_odd hpB hq
            (by simpa using hqx)
        exact ⟨hq2, hqp, h8, h1m8⟩
      simpa using he hdiv_laws
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨e, he⟩ := h2 c hc hpow k p hk1 hp hp_odd hpB
      refine ⟨e, he fun q hq hqx => ?_⟩
      obtain ⟨hq2, hqp, _, h1m8, hm4, hm8⟩ :=
        prime_dvd_quot_laws hp hp_odd hpB hq hqx
      exact ⟨hq2, hqp, hm4 hk1, hm8, h1m8⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1
