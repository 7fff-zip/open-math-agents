import OMAStatements.S_oeis_a328745
import Mathlib

/-!
# Asymptotics of partial sums of OEIS A328745

We prove `OMA.S_oeis_a328745.main`: there exists `c : ℝ` with `0.40373 ≤ c` and `c < 0.40374`
such that `(∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / (n : ℝ) ^ 2 → c` as `n → ∞`.

1. Write `fa = fg * hid` in `ArithmeticFunction ℤ` where `fg = fa * hmuId` and
   `hmuId n = n * μ n`. Then `fg` is multiplicative, `fg 1 = 1`, `fg p = 0`, and
   `fg (p ^ (k + 1)) = a (p ^ (k + 1)) - p * a (p ^ k)`.
2. Prove `HasSum (fun e => (a (p ^ e) : ℝ) / p ^ (2 * e)) (S p)` where
   `S p = (1 - (p ^ 2)⁻¹)⁻¹ ^ p`, deduce `tsum_gTerm_prime_pow : ∑' e, gTerm (p ^ e) = E p`,
   and prove `Summable (fun d : ℕ => ‖gTerm d‖)` via `Nat.smoothNumbers` and the bound
   `∑' e, ‖gTerm (p ^ e)‖ ≤ 1 + 10 / p ^ 2 ≤ exp (10 / p ^ 2)`.
3. Deduce `(∑ k ∈ Icc 1 n, (a k : ℝ)) / n ^ 2 → c := (1 / 2) * ∑' d, gTerm d`
   by Tannery's dominated convergence theorem (`tendsto_tsum_of_dominated_convergence`).
4. Express `∑' d, gTerm d` as an Euler product `∏_{p < n} E p` and compare
   `(E p) ^ 2 / (1 - (p ^ 2)⁻¹) = (p - 1) / (p + 1) * S p ^ 2 = R p` against `ζ(2)⁻¹ = 6 / π ^ 2`.
5. Prove `1 ≤ R p ≤ exp (4 / (3 * p ^ 3))` for every prime `p` via monotonicity of explicit
   logarithmic bounding functions, combine with exact `decide`-checked hybrid bounds over
   primes `< 350` (`p < 17` exact powers, `17 ≤ p < 350` degree-4 partial series plus tail),
   and use `Real.pi_gt_d6` / `Real.pi_lt_d6` to place `0.40373 ≤ c < 0.40374`.
-/

namespace OeisA328745Proof

open OMA.S_oeis_a328745
open ArithmeticFunction Finset Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def fa : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (a n : ℤ), rfl⟩

private def hid : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ), rfl⟩

private def hmuId : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ) * μ n, by simp⟩

private def fg : ArithmeticFunction ℤ := fa * hmuId

private lemma a_one : a 1 = 1 := by simp [a]

private lemma a_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p ^ e) = Nat.choose (p + e - 1) e := by
  cases e with
  | zero => simp [a_one]
  | succ e =>
    unfold a
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, Finset.prod_singleton,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

private lemma fa_isMultiplicative : fa.IsMultiplicative := by
  refine ⟨by simp [fa, a_one], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [fa]
  by_cases hn : n = 0
  · subst hn; simp [fa]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [fa, coe_mk, hm, hn, hmn0, ↓reduceIte]
  norm_cast
  unfold a
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hmn.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_n : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hp
    have hfn : n.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_n
      exact hp_n
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_m : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hp
    have hfm : m.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_m
      exact hp_m
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, hfm, zero_add]

private lemma hmuId_isMultiplicative : hmuId.IsMultiplicative := by
  refine ⟨by simp [hmuId], fun {m n} hmn => ?_⟩
  simp only [hmuId, coe_mk, isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.cast_mul]
  ring

private lemma fg_isMultiplicative : fg.IsMultiplicative :=
  fa_isMultiplicative.mul hmuId_isMultiplicative

private lemma hid_mul_hmuId : hid * hmuId = 1 := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.mul_apply]
    have hcongr : (∑ x ∈ n.divisorsAntidiagonal, hid x.1 * hmuId x.2) =
        (n : ℤ) * ∑ x ∈ n.divisorsAntidiagonal, (ζ : ArithmeticFunction ℤ) x.1 * μ x.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmx := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := fun h0 => hmx.2 (by rw [← hmx.1, h0, zero_mul])
      have hzeta : (ζ : ArithmeticFunction ℤ) x.1 = 1 := by
        simp [ArithmeticFunction.zeta_apply, hx1]
      simp only [hid, hmuId, coe_mk, hzeta, one_mul]
      have hmul_z : (x.1 : ℤ) * (x.2 : ℤ) = (n : ℤ) := by exact_mod_cast hmx.1
      calc (x.1 : ℤ) * ((x.2 : ℤ) * μ x.2)
          = ((x.1 : ℤ) * (x.2 : ℤ)) * μ x.2 := by ring
        _ = (n : ℤ) * μ x.2 := by rw [hmul_z]
    rw [hcongr, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_zeta_mul_moebius]
    by_cases hn1 : n = 1 <;> simp [hn1]

private lemma fg_mul_hid : fg * hid = fa := by
  rw [fg, mul_assoc, mul_comm hmuId hid, hid_mul_hmuId, mul_one]

private lemma a_eq_sum_fg {k : ℕ} (hk : 1 ≤ k) :
    (a k : ℤ) = ∑ x ∈ k.divisorsAntidiagonal, fg x.1 * (x.2 : ℤ) := by
  have h1 : (fg * hid) k = (a k : ℤ) := by
    rw [fg_mul_hid, fa]
    simp [Nat.ne_of_gt hk]
  rw [← h1, ArithmeticFunction.mul_apply]
  rfl

private lemma fg_prime_pow {p : ℕ} (hp : p.Prime) :
    fg 1 = 1 ∧ fg p = 0 ∧
      ∀ k : ℕ, fg (p ^ (k + 1)) = (a (p ^ (k + 1)) : ℤ) - (p : ℤ) * (a (p ^ k) : ℤ) := by
  have hformula (e : ℕ) :
      fg (p ^ e) = ∑ j ∈ Finset.range (e + 1), fa (p ^ j) * hmuId (p ^ (e - j)) := by
    rw [fg, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y => fa x * hmuId y),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Function.Embedding.coeFn_mk]
    rw [Nat.pow_div hje hp.pos]
  have hsucc (k : ℕ) : fg (p ^ (k + 1)) = (a (p ^ (k + 1)) : ℤ) - (p : ℤ) * (a (p ^ k) : ℤ) := by
    have h2 := hformula (k + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2
    have htail : ∑ j ∈ Finset.range k, fa (p ^ j) * hmuId (p ^ (k + 1 - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hge2 : 2 ≤ k + 1 - j := by omega
      have hmu0 : μ (p ^ (k + 1 - j)) = 0 := by
        rw [moebius_apply_prime_pow hp (by omega)]
        simp [show k + 1 - j ≠ 1 by omega]
      simp [hmuId, hmu0]
    rw [htail, zero_add, Nat.sub_self, show k + 1 - k = 1 by omega, pow_zero, pow_one] at h2
    have hk10 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hk0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [fa, coe_mk, hk10, hk0, ↓reduceIte, hmuId, moebius_apply_one,
      moebius_apply_prime hp] at h2
    rw [h2]
    ring
  refine ⟨fg_isMultiplicative.map_one, ?_, hsucc⟩
  have h0 := hsucc 0
  have hap1 : a p = p := by simpa using a_prime_pow hp 1
  simp only [zero_add, pow_zero, pow_one, a_one, hap1] at h0
  omega

private noncomputable def gTerm (d : ℕ) : ℝ := (fg d : ℝ) / (d : ℝ) ^ 2

private lemma gTerm_zero : gTerm 0 = 0 := by simp [gTerm]

private lemma gTerm_one : gTerm 1 = 1 := by simp [gTerm, fg_isMultiplicative.map_one]

private lemma gTerm_mul_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    gTerm (m * n) = gTerm m * gTerm n := by
  simp only [gTerm, fg_isMultiplicative.map_mul_of_coprime hmn, Int.cast_mul, Nat.cast_mul]
  ring

private noncomputable def S (p : ℕ) : ℝ :=
  (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ p

private noncomputable def E (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) * S p

private noncomputable def R (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / ((p : ℝ) + 1)) * (S p) ^ 2

private lemma sum_range_choose_add (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (m + k) k = Nat.choose (m + 1 + n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega]
    rw [show m + (n + 1) = m + 1 + n by omega]
    exact Nat.choose_succ_succ (m + 1 + n) n

private lemma hasSum_choose_add_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    HasSum (fun e : ℕ => (Nat.choose (m + e) e : ℝ) * x ^ e) ((1 - x)⁻¹ ^ (m + 1)) := by
  induction m with
  | zero =>
    simpa [pow_one] using hasSum_geometric_of_lt_one hx0 hx1
  | succ m ih =>
    have hg : HasSum (fun e : ℕ => x ^ e) ((1 - x)⁻¹) := hasSum_geometric_of_lt_one hx0 hx1
    have hfn : ∀ e, ‖(Nat.choose (m + e) e : ℝ) * x ^ e‖ = (Nat.choose (m + e) e : ℝ) * x ^ e :=
      fun e => Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
    have hgn : ∀ e, ‖x ^ e‖ = x ^ e := fun e => Real.norm_of_nonneg (pow_nonneg hx0 _)
    have hf_norm : Summable (fun e : ℕ => ‖(Nat.choose (m + e) e : ℝ) * x ^ e‖) := by
      simp_rw [hfn]; exact ih.summable
    have hg_norm : Summable (fun e : ℕ => ‖x ^ e‖) := by
      simp_rw [hgn]; exact hg.summable
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun n => ?_
    have hcalc : ∑ k ∈ Finset.range (n + 1), (Nat.choose (m + k) k : ℝ) * x ^ k * x ^ (n - k) =
        (Nat.choose (m + 1 + n) n : ℝ) * x ^ n := by
      calc ∑ k ∈ Finset.range (n + 1), (Nat.choose (m + k) k : ℝ) * x ^ k * x ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), (Nat.choose (m + k) k : ℝ) * x ^ n := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
        _ = (∑ k ∈ Finset.range (n + 1), (Nat.choose (m + k) k : ℝ)) * x ^ n := by
            rw [← Finset.sum_mul]
        _ = (Nat.choose (m + 1 + n) n : ℝ) * x ^ n := by
            norm_cast
            rw [sum_range_choose_add]
    exact hcalc.symm

private lemma hasSum_a_prime_pow_div {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => (a (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)) (S p) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  have hx1 : ((p : ℝ) ^ 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  have hs := hasSum_choose_add_mul_pow hx0 hx1 (p - 1)
  rw [Nat.sub_add_cancel hp.one_le] at hs
  refine hs.congr_fun fun e => ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hidx : p - 1 + e = p + e - 1 := by omega
  rw [a_prime_pow hp e, hidx, div_eq_mul_inv, inv_pow, ← pow_mul]

private lemma tsum_gTerm_prime_pow {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, gTerm (p ^ e) = E p := by
  have ht := hasSum_a_prime_pow_div hp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let t : ℕ → ℝ := fun e => (a (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)
  let t2 : ℕ → ℝ := fun e => if e = 0 then 0 else (p : ℝ)⁻¹ * t (e - 1)
  have ht2_shift : HasSum (fun e : ℕ => t2 (e + 1)) ((p : ℝ)⁻¹ * S p) := by
    simpa [t2] using ht.mul_left ((p : ℝ)⁻¹)
  have ht2_zero : (p : ℝ)⁻¹ * S p + ∑ i ∈ Finset.range 1, t2 i = (p : ℝ)⁻¹ * S p := by
    simp [t2]
  have ht2 : HasSum t2 ((p : ℝ)⁻¹ * S p) := by
    rw [← ht2_zero]
    exact (hasSum_nat_add_iff 1).mp ht2_shift
  have hsub := ht.sub ht2
  have hcongr : ∀ e : ℕ, t e - t2 e = gTerm (p ^ e) := by
    intro e
    cases e with
    | zero =>
      simp [t, t2, gTerm, a_one, fg_isMultiplicative.map_one]
    | succ k =>
      have hfg := (fg_prime_pow hp).2.2 k
      simp only [t, t2, gTerm, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_pow, hfg, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
      rw [show (p : ℝ) ^ (2 * (k + 1)) = (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * k) by ring,
        show ((p : ℝ) ^ (k + 1)) ^ 2 = (p : ℝ) ^ (2 * (k + 1)) by ring]
      field_simp [hp_pos.ne']
      ring
  have heq : S p - (p : ℝ)⁻¹ * S p = E p := by unfold E; ring
  rw [heq] at hsub
  exact (hsub.congr_fun fun e => (hcongr e).symm).tsum_eq

private lemma S_le_upper_elementary {p : ℕ} (hp : p.Prime) :
    S p ≤ 1 + (p : ℝ)⁻¹ + 6 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden_pos : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hden2_pos : 0 < (p : ℝ) ^ 2 - (p : ℝ) - 1 := by nlinarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hbase_pos : 0 ≤ (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ := by
    have hx1 : ((p : ℝ) ^ 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; nlinarith
    exact inv_nonneg.mpr (by linarith)
  have hbase : (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ≤ Real.exp (1 / ((p : ℝ) ^ 2 - 1)) := by
    have heq : (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ = 1 + 1 / ((p : ℝ) ^ 2 - 1) := by
      field_simp [hp_pos.ne', hden_pos.ne']
      ring
    rw [heq, add_comm 1 _]
    exact Real.add_one_le_exp (1 / ((p : ℝ) ^ 2 - 1))
  have hS_exp : S p ≤ Real.exp ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) := by
    calc S p = (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ p := rfl
      _ ≤ (Real.exp (1 / ((p : ℝ) ^ 2 - 1))) ^ p := pow_le_pow_left₀ hbase_pos hbase p
      _ = Real.exp ((p : ℝ) * (1 / ((p : ℝ) ^ 2 - 1))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) := by ring_nf
  have hy_lt1 : (p : ℝ) / ((p : ℝ) ^ 2 - 1) < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  have hexp_inv : Real.exp ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) ≤
      (1 - (p : ℝ) / ((p : ℝ) ^ 2 - 1))⁻¹ := by
    have h1 := Real.add_one_le_exp (-((p : ℝ) / ((p : ℝ) ^ 2 - 1)))
    have hpos_lhs : 0 < 1 - (p : ℝ) / ((p : ℝ) ^ 2 - 1) := sub_pos.mpr hy_lt1
    have hinv := inv_le_inv₀ (by linarith) hpos_lhs |>.mpr (by linarith)
    rw [← Real.exp_neg, neg_neg] at hinv
    exact hinv
  have hinv_le : (1 - (p : ℝ) / ((p : ℝ) ^ 2 - 1))⁻¹ ≤ 1 + (p : ℝ)⁻¹ + 6 / (p : ℝ) ^ 2 := by
    have heq : (1 - (p : ℝ) / ((p : ℝ) ^ 2 - 1))⁻¹ = ((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 - p - 1) := by
      field_simp [hden_pos.ne', hden2_pos.ne']; ring
    rw [heq, div_le_iff₀ hden2_pos]
    have hquad : 0 ≤ ((p : ℝ) - 2) * (5 * (p : ℝ) + 3) := by positivity
    rw [show 1 + (p : ℝ)⁻¹ + 6 / (p : ℝ) ^ 2 = ((p : ℝ) ^ 2 + (p : ℝ) + 6) / (p : ℝ) ^ 2 by
      field_simp [hp_pos.ne']]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hp_pos)]
    nlinarith
  exact hS_exp.trans (hexp_inv.trans hinv_le)

private lemma summable_and_norm_gTerm_prime_pow_tsum_le {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖gTerm (p ^ e)‖) ∧
      ∑' e : ℕ, ‖gTerm (p ^ e)‖ ≤ 1 + 10 / (p : ℝ) ^ 2 := by
  have ht := hasSum_a_prime_pow_div hp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let t : ℕ → ℝ := fun e => (a (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)
  let t2 : ℕ → ℝ := fun e => if e = 0 then 0 else (p : ℝ)⁻¹ * t (e - 1)
  have ht2_shift : HasSum (fun e : ℕ => t2 (e + 1)) ((p : ℝ)⁻¹ * S p) := by
    simpa [t2] using ht.mul_left ((p : ℝ)⁻¹)
  have ht2_zero : (p : ℝ)⁻¹ * S p + ∑ i ∈ Finset.range 1, t2 i = (p : ℝ)⁻¹ * S p := by
    simp [t2]
  have ht2 : HasSum t2 ((p : ℝ)⁻¹ * S p) := by
    rw [← ht2_zero]
    exact (hasSum_nat_add_iff 1).mp ht2_shift
  have hadd := ht.add ht2
  have hts : t 0 + t2 0 = 1 ∧ t 1 + t2 1 = 2 / (p : ℝ) := by
    have hap1 : a p = p := by simpa using a_prime_pow hp 1
    constructor
    · simp [t, t2, a_one]
    · simp only [t, t2, pow_one, pow_zero, a_one, hap1, Nat.cast_one, mul_one, mul_zero, div_one,
        Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
      field_simp [hp_pos.ne']
      ring
  let u : ℕ → ℝ := fun e => if e = 0 then 1 else if e = 1 then 0 else t e + t2 e
  have hadd_split : S p + (p : ℝ)⁻¹ * S p =
      (S p + (p : ℝ)⁻¹ * S p - 1 - 2 / (p : ℝ)) + ∑ i ∈ Finset.range 2, (t i + t2 i) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hts.1, hts.2]
    ring
  rw [hadd_split] at hadd
  have hu2_shift : HasSum (fun e : ℕ => u (e + 2)) (S p + (p : ℝ)⁻¹ * S p - 1 - 2 / (p : ℝ)) := by
    have hs := (hasSum_nat_add_iff 2).mpr hadd
    exact hs.congr_fun fun e => by simp [u, t]
  have hu_sum : HasSum u (S p + (p : ℝ)⁻¹ * S p - 2 / (p : ℝ)) := by
    have heq : (S p + (p : ℝ)⁻¹ * S p - 1 - 2 / (p : ℝ)) + ∑ i ∈ Finset.range 2, u i =
        S p + (p : ℝ)⁻¹ * S p - 2 / (p : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [u, ↓reduceIte, Nat.one_ne_zero]
      ring
    rw [← heq]
    exact (hasSum_nat_add_iff 2).mp hu2_shift
  have hle_u : ∀ e : ℕ, ‖gTerm (p ^ e)‖ ≤ u e := by
    intro e
    rcases e with _ | _ | k
    · simp [u, gTerm_one]
    · simp [u, gTerm, (fg_prime_pow hp).2.1]
    · have hfg := (fg_prime_pow hp).2.2 (k + 1)
      have hge : gTerm (p ^ (k + 2)) = t (k + 2) - t2 (k + 2) := by
        have hsub_idx : k + 2 - 1 = k + 1 := by omega
        simp only [t, t2, gTerm, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          hsub_idx, Nat.cast_pow, hfg, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
        rw [show (p : ℝ) ^ (2 * (k + 2)) = (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * (k + 1)) by ring,
          show ((p : ℝ) ^ (k + 2)) ^ 2 = (p : ℝ) ^ (2 * (k + 2)) by ring]
        field_simp [hp_pos.ne']
        ring
      have ht_nn : 0 ≤ t (k + 2) := div_nonneg (Nat.cast_nonneg _) (by positivity)
      have ht2_nn : 0 ≤ t2 (k + 2) := by
        simp only [t2, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        exact mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (by positivity))
      rw [hge, Real.norm_eq_abs, show u (k + 2) = t (k + 2) + t2 (k + 2) by simp [u]]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ht_nn, abs_of_nonneg ht2_nn])
  have hsumm : Summable (fun e : ℕ => ‖gTerm (p ^ e)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_u hu_sum.summable
  have hle_tsum : ∑' e : ℕ, ‖gTerm (p ^ e)‖ ≤ S p + (p : ℝ)⁻¹ * S p - 2 / (p : ℝ) := by
    calc ∑' e : ℕ, ‖gTerm (p ^ e)‖
        ≤ ∑' e : ℕ, u e := hsumm.tsum_le_tsum hle_u hu_sum.summable
      _ = S p + (p : ℝ)⁻¹ * S p - 2 / (p : ℝ) := hu_sum.tsum_eq
  have hS_le := S_le_upper_elementary hp
  have hbound : S p + (p : ℝ)⁻¹ * S p - 2 / (p : ℝ) ≤ 1 + 10 / (p : ℝ) ^ 2 := by
    have hmul : (p : ℝ)⁻¹ * S p ≤ (p : ℝ)⁻¹ * (1 + (p : ℝ)⁻¹ + 6 / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hS_le (by positivity)
    have hdiff : (p : ℝ)⁻¹ * (1 + (p : ℝ)⁻¹ + 6 / (p : ℝ) ^ 2) - (p : ℝ)⁻¹ =
        ((p : ℝ) + 6) / (p : ℝ) ^ 3 := by
      field_simp [hp_pos.ne']
      ring
    have hinv_eq : (p : ℝ)⁻¹ = 1 / (p : ℝ) := (one_div (p : ℝ)).symm
    have hq : ((p : ℝ) + 6) / (p : ℝ) ^ 3 ≤ 4 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hp_pos 3) (sq_pos_of_pos hp_pos)]
      nlinarith
    rw [hinv_eq] at hmul hdiff hS_le ⊢
    have htwo : 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) := by ring
    have h10 : (6 / (p : ℝ) ^ 2) + (4 / (p : ℝ) ^ 2) = 10 / (p : ℝ) ^ 2 := by ring
    rw [htwo]
    linarith
  exact ⟨hsumm, hle_tsum.trans hbound⟩

private lemma summable_norm_gTerm : Summable (fun d : ℕ => ‖gTerm d‖) := by
  let f : ℕ → ℝ := fun d => ‖gTerm d‖
  have hf0 : f 0 = 0 := by simp [f, gTerm_zero]
  have hf1 : f 1 = 1 := by simp [f, gTerm_one]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp [f, gTerm_mul_coprime hmn]
  have hfp : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
    intro p hp
    have heq : (fun e : ℕ => ‖f (p ^ e)‖) = fun e : ℕ => ‖gTerm (p ^ e)‖ := by
      funext e; simp [f]
    rw [heq]
    exact (summable_and_norm_gTerm_prime_pow_tsum_le hp).1
  have hzeta : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine summable_of_sum_range_le (fun _ => norm_nonneg _)
    (c := Real.exp (10 * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2)) fun N => ?_
  have hsm := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hfmul hfp N
  have hrange_le : ∑ d ∈ Finset.range N, f d ≤ ∑' m : N.smoothNumbers, f m := by
    let emb : {d // d ∈ Finset.Ico 1 N} ↪ N.smoothNumbers :=
      ⟨fun d => ⟨d.1, Nat.mem_smoothNumbers_of_lt
        (Finset.mem_Ico.mp d.2).1 (Finset.mem_Ico.mp d.2).2⟩,
       fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) ∨ N = 0 := by
      by_cases hN : N = 0
      · exact Or.inr hN
      · left
        ext d
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
    rcases hsplit with hsp | rfl
    · rw [hsp, Finset.sum_insert (by simp), hf0, zero_add]
      have hs_eq : ∑ d ∈ Finset.Ico 1 N, f d =
          ∑ m ∈ (Finset.Ico 1 N).attach.map emb, f m.1 := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach (Finset.Ico 1 N) f).symm
      rw [hs_eq]
      exact hsm.2.summable.sum_le_tsum _ fun _ _ => norm_nonneg _
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact tsum_nonneg fun _ => norm_nonneg _
  have hprod_le : ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e) ≤
      Real.exp (10 * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) := by
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e)
        ≤ ∏ p ∈ N.primesBelow, Real.exp (10 / (p : ℝ) ^ 2) := by
          refine Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
            fun p hp => ?_
          have hpp := Nat.prime_of_mem_primesBelow hp
          have hb1 : ∑' e : ℕ, f (p ^ e) ≤ 1 + 10 / (p : ℝ) ^ 2 :=
            (summable_and_norm_gTerm_prime_pow_tsum_le hpp).2
          exact hb1.trans (by linarith [Real.add_one_le_exp (10 / (p : ℝ) ^ 2)])
      _ = Real.exp (∑ p ∈ N.primesBelow, 10 / (p : ℝ) ^ 2) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (10 * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]
          have hsum_eq : ∑ p ∈ N.primesBelow, 10 / (p : ℝ) ^ 2 =
              10 * ∑ p ∈ N.primesBelow, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
          rw [hsum_eq]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact hzeta.sum_le_tsum N.primesBelow fun _ _ => by positivity
  exact hrange_le.trans (hsm.2.tsum_eq.symm ▸ hprod_le)

private lemma sum_Icc_one_cast (M : ℕ) :
    (∑ q ∈ Finset.Icc 1 M, (q : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
    push_cast
    ring

private lemma sum_a_Icc (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (fg d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
  have hZ : (∑ k ∈ Finset.Icc 1 N, (a k : ℤ)) =
      ∑ d ∈ Finset.Icc 1 N, fg d * ∑ q ∈ Finset.Icc 1 (N / d), (q : ℤ) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, (a k : ℤ) =
        ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ k then fg d * ((k / d : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [a_eq_sum_fg hk1, Nat.sum_divisorsAntidiagonal (f := fun d q => fg d * (q : ℤ)),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun d _ => rfl
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hk0⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hk1
        have hdN : d ≤ N := (Nat.le_of_dvd hk1 hd).trans hkN
        exact ⟨⟨hd1, hdN⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun k hk => k / d) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hk1 : 1 ≤ k := hk.1.1
      have hkN : k ≤ N := hk.1.2
      have hdiv_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk1 hk.2) hd1
      exact ⟨hdiv_pos, Nat.div_le_div_right hkN⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro q hq
      simp only [Finset.mem_Icc] at hq
      refine ⟨d * q, ?_, Nat.mul_div_right q hd1⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
      refine ⟨Nat.mul_pos hd1 hq.1, ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd1).mp hq.2
    · intro k hk
      rfl
  have hR : (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (fg d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ) := by
    have hc := congrArg (Int.cast : ℤ → ℝ) hZ
    push_cast at hc
    exact hc
  rw [hR]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_Icc_one_cast]

private noncomputable def contrib (N d : ℕ) : ℝ :=
  if d ∈ Finset.Icc 1 N then
    gTerm d * ((d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2))
  else 0

private lemma contrib_tsum {N : ℕ} (hN : 1 ≤ N) :
    ∑' d : ℕ, contrib N d = (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2 := by
  have hsupp : ∀ d ∉ Finset.Icc 1 N, contrib N d = 0 := fun d hd => by simp [contrib, hd]
  rw [tsum_eq_sum hsupp, sum_a_Icc, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [contrib, hd, ↓reduceIte, gTerm]
  field_simp [hd_pos.ne', hN_pos.ne']

private lemma contrib_bound (N d : ℕ) : ‖contrib N d‖ ≤ ‖gTerm d‖ := by
  by_cases hd : d ∈ Finset.Icc 1 N
  · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hd1.trans hdN
    have hq_ge1 : (1 : ℝ) ≤ (N / d : ℕ) := by exact_mod_cast Nat.div_pos hdN hd1
    have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hq1_le : ((N / d : ℕ) : ℝ) + 1 ≤ 2 * ((N : ℝ) / d) := by linarith
    have hfac_nonneg : 0 ≤ (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) *
        (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2) := by positivity
    have hfac_le : (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) *
        (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1))
          ≤ (d : ℝ) ^ 2 * (((N : ℝ) / d) * (2 * ((N : ℝ) / d))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hq_le hq1_le (by positivity) (by positivity)) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 := by field_simp [hd_pos.ne']
    rw [contrib, if_pos hd, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfac_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) hfac_le
  · simp [contrib, hd]

private lemma tendsto_contrib (d : ℕ) :
    Tendsto (fun N => contrib N d) atTop (𝓝 ((1 / 2 : ℝ) * gTerm d)) := by
  by_cases hd : d = 0
  · subst hd
    simp [contrib, gTerm_zero]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hd_div_N : Tendsto (fun N : ℕ => (d : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdq : Tendsto (fun N : ℕ => (d : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hd_div_N)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        have hlt : (N : ℝ) < (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by
          exact_mod_cast Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero hd)
        rw [sub_le_iff_le_add, ← add_div, one_le_div hN_pos]
        linarith
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        have hle : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ N := by
          exact_mod_cast Nat.mul_div_le N d
        rw [div_le_one hN_pos]
        exact hle
    have hrat : Tendsto (fun N : ℕ =>
        (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have hid : (fun N : ℕ =>
          (d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2)) =
          (fun N : ℕ =>
            ((d : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ)) *
              ((d : ℝ) * ((N / d : ℕ) : ℝ) / (N : ℝ) + (d : ℝ) / (N : ℝ)) / 2) := by
        funext N
        by_cases hN : N = 0
        · subst hN; simp
        · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          field_simp [hN_pos.ne']
      rw [hid]
      simpa using ((hdq.mul (hdq.add hd_div_N)).div_const (2 : ℝ))
    have hmul : Tendsto (fun N : ℕ =>
        gTerm d * ((d : ℝ) ^ 2 * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) ^ 2)))
        atTop (𝓝 ((1 / 2 : ℝ) * gTerm d)) := by
      simpa [mul_comm] using (tendsto_const_nhds (x := gTerm d)).mul hrat
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N hN
    simp [contrib, Finset.mem_Icc, hd1, hN]

private lemma tendsto_a_sum_div_sq :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑' d : ℕ, gTerm d)) := by
  have htsum : Tendsto (fun N : ℕ => ∑' d : ℕ, contrib N d) atTop
      (𝓝 (∑' d : ℕ, (1 / 2 : ℝ) * gTerm d)) :=
    tendsto_tsum_of_dominated_convergence summable_norm_gTerm tendsto_contrib
      (Eventually.of_forall fun N => fun d => contrib_bound N d)
  rw [tsum_mul_left] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact contrib_tsum hN

private lemma tendsto_E_prod :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, E p) atTop (𝓝 (∑' d : ℕ, gTerm d)) := by
  have he := EulerProduct.eulerProduct gTerm_one (fun {m n} hmn => gTerm_mul_coprime hmn)
    summable_norm_gTerm gTerm_zero
  refine he.congr' (Eventually.of_forall fun n => ?_)
  refine Finset.prod_congr rfl fun p hp => ?_
  exact tsum_gTerm_prime_pow (Nat.prime_of_mem_primesBelow hp)

private lemma tendsto_zeta_two_inv :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, (1 - ((p : ℝ) ^ 2)⁻¹))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hz := riemannZeta_eulerProduct (s := (2 : ℂ)) (by norm_num)
  have hc : Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℂ) ^ 2)⁻¹))
      atTop (𝓝 (((Real.pi : ℂ) ^ 2 / 6)⁻¹)) := by
    rw [riemannZeta_two] at hz
    have hne : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
    have hi := hz.inv₀ hne
    convert hi using 1
    funext n
    simp [Complex.cpow_neg, Complex.cpow_ofNat, Finset.prod_inv_distrib]
  have hr : Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹))
      atTop (𝓝 ((Real.pi ^ 2 / 6)⁻¹)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hc
    convert h using 1
    · funext n
      have he : ((∏ p ∈ Nat.primesBelow n, (1 - ((p : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) =
          ∏ p ∈ Nat.primesBelow n, (1 - ((p : ℂ) ^ 2)⁻¹) := by simp
      rw [Function.comp_apply, ← he, Complex.ofReal_re]
    · congr 1
      have he : ((((Real.pi ^ 2 / 6)⁻¹ : ℝ)) : ℂ) = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ := by simp
      rw [← he, Complex.ofReal_re]
  convert hr using 2
  field_simp

private lemma E_sq_div_eq_R {p : ℕ} (hp : p.Prime) :
    (E p) ^ 2 / (1 - ((p : ℝ) ^ 2)⁻¹) = R p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold E R
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) + 1 ≠ 0 by linarith,
    show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]
  ring

private lemma tendsto_R_prod :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, R p)
      atTop (𝓝 ((∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2))) := by
  have hpi_pos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  have hdiv := (tendsto_E_prod.pow 2).div tendsto_zeta_two_inv hpi_pos.ne'
  refine hdiv.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact E_sq_div_eq_R (Nat.prime_of_mem_primesBelow hp)

private lemma nonneg_of_hasDerivAt {b : ℝ} (hb : 0 ≤ b) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Ioo 0 b, 0 ≤ f' t) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      exact hnonneg t ht
  intro x hx
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
  linarith [hmono h0 hx hx.1]

private lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + x ^ 2 := by
  have hxmem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
  have hf1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ => s + s ^ 2 + Real.log (1 - s))
        (1 + 2 * t + (-1) / (1 - t)) t := by
    intro t ht
    have hid := hasDerivAt_id' t
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t := by
      simpa using (hid.const_sub 1).log (by linarith [ht.2])
    exact (hid.fun_add hpow).fun_add hlog
  have h1 : 0 ≤ x + x ^ 2 + Real.log (1 - x) := by
    refine nonneg_of_hasDerivAt (by norm_num) (by simp) hf1 (fun t ht => ?_) x hxmem
    have hpos : 0 < 1 - t := by linarith [ht.2]
    rw [show (1 : ℝ) + 2 * t + (-1) / (1 - t) = t * (1 - 2 * t) / (1 - t) by
      field_simp [hpos.ne']; ring]
    exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) hpos.le
  have hf2 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ => -Real.log (1 - s) - s - s ^ 2 / 2)
        (-((-1) / (1 - t)) - 1 - t) t := by
    intro t ht
    have hid := hasDerivAt_id' t
    have hlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-((-1) / (1 - t))) t := by
      simpa using ((hid.const_sub 1).log (by linarith [ht.2])).fun_neg
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      simpa [show (2 : ℝ) * t / 2 = t by ring] using (hasDerivAt_pow 2 t).div_const 2
    exact (hlog.fun_sub hid).fun_sub hpow
  have h2 : 0 ≤ -Real.log (1 - x) - x - x ^ 2 / 2 := by
    refine nonneg_of_hasDerivAt (by norm_num) (by simp) hf2 (fun t ht => ?_) x hxmem
    have hpos : 0 < 1 - t := by linarith [ht.2]
    rw [show -((-1) / (1 - t)) - 1 - t = t ^ 2 / (1 - t) by field_simp [hpos.ne']; ring]
    exact div_nonneg (sq_nonneg t) hpos.le
  exact ⟨by linarith, by linarith⟩

private lemma log_one_sub_div_one_add_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -2 * t - t ^ 3 ≤ Real.log (1 - t) - Real.log (1 + t) ∧
      Real.log (1 - t) - Real.log (1 + t) ≤ -2 * t - 2 * t ^ 3 / 3 := by
  have htmem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, ht1⟩
  have hf3 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ => -2 * s - 2 * s ^ 3 / 3 - (Real.log (1 - s) - Real.log (1 + s)))
        (-2 - 2 * u ^ 2 - ((-1) / (1 - u) - 1 / (1 + u))) u := by
    intro u hu
    have hid := hasDerivAt_id' u
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) u := by simpa using hid.const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => 2 * s ^ 3 / 3) (2 * u ^ 2) u := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
      simpa [show (2 : ℝ) * (3 * u ^ 2) / 3 = 2 * u ^ 2 by ring] using (hp.const_mul 2).div_const 3
    have hl1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - u)) u := by
      simpa using (hid.const_sub 1).log (by linarith [hu.2])
    have hl2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + u)) u := by
      simpa using (hid.const_add 1).log (by linarith [hu.1])
    exact (h1.fun_sub h2).fun_sub (hl1.fun_sub hl2)
  have h3 : 0 ≤ -2 * t - 2 * t ^ 3 / 3 - (Real.log (1 - t) - Real.log (1 + t)) := by
    refine nonneg_of_hasDerivAt (by norm_num) (by simp) hf3 (fun u hu => ?_) t htmem
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    rw [show -2 - 2 * u ^ 2 - ((-1) / (1 - u) - 1 / (1 + u)) =
        2 * u ^ 4 / ((1 - u) * (1 + u)) by field_simp [hu1.ne', hu2.ne']; ring]
    exact div_nonneg (by positivity) (mul_pos hu1 hu2).le
  have hf4 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ => Real.log (1 - s) - Real.log (1 + s) + 2 * s + s ^ 3)
        ((-1) / (1 - u) - 1 / (1 + u) + 2 + 3 * u ^ 2) u := by
    intro u hu
    have hid := hasDerivAt_id' u
    have hl1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - u)) u := by
      simpa using (hid.const_sub 1).log (by linarith [hu.2])
    have hl2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + u)) u := by
      simpa using (hid.const_add 1).log (by linarith [hu.1])
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by simpa using hid.const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    exact ((hl1.fun_sub hl2).fun_add h1).fun_add h2
  have h4 : 0 ≤ Real.log (1 - t) - Real.log (1 + t) + 2 * t + t ^ 3 := by
    refine nonneg_of_hasDerivAt (by norm_num) (by simp) hf4 (fun u hu => ?_) t htmem
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    have hu3 : 0 ≤ 1 - 3 * u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [show (-1) / (1 - u) - 1 / (1 + u) + 2 + 3 * u ^ 2 =
        u ^ 2 * (1 - 3 * u ^ 2) / ((1 - u) * (1 + u)) by field_simp [hu1.ne', hu2.ne']; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg u) hu3) (mul_pos hu1 hu2).le
  exact ⟨by linarith, by linarith⟩

private lemma R_pos {p : ℕ} (hp : p.Prime) : 0 < R p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : 0 < (p : ℝ) - 1 := by linarith
  have hadd : 0 < (p : ℝ) + 1 := by linarith
  have hS : 0 < S p := by
    unfold S
    refine pow_pos (inv_pos.mpr (sub_pos.mpr ?_)) p
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  unfold R
  exact mul_pos (div_pos hsub hadd) (sq_pos_of_pos hS)

private lemma R_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ R p := (R_pos hp).le

private lemma R_bounds {p : ℕ} (hp : p.Prime) :
    1 ≤ R p ∧ R p ≤ Real.exp (4 / (3 * (p : ℝ) ^ 3)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  let u : ℝ := (p : ℝ)⁻¹
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hu2_0 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu2_1 : u ^ 2 ≤ 1 / 2 := by nlinarith
  have hl1 := log_one_sub_bounds hu2_0 hu2_1
  have hl2 := log_one_sub_div_one_add_bounds hu0 hu1
  have hR_pos := R_pos hp
  have hu1_pos : 0 < 1 - u := by linarith
  have hu1p_pos : 0 < 1 + u := by linarith
  have hu2_pos : 0 < 1 - u ^ 2 := by linarith
  have hlogR : Real.log (R p) =
      (Real.log (1 - u) - Real.log (1 + u)) + 2 * (p : ℝ) * (-Real.log (1 - u ^ 2)) := by
    have hfrac : ((p : ℝ) - 1) / ((p : ℝ) + 1) = (1 - u) / (1 + u) := by
      simp only [u]; field_simp [hp_pos.ne']
    have hS_pos : 0 < 1 - u ^ 2 := hu2_pos
    have hS_eq : S p = (1 - u ^ 2)⁻¹ ^ p := by
      simp only [S, u, inv_pow]
    unfold R
    rw [Real.log_mul (div_pos (by linarith) (by linarith)).ne' (pow_ne_zero 2 (by
      rw [hS_eq]; exact (pow_pos (inv_pos.mpr hS_pos) p).ne'))]
    rw [hfrac, Real.log_div hu1_pos.ne' hu1p_pos.ne', hS_eq, Real.log_pow, Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have hpu2 : (p : ℝ) * u ^ 2 = u := by
    simp only [u]; field_simp [hp_pos.ne']
  have hpu4 : (p : ℝ) * u ^ 4 = u ^ 3 := by
    calc (p : ℝ) * u ^ 4 = ((p : ℝ) * u ^ 2) * u ^ 2 := by ring
      _ = u * u ^ 2 := by rw [hpu2]
      _ = u ^ 3 := by ring
  have hlog_ge0 : 0 ≤ Real.log (R p) := by
    rw [hlogR]
    nlinarith [hl1.1, hl2.1]
  have hlog_le : Real.log (R p) ≤ 4 / (3 * (p : ℝ) ^ 3) := by
    rw [hlogR]
    have hu3_eq : u ^ 3 = 1 / (p : ℝ) ^ 3 := by simp [u, one_div, inv_pow]
    have h43 : 4 / (3 * (p : ℝ) ^ 3) = 4 / 3 * u ^ 3 := by rw [hu3_eq]; ring
    have h2p : 2 * (p : ℝ) * (-Real.log (1 - u ^ 2)) ≤ 2 * u + 2 * u ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hl1.2 (by positivity : 0 ≤ 2 * (p : ℝ))
      nlinarith [hpu2, hpu4]
    linarith [hl2.2, h2p, h43]
  constructor
  · calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (R p)) := Real.exp_le_exp.mpr hlog_ge0
      _ = R p := Real.exp_log hR_pos
  · calc R p = Real.exp (Real.log (R p)) := (Real.exp_log hR_pos).symm
      _ ≤ Real.exp (4 / (3 * (p : ℝ) ^ 3)) := Real.exp_le_exp.mpr hlog_le

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (f i - f (i + 1)) = f m - f n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp
  | succ n ih =>
    by_cases hm : m ≤ n
    · rw [Finset.sum_Ico_succ_top hm, ih hm]
      ring
    · have heq : m = n + 1 := by omega
      subst heq; simp

private lemma sum_primesBelow_filter_four_div_three_cube_le (n : ℕ) :
    ∑ p ∈ n.primesBelow.filter (350 ≤ ·), 4 / (3 * (p : ℝ) ^ 3) ≤ 2 / (3 * (349 : ℝ) ^ 2) := by
  by_cases hn : n ≤ 350
  · have hmt : n.primesBelow.filter (350 ≤ ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
      omega
    rw [hmt, Finset.sum_empty]
    positivity
  · have hsub : n.primesBelow.filter (350 ≤ ·) ⊆ Finset.Ico 350 n := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
      simp only [Finset.mem_Ico]
      exact ⟨hp.2, hp.1.1⟩
    have hle1 : ∑ p ∈ n.primesBelow.filter (350 ≤ ·), 4 / (3 * (p : ℝ) ^ 3) ≤
        ∑ k ∈ Finset.Ico 350 n, 4 / (3 * (k : ℝ) ^ 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg k) 3))
    have hle2 : ∑ k ∈ Finset.Ico 350 n, 2 / (k : ℝ) ^ 3 ≤ 1 / (349 : ℝ) ^ 2 := by
      have hterm : ∑ k ∈ Finset.Ico 350 n, 2 / (k : ℝ) ^ 3 ≤
          ∑ k ∈ Finset.Ico 350 n, (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk350 : 350 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkr : (350 : ℝ) ≤ k := by exact_mod_cast hk350
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
        have hden1 : (0 : ℝ) < ((k : ℝ) - 1) ^ 2 := sq_pos_of_pos hk1_pos
        have hden2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
        have hden3 : (0 : ℝ) < (k : ℝ) ^ 3 := pow_pos hk_pos 3
        rw [div_sub_div _ _ hden1.ne' hden2.ne', div_le_div_iff₀ hden3 (mul_pos hden1 hden2)]
        nlinarith
      have htele : ∑ k ∈ Finset.Ico 350 n, (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) =
          1 / (349 : ℝ) ^ 2 - 1 / ((n : ℝ) - 1) ^ 2 := by
        have hsub_eq : ∑ k ∈ Finset.Ico 350 n, (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) =
            ∑ k ∈ Finset.Ico 350 n, (1 / (((k : ℕ) : ℝ) - 1) ^ 2 - 1 / (((k + 1 : ℕ) : ℝ) - 1) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; ring_nf
        rw [hsub_eq, sum_Ico_sub_succ (fun k : ℕ => 1 / ((k : ℝ) - 1) ^ 2) (by omega : 350 ≤ n)]
        norm_num
      have hpos_end : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
      linarith
    have hmul : ∑ k ∈ Finset.Ico 350 n, 4 / (3 * (k : ℝ) ^ 3) =
        (2 / 3 : ℝ) * ∑ k ∈ Finset.Ico 350 n, 2 / (k : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith [hle1, hmul, hle2]

private lemma tail_bounds_ratio :
    ∏ p ∈ Nat.primesBelow 350, R p ≤ (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) ∧
      (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) ≤
        (∏ p ∈ Nat.primesBelow 350, R p) * ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) := by
  have hlo : ∀ᶠ n : ℕ in atTop,
      ∏ p ∈ Nat.primesBelow 350, R p ≤ ∏ p ∈ n.primesBelow, R p := by
    filter_upwards [eventually_ge_atTop 350] with n hn
    have hsub : Nat.primesBelow 350 = n.primesBelow.filter (fun p => ¬ 350 ≤ p) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · intro ⟨hp1, hp2⟩
        exact ⟨⟨hp1.trans_le hn, hp2⟩, by omega⟩
      · rintro ⟨⟨_, hp2⟩, hp3⟩
        exact ⟨by omega, hp2⟩
    have hsplit : ∏ p ∈ n.primesBelow, R p =
        (∏ p ∈ n.primesBelow.filter (350 ≤ ·), R p) * (∏ p ∈ Nat.primesBelow 350, R p) := by
      rw [hsub, Finset.prod_filter_mul_prod_filter_not]
    have htail_ge : 1 ≤ ∏ p ∈ n.primesBelow.filter (350 ≤ ·), R p :=
      Finset.prod_induction _ (fun x => 1 ≤ x)
        (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun p hp => (R_bounds (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).1
    have hhead_nonneg : 0 ≤ ∏ p ∈ Nat.primesBelow 350, R p :=
      Finset.prod_nonneg fun p hp => R_nonneg (Nat.prime_of_mem_primesBelow hp)
    rw [hsplit]
    exact le_mul_of_one_le_left hhead_nonneg htail_ge
  have hhi : ∀ᶠ n : ℕ in atTop,
      ∏ p ∈ n.primesBelow, R p ≤
        (∏ p ∈ Nat.primesBelow 350, R p) * ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) := by
    filter_upwards [eventually_ge_atTop 350] with n hn
    have hsub : Nat.primesBelow 350 = n.primesBelow.filter (fun p => ¬ 350 ≤ p) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · intro ⟨hp1, hp2⟩
        exact ⟨⟨hp1.trans_le hn, hp2⟩, by omega⟩
      · rintro ⟨⟨_, hp2⟩, hp3⟩
        exact ⟨by omega, hp2⟩
    have hsplit : ∏ p ∈ n.primesBelow, R p =
        (∏ p ∈ n.primesBelow.filter (350 ≤ ·), R p) * (∏ p ∈ Nat.primesBelow 350, R p) := by
      rw [hsub, Finset.prod_filter_mul_prod_filter_not]
    have htail_le : ∏ p ∈ n.primesBelow.filter (350 ≤ ·), R p ≤
        (3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2) := by
      have hexp1 : ∏ p ∈ n.primesBelow.filter (350 ≤ ·), R p ≤
          ∏ p ∈ n.primesBelow.filter (350 ≤ ·), Real.exp (4 / (3 * (p : ℝ) ^ 3)) := by
        refine Finset.prod_le_prod (fun p hp =>
          R_nonneg (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1))
          fun p hp => (R_bounds (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).2
      rw [← Real.exp_sum] at hexp1
      have hexp2 : Real.exp (∑ p ∈ n.primesBelow.filter (350 ≤ ·), 4 / (3 * (p : ℝ) ^ 3)) ≤
          Real.exp (2 / (3 * (349 : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (sum_primesBelow_filter_four_div_three_cube_le n)
      have hexp3 : Real.exp (2 / (3 * (349 : ℝ) ^ 2)) ≤
          (3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2) := by
        calc Real.exp (2 / (3 * (349 : ℝ) ^ 2))
            = (Real.exp (-(2 / (3 * (349 : ℝ) ^ 2))))⁻¹ := by rw [Real.exp_neg, inv_inv]
          _ ≤ (1 - 2 / (3 * (349 : ℝ) ^ 2))⁻¹ :=
              (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
                (by linarith [Real.add_one_le_exp (-(2 / (3 * (349 : ℝ) ^ 2)))])
          _ = (3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2) := by field_simp
      exact hexp1.trans (hexp2.trans hexp3)
    have hhead_nonneg : 0 ≤ ∏ p ∈ Nat.primesBelow 350, R p :=
      Finset.prod_nonneg fun p hp => R_nonneg (Nat.prime_of_mem_primesBelow hp)
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left htail_le hhead_nonneg
  exact ⟨ge_of_tendsto tendsto_R_prod hlo, le_of_tendsto tendsto_R_prod hhi⟩

private def sLoNum (p : ℕ) : ℕ :=
  if p < 17 then p ^ (2 * p)
  else p ^ 8 + p * p ^ 6 + (p * (p + 1) / 2) * p ^ 4 +
    (p * (p + 1) * (p + 2) / 6) * p ^ 2 + (p * (p + 1) * (p + 2) * (p + 3) / 24)

private def sLoDen (p : ℕ) : ℕ :=
  if p < 17 then (p * p - 1) ^ p
  else p ^ 8

private def sHiNum (p : ℕ) : ℕ :=
  if p < 17 then sLoNum p
  else 3 * sLoNum p + p ^ 3

private def sHiDen (p : ℕ) : ℕ :=
  if p < 17 then sLoDen p
  else 3 * sLoDen p

private lemma sLo_eq_S_of_lt17 {p : ℕ} (hp : p.Prime) (hp17 : p < 17) :
    (sLoNum p : ℝ) / (sLoDen p : ℝ) = S p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have h1p : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
  have hsub : ((p * p - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1p, Nat.cast_mul, Nat.cast_one]
    ring
  simp only [sLoNum, sLoDen, hp17, ↓reduceIte, Nat.cast_pow, hsub, S]
  rw [pow_mul, ← div_pow]
  congr 1
  field_simp [hp_pos.ne', hden_pos.ne']

private lemma sLo_eq_sum_of_ge17 {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    (sLoNum p : ℝ) / (sLoDen p : ℝ) =
      ∑ e ∈ Finset.range 5, (a (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnot : ¬ (p < 17) := by omega
  have ha0 : a (p ^ 0) = 1 := by simp [a_one]
  have ha1 : a (p ^ 1) = p := by simpa using a_prime_pow hp 1
  have ha2 : a (p ^ 2) = p * (p + 1) / 2 := by
    rw [a_prime_pow hp 2, show p + 2 - 1 = p + 1 by omega, Nat.choose_two_right,
      show p + 1 - 1 = p by omega, mul_comm]
  have ha3 : a (p ^ 3) = p * (p + 1) * (p + 2) / 6 := by
    rw [a_prime_pow hp 3, show p + 3 - 1 = p + 2 by omega]
    have h := Nat.descFactorial_eq_factorial_mul_choose (p + 2) 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, mul_one, show p + 2 - 2 = p by omega,
      show p + 2 - 1 = p + 1 by omega, show p + 2 - 0 = p + 2 by omega,
      show Nat.factorial 3 = 6 by decide] at h
    have heq : 6 * Nat.choose (p + 2) 3 = p * (p + 1) * (p + 2) := by linarith
    rw [← heq, Nat.mul_div_right _ (by decide)]
  have ha4 : a (p ^ 4) = p * (p + 1) * (p + 2) * (p + 3) / 24 := by
    rw [a_prime_pow hp 4, show p + 4 - 1 = p + 3 by omega]
    have h := Nat.descFactorial_eq_factorial_mul_choose (p + 3) 4
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      show p + 3 - 3 = p by omega, show p + 3 - 2 = p + 1 by omega,
      show p + 3 - 1 = p + 2 by omega, show p + 3 - 0 = p + 3 by omega,
      show Nat.factorial 4 = 24 by decide] at h
    have heq : 24 * Nat.choose (p + 3) 4 = p * (p + 1) * (p + 2) * (p + 3) := by linarith
    rw [← heq, Nat.mul_div_right _ (by decide)]
  have hnum : sLoNum p = a (p ^ 0) * p ^ 8 + a (p ^ 1) * p ^ 6 +
      a (p ^ 2) * p ^ 4 + a (p ^ 3) * p ^ 2 + a (p ^ 4) := by
    simp only [sLoNum, hnot, ↓reduceIte, ha0, ha1, ha2, ha3, ha4, one_mul]
  rw [hnum, show sLoDen p = p ^ 8 by simp [sLoDen, hnot]]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  push_cast
  field_simp [hp_pos.ne']

private lemma sLo_le_S {p : ℕ} (hp : p.Prime) :
    (sLoNum p : ℝ) / (sLoDen p : ℝ) ≤ S p := by
  by_cases hp17 : p < 17
  · exact (sLo_eq_S_of_lt17 hp hp17).le
  · have hp_ge : 17 ≤ p := by omega
    rw [sLo_eq_sum_of_ge17 hp hp_ge]
    have ht := hasSum_a_prime_pow_div hp
    exact sum_le_hasSum (Finset.range 5) (fun _ _ => by positivity) ht

private lemma S_le_sHi {p : ℕ} (hp : p.Prime) :
    S p ≤ (sHiNum p : ℝ) / (sHiDen p : ℝ) := by
  by_cases hp17 : p < 17
  · simp only [sHiNum, sHiDen, hp17, ↓reduceIte]
    exact (sLo_eq_S_of_lt17 hp hp17).ge
  · have hp_ge : 17 ≤ p := by omega
    have hnot : ¬ (p < 17) := by omega
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp_r : (17 : ℝ) ≤ p := by exact_mod_cast hp_ge
    let t : ℕ → ℝ := fun e => (a (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e)
    have ht := hasSum_a_prime_pow_div hp
    have hsplit : ∑ e ∈ Finset.range 5, (a (p ^ e) : ℝ) / (p : ℝ) ^ (2 * e) +
        ∑' k : ℕ, t (k + 5) = S p := by
      have h := ht.summable.sum_add_tsum_nat_add 5
      rwa [ht.tsum_eq] at h
    have hratio : ∀ k : ℕ, t (k + 6) ≤ (1 / 2 : ℝ) * t (k + 5) := by
      intro k
      have hdesc : (p + k + 5).descFactorial (k + 6) =
          (p + k + 5) * (p + k + 4).descFactorial (k + 5) := by
        rw [Nat.succ_descFactorial_succ]
      have hch_nat : (k + 6) * Nat.choose (p + k + 5) (k + 6) =
          (p + k + 5) * Nat.choose (p + k + 4) (k + 5) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (p + k + 5) (k + 6)
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (p + k + 4) (k + 5)
        rw [hdesc, h2, Nat.factorial_succ (k + 5)] at h1
        have hfact_pos : 0 < Nat.factorial (k + 5) := Nat.factorial_pos _
        have hmul : Nat.factorial (k + 5) * ((k + 6) * Nat.choose (p + k + 5) (k + 6)) =
            Nat.factorial (k + 5) * ((p + k + 5) * Nat.choose (p + k + 4) (k + 5)) := by
          calc Nat.factorial (k + 5) * ((k + 6) * Nat.choose (p + k + 5) (k + 6))
              = (k + 6) * Nat.factorial (k + 5) * Nat.choose (p + k + 5) (k + 6) := by ring
            _ = (p + k + 5) * (Nat.factorial (k + 5) * Nat.choose (p + k + 4) (k + 5)) := h1.symm
            _ = Nat.factorial (k + 5) * ((p + k + 5) * Nat.choose (p + k + 4) (k + 5)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hfact_pos hmul
      have hch_real : ((k : ℝ) + 6) * (Nat.choose (p + k + 5) (k + 6) : ℝ) =
          ((p : ℝ) + (k : ℝ) + 5) * (Nat.choose (p + k + 4) (k + 5) : ℝ) := by
        exact_mod_cast hch_nat
      have ht6 : t (k + 6) = (Nat.choose (p + k + 5) (k + 6) : ℝ) / (p : ℝ) ^ (2 * (k + 6)) := by
        simp only [t, a_prime_pow hp]
        rw [show p + (k + 6) - 1 = p + k + 5 by omega]
      have ht5 : t (k + 5) = (Nat.choose (p + k + 4) (k + 5) : ℝ) / (p : ℝ) ^ (2 * (k + 5)) := by
        simp only [t, a_prime_pow hp]
        rw [show p + (k + 5) - 1 = p + k + 4 by omega]
      rw [ht6, ht5, div_le_iff₀ (by positivity)]
      have heq_t6 : (Nat.choose (p + k + 5) (k + 6) : ℝ) =
          ((p : ℝ) + (k : ℝ) + 5) / ((k : ℝ) + 6) * (Nat.choose (p + k + 4) (k + 5) : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
        linarith [hch_real]
      rw [heq_t6, show (p : ℝ) ^ (2 * (k + 6)) = (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * (k + 5)) by ring]
      have hstep_ineq : 2 * ((p : ℝ) + (k : ℝ) + 5) ≤ ((k : ℝ) + 6) * (p : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h1 : 2 * (p : ℝ) + 10 ≤ 6 * (p : ℝ) ^ 2 := by nlinarith [hp_r]
        have h2 : 2 * (k : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ 2 := by nlinarith [hp_r, hk0]
        linarith
      calc ((p : ℝ) + (k : ℝ) + 5) / ((k : ℝ) + 6) * (Nat.choose (p + k + 4) (k + 5) : ℝ)
          ≤ ((1 / 2 : ℝ) * (p : ℝ) ^ 2) * (Nat.choose (p + k + 4) (k + 5) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [div_le_iff₀ (by positivity)]
            linarith
        _ = (1 / 2 : ℝ) * ((Nat.choose (p + k + 4) (k + 5) : ℝ) / (p : ℝ) ^ (2 * (k + 5))) *
              ((p : ℝ) ^ 2 * (p : ℝ) ^ (2 * (k + 5))) := by
            field_simp [hp_pos.ne']
    have hgeom : ∀ k : ℕ, t (k + 5) ≤ (1 / 2 : ℝ) ^ k * t 5 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc t (k + 1 + 5) = t (k + 6) := by rfl
          _ ≤ (1 / 2 : ℝ) * t (k + 5) := hratio k
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * t 5) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 1) * t 5 := by rw [pow_succ']; ring
    have ht_shift_sum : Summable (fun k : ℕ => t (k + 5)) :=
      (summable_nat_add_iff 5).mpr ht.summable
    have hg_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * t 5) :=
      (summable_geometric_two).mul_right (t 5)
    have htail_le_2t5 : ∑' k : ℕ, t (k + 5) ≤ 2 * t 5 := by
      calc ∑' k : ℕ, t (k + 5)
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * t 5 := ht_shift_sum.tsum_le_tsum hgeom hg_sum
        _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * t 5 := tsum_mul_right
        _ = 2 * t 5 := by rw [tsum_geometric_two]
    have ht5_le : t 5 ≤ 1 / (6 * (p : ℝ) ^ 5) := by
      have hdesc5 : 120 * Nat.choose (p + 4) 5 =
          p * (p + 1) * (p + 2) * (p + 3) * (p + 4) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (p + 4) 5
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
          show p + 4 - 4 = p by omega, show p + 4 - 3 = p + 1 by omega,
          show p + 4 - 2 = p + 2 by omega, show p + 4 - 1 = p + 3 by omega,
          show p + 4 - 0 = p + 4 by omega, show Nat.factorial 5 = 120 by decide] at h
        linarith
      have hprod_le : p * (p + 1) * (p + 2) * (p + 3) * (p + 4) ≤ 16 * p ^ 5 := by
        have h1 : p + 1 ≤ 2 * p := by omega
        have h2 : p + 2 ≤ 2 * p := by omega
        have h3 : p + 3 ≤ 2 * p := by omega
        have h4 : p + 4 ≤ 2 * p := by omega
        calc p * (p + 1) * (p + 2) * (p + 3) * (p + 4)
            ≤ p * (2 * p) * (2 * p) * (2 * p) * (2 * p) := by gcongr
          _ = 16 * p ^ 5 := by ring
      have hch5 : (Nat.choose (p + 4) 5 : ℝ) ≤ (1 / 6 : ℝ) * (p : ℝ) ^ 5 := by
        have h120 : 120 * Nat.choose (p + 4) 5 ≤ 16 * p ^ 5 := hdesc5.symm ▸ hprod_le
        have hr : (120 : ℝ) * (Nat.choose (p + 4) 5 : ℝ) ≤ 16 * (p : ℝ) ^ 5 := by exact_mod_cast h120
        linarith
      have ht5_eq : t 5 = (Nat.choose (p + 4) 5 : ℝ) / (p : ℝ) ^ 10 := by
        simp [t, a_prime_pow hp]
      rw [ht5_eq, div_le_div_iff₀ (pow_pos hp_pos 10) (by positivity)]
      calc (Nat.choose (p + 4) 5 : ℝ) * (6 * (p : ℝ) ^ 5)
          ≤ ((1 / 6 : ℝ) * (p : ℝ) ^ 5) * (6 * (p : ℝ) ^ 5) := by gcongr
        _ = 1 * (p : ℝ) ^ 10 := by ring
    have hsLo := sLo_eq_sum_of_ge17 hp hp_ge
    have hsHi_eq : (sHiNum p : ℝ) / (sHiDen p : ℝ) =
        (sLoNum p : ℝ) / (sLoDen p : ℝ) + 1 / (3 * (p : ℝ) ^ 5) := by
      simp only [sHiNum, sHiDen, hnot, ↓reduceIte, sLoDen, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hp_pos.ne']
    rw [hsHi_eq, hsLo, ← hsplit]
    have h2t5_bound : 2 * t 5 ≤ 1 / (3 * (p : ℝ) ^ 5) := by
      have hmul2 : 2 * t 5 ≤ 2 * (1 / (6 * (p : ℝ) ^ 5)) := by linarith
      have h63 : (2 : ℝ) * (1 / (6 * (p : ℝ) ^ 5)) = 1 / (3 * (p : ℝ) ^ 5) := by ring
      linarith
    linarith

private def ps350 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349]

private def loVals : List ℕ :=
  [105349794238, 106787109374, 107081696046, 107187539510, 107214565445,
   107230910874, 107238204568, 107243426697, 107246368879, 107247835942,
   107249036868, 107249743026, 107250261963, 107250711790, 107251056244,
   107251296441, 107251470548, 107251628083, 107251746968, 107251846869,
   107251938781, 107252011300, 107252073831, 107252124548, 107252163722,
   107252198423, 107252231142, 107252260327, 107252287934, 107252312712,
   107252330165, 107252346068, 107252359972, 107252373284, 107252384091,
   107252394475, 107252403713, 107252411968, 107252419644, 107252426548,
   107252432781, 107252438810, 107252443940, 107252448913, 107252453589,
   107252458125, 107252461930, 107252465153, 107252468209, 107252471186,
   107252474012, 107252476630, 107252479184, 107252481444, 107252483550,
   107252485515, 107252487351, 107252489147, 107252490829, 107252492440,
   107252494017, 107252495438, 107252496673, 107252497861, 107252499026,
   107252500148, 107252501133, 107252502067, 107252502922, 107252503763]

private def hiVals : List ℕ :=
  [105349794239, 106787109376, 107081696049, 107187539514, 107214565450,
   107230910880, 107238252045, 107243501569, 107246454389, 107247924821,
   107249128167, 107249835330, 107250354871, 107250805175, 107251149935,
   107251390301, 107251564508, 107251722128, 107251841067, 107251941008,
   107252032955, 107252105498, 107252168048, 107252218778, 107252257961,
   107252292670, 107252325396, 107252354587, 107252382200, 107252406983,
   107252424440, 107252440346, 107252454252, 107252467566, 107252478375,
   107252488761, 107252498001, 107252506257, 107252513934, 107252520840,
   107252527074, 107252533104, 107252538236, 107252543210, 107252547887,
   107252552424, 107252556230, 107252559455, 107252562512, 107252565490,
   107252568317, 107252570936, 107252573491, 107252575752, 107252577859,
   107252579825, 107252581662, 107252583459, 107252585142, 107252586754,
   107252588332, 107252589754, 107252590990, 107252592179, 107252593345,
   107252594468, 107252595454, 107252596389, 107252597245, 107252598087]

private def stepLo (a : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p :: ps, l1 :: ls =>
    ((p + 1) * (sLoDen p) ^ 2 * l1 ≤ (p - 1) * (sLoNum p) ^ 2 * a) && stepLo l1 ps ls
  | _, _ => false

private def stepHi (a : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p :: ps, h1 :: hs =>
    ((p - 1) * (sHiNum p) ^ 2 * a ≤ (p + 1) * (sHiDen p) ^ 2 * h1) && stepHi h1 ps hs
  | _, _ => false

private def isSmallPrimeTest350 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 ||
    (1 < p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 &&
      p % 11 != 0 && p % 13 != 0 && p % 17 != 0)

private lemma prime_iff_smallTest350 {p : ℕ} (hp : p < 350) :
    p.Prime ↔ isSmallPrimeTest350 p = true := by
  have hdvd_small : ∀ m : ℕ, 2 ≤ m → m ≤ 18 →
      2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m ∨ 11 ∣ m ∨ 13 ∣ m ∨ 17 ∣ m := by
    intro m hm1 hm2
    interval_cases m <;> decide
  constructor
  · intro hpr
    by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17
    · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hp1 : 1 < p := hpr.one_lt
      have hnd (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : p % q ≠ 0 := by
        intro hmod
        have hdvd := Nat.dvd_of_mod_eq_zero hmod
        rcases hpr.eq_one_or_self_of_dvd q hdvd with h1 | hself
        · exact hq.ne_one h1
        · exact hne hself.symm
      have h2ne : p % 2 ≠ 0 := hnd 2 Nat.prime_two (by tauto)
      have h2 : p % 2 = 1 := by omega
      have h3 : p % 3 ≠ 0 := hnd 3 Nat.prime_three (by tauto)
      have h5 : p % 5 ≠ 0 := hnd 5 (by decide) (by tauto)
      have h7 : p % 7 ≠ 0 := hnd 7 (by decide) (by tauto)
      have h11 : p % 11 ≠ 0 := hnd 11 (by decide) (by tauto)
      have h13 : p % 13 ≠ 0 := hnd 13 (by decide) (by tauto)
      have h17 : p % 17 ≠ 0 := hnd 17 (by decide) (by tauto)
      simp [isSmallPrimeTest350, hp1, h2, h3, h5, h7, h11, h13, h17]
  · intro ht
    simp only [isSmallPrimeTest350, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at ht
    rcases ht with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
        ⟨⟨⟨⟨⟨⟨⟨hp1, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨hp1, fun m hm1 hm2 hdvd => ?_⟩
      have hsq : m ≤ 18 := by
        have hlt : Nat.sqrt p < 19 := Nat.sqrt_lt'.mpr (by omega)
        omega
      rcases hdvd_small m hm1 hsq with h | h | h | h | h | h | h
      · exact h2 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h3 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h5 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h7 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h11 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h13 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
      · exact h17 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))

private def checkBlock (k : ℕ) : Bool :=
  (List.range 10).all fun i =>
    let p := 10 * k + i
    (isSmallPrimeTest350 p) == decide (p ∈ ps350)

private lemma ps350_nodup : ps350.Nodup := by decide
private lemma ps350_blocks_ok : (List.range 35).all checkBlock = true := by decide
private lemma ps350_lt : ∀ p ∈ ps350, p < 350 := by decide
private lemma ps350_ge2 : ∀ p ∈ ps350, 2 ≤ p := by decide
private lemma stepLo_ok : stepLo 100000000000 ps350 loVals = true := by decide
private lemma stepHi_ok : stepHi 100000000000 ps350 hiVals = true := by decide

private lemma ps350_mem {p : ℕ} (hp : p < 350) : p.Prime ↔ p ∈ ps350 := by
  have hk : p / 10 ∈ List.range 35 := List.mem_range.mpr (by omega)
  have hi : p % 10 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp ps350_blocks_ok (p / 10) hk
  have hbi := List.all_eq_true.mp hb (p % 10) hi
  change ((isSmallPrimeTest350 (10 * (p / 10) + p % 10)) ==
    decide (10 * (p / 10) + p % 10 ∈ ps350)) = true at hbi
  rw [Nat.div_add_mod p 10, beq_iff_eq] at hbi
  have hiff : isSmallPrimeTest350 p = true ↔ p ∈ ps350 := by
    constructor
    · intro h1; rw [h1] at hbi; exact decide_eq_true_eq.mp hbi.symm
    · intro h2; rw [hbi]; exact decide_eq_true h2
  exact (prime_iff_smallTest350 hp).trans hiff

private lemma primesBelow_350_eq : Nat.primesBelow 350 = ps350.toFinset := by
  ext p
  simp only [Nat.mem_primesBelow, List.mem_toFinset]
  constructor
  · rintro ⟨hp1, hp2⟩
    exact (ps350_mem hp1).mp hp2
  · intro hp
    have hlt := ps350_lt p hp
    exact ⟨hlt, (ps350_mem hlt).mpr hp⟩

private noncomputable def rLo (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / ((p : ℝ) + 1)) * ((sLoNum p : ℝ) / (sLoDen p : ℝ)) ^ 2

private noncomputable def rHi (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / ((p : ℝ) + 1)) * ((sHiNum p : ℝ) / (sHiDen p : ℝ)) ^ 2

private lemma sLoDen_pos {p : ℕ} (hp : 2 ≤ p) : 0 < sLoDen p := by
  unfold sLoDen
  split_ifs
  · have hp4 : 4 ≤ p * p := by nlinarith
    exact pow_pos (by omega) p
  · exact pow_pos (by omega) 8

private lemma sHiDen_pos {p : ℕ} (hp : 2 ≤ p) : 0 < sHiDen p := by
  unfold sHiDen
  split_ifs
  · exact sLoDen_pos hp
  · exact mul_pos (by decide) (sLoDen_pos hp)

private lemma stepLo_bound (ps ls : List ℕ) (a : ℕ)
    (h : stepLo a ps ls = true) (hge : ∀ p ∈ ps, 2 ≤ p) :
    (ls.getLastD a : ℝ) ≤ (a : ℝ) * (ps.map rLo).prod := by
  induction ps generalizing ls a with
  | nil =>
    cases ls with
    | nil => simp
    | cons _ _ => simp [stepLo] at h
  | cons p ps ih =>
    cases ls with
    | nil => simp [stepLo] at h
    | cons l1 ls =>
      simp only [stepLo, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp2 : 2 ≤ p := hge p (by simp)
      have hden_pos : 0 < sLoDen p := sLoDen_pos hp2
      have hcast : ((p : ℝ) + 1) * (sLoDen p : ℝ) ^ 2 * (l1 : ℝ) ≤
          ((p : ℝ) - 1) * (sLoNum p : ℝ) ^ 2 * (a : ℝ) := by
        have hp1 : 1 ≤ p := by omega
        have hn : (((p + 1) * (sLoDen p) ^ 2 * l1 : ℕ) : ℝ) ≤
            (((p - 1) * (sLoNum p) ^ 2 * a : ℕ) : ℝ) := Nat.cast_le.mpr h.1
        push_cast [Nat.cast_sub hp1] at hn
        exact hn
      have hstep : (l1 : ℝ) ≤ (a : ℝ) * rLo p := by
        have hpos1 : (0 : ℝ) < (p : ℝ) + 1 := by exact_mod_cast (by omega : 0 < p + 1)
        have hpos2 : (0 : ℝ) < (sLoDen p : ℝ) ^ 2 := by exact_mod_cast pow_pos hden_pos 2
        rw [show (a : ℝ) * rLo p =
            (((p : ℝ) - 1) * (sLoNum p : ℝ) ^ 2 * (a : ℝ)) / (((p : ℝ) + 1) * (sLoDen p : ℝ) ^ 2) by
          unfold rLo
          field_simp [hpos1.ne', show (sLoDen p : ℝ) ≠ 0 by positivity]]
        rw [le_div_iff₀ (mul_pos hpos1 hpos2)]
        linarith
      have hih := ih ls l1 h.2 (fun q hq => hge q (by simp [hq]))
      have hprod_nonneg : 0 ≤ (ps.map rLo).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hge q (by simp [hq])
        have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
        unfold rLo
        positivity
      rw [List.getLastD_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      exact hih.trans (mul_le_mul_of_nonneg_right hstep hprod_nonneg)

private lemma stepHi_bound (ps hs : List ℕ) (a : ℕ)
    (h : stepHi a ps hs = true) (hge : ∀ p ∈ ps, 2 ≤ p) :
    (a : ℝ) * (ps.map rHi).prod ≤ (hs.getLastD a : ℝ) := by
  induction ps generalizing hs a with
  | nil =>
    cases hs with
    | nil => simp
    | cons _ _ => simp [stepHi] at h
  | cons p ps ih =>
    cases hs with
    | nil => simp [stepHi] at h
    | cons h1 hs =>
      simp only [stepHi, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp2 : 2 ≤ p := hge p (by simp)
      have hden_pos : 0 < sHiDen p := sHiDen_pos hp2
      have hcast : ((p : ℝ) - 1) * (sHiNum p : ℝ) ^ 2 * (a : ℝ) ≤
          ((p : ℝ) + 1) * (sHiDen p : ℝ) ^ 2 * (h1 : ℝ) := by
        have hp1 : 1 ≤ p := by omega
        have hn : (((p - 1) * (sHiNum p) ^ 2 * a : ℕ) : ℝ) ≤
            (((p + 1) * (sHiDen p) ^ 2 * h1 : ℕ) : ℝ) := Nat.cast_le.mpr h.1
        push_cast [Nat.cast_sub hp1] at hn
        exact hn
      have hstep : (a : ℝ) * rHi p ≤ (h1 : ℝ) := by
        have hpos1 : (0 : ℝ) < (p : ℝ) + 1 := by exact_mod_cast (by omega : 0 < p + 1)
        have hpos2 : (0 : ℝ) < (sHiDen p : ℝ) ^ 2 := by exact_mod_cast pow_pos hden_pos 2
        rw [show (a : ℝ) * rHi p =
            (((p : ℝ) - 1) * (sHiNum p : ℝ) ^ 2 * (a : ℝ)) / (((p : ℝ) + 1) * (sHiDen p : ℝ) ^ 2) by
          unfold rHi
          field_simp [hpos1.ne', show (sHiDen p : ℝ) ≠ 0 by positivity]]
        rw [div_le_iff₀ (mul_pos hpos1 hpos2)]
        linarith
      have hih := ih hs h1 h.2 (fun q hq => hge q (by simp [hq]))
      have hprod_nonneg : 0 ≤ (ps.map rHi).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hge q (by simp [hq])
        have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
        unfold rHi
        positivity
      rw [List.getLastD_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hstep hprod_nonneg).trans hih

private lemma prod_list_le_prod_list (ps : List ℕ) (f g : ℕ → ℝ)
    (hf0 : ∀ p ∈ ps, 0 ≤ f p) (hfg : ∀ p ∈ ps, f p ≤ g p) :
    (ps.map f).prod ≤ (ps.map g).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := hfg p (by simp)
    have hp0 := hf0 p (by simp)
    have h2 := ih (fun q hq => hf0 q (by simp [hq])) (fun q hq => hfg q (by simp [hq]))
    have hps0 : 0 ≤ (ps.map f).prod := List.prod_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      exact hf0 q (by simp [hq])
    exact mul_le_mul h1 h2 hps0 (hp0.trans h1)

private lemma head_prod_bounds :
    (107252503763 : ℝ) / 100000000000 ≤ ∏ p ∈ Nat.primesBelow 350, R p ∧
      ∏ p ∈ Nat.primesBelow 350, R p ≤ (107252598087 : ℝ) / 100000000000 := by
  have hlo_b := stepLo_bound ps350 loVals 100000000000 stepLo_ok ps350_ge2
  have hhi_b := stepHi_bound ps350 hiVals 100000000000 stepHi_ok ps350_ge2
  have hlo_last : loVals.getLastD 100000000000 = 107252503763 := by decide
  have hhi_last : hiVals.getLastD 100000000000 = 107252598087 := by decide
  rw [hlo_last] at hlo_b
  rw [hhi_last] at hhi_b
  norm_num at hlo_b hhi_b
  have hprod_lo : (ps350.map rLo).prod ≤ ∏ p ∈ Nat.primesBelow 350, R p := by
    rw [primesBelow_350_eq, List.prod_toFinset _ ps350_nodup]
    refine prod_list_le_prod_list ps350 rLo R ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast ps350_ge2 p hp
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      unfold rLo
      positivity
    · intro p hp
      have hlt := ps350_lt p hp
      have hpr : p.Prime := (ps350_mem hlt).mpr hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      unfold rLo R
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (sLo_le_S hpr) 2
  have hprod_hi : ∏ p ∈ Nat.primesBelow 350, R p ≤ (ps350.map rHi).prod := by
    rw [primesBelow_350_eq, List.prod_toFinset _ ps350_nodup]
    refine prod_list_le_prod_list ps350 R rHi ?_ ?_
    · intro p hp
      exact R_nonneg ((ps350_mem (ps350_lt p hp)).mpr hp)
    · intro p hp
      have hlt := ps350_lt p hp
      have hpr : p.Prime := (ps350_mem hlt).mpr hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      have hS_nonneg : 0 ≤ S p := by
        unfold S
        refine pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ?_)) p
        rw [inv_le_one_iff₀]; right; nlinarith
      unfold R rHi
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ hS_nonneg (S_le_sHi hpr) 2
  constructor
  · have h1 : (107252503763 : ℝ) / 100000000000 ≤ (ps350.map rLo).prod := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    exact h1.trans hprod_lo
  · have h2 : (ps350.map rHi).prod ≤ (107252598087 : ℝ) / 100000000000 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    exact hprod_hi.trans h2

theorem main_proof : type_of% @OMA.S_oeis_a328745.main := by
  let c : ℝ := (1 / 2 : ℝ) * ∑' d : ℕ, gTerm d
  refine ⟨c, ?_, ?_, tendsto_a_sum_div_sq⟩
  · have hc_nonneg : 0 ≤ c := by
      refine ge_of_tendsto tendsto_a_sum_div_sq (Eventually.of_forall fun N => ?_)
      positivity
    have hc_sq : 4 * c ^ 2 = (∑' d : ℕ, gTerm d) ^ 2 := by
      simp only [c]; ring
    obtain ⟨ht_lo, _⟩ := tail_bounds_ratio
    obtain ⟨hh_lo, _⟩ := head_prod_bounds
    have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hratio_lo : (107252503763 : ℝ) / 100000000000 ≤
        (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) := hh_lo.trans ht_lo
    rw [← hc_sq] at hratio_lo
    rw [le_div_iff₀ (by positivity)] at hratio_lo
    have hpi_sq_lt : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
    have hnum : (0.40373 : ℝ) ^ 2 * (4 * (3.141593 : ℝ) ^ 2 / 6) <
        (107252503763 : ℝ) / 100000000000 := by norm_num
    have hc2_gt : (0.40373 : ℝ) ^ 2 < c ^ 2 := by nlinarith
    nlinarith
  · have hc_nonneg : 0 ≤ c := by
      refine ge_of_tendsto tendsto_a_sum_div_sq (Eventually.of_forall fun N => ?_)
      positivity
    have hc_sq : 4 * c ^ 2 = (∑' d : ℕ, gTerm d) ^ 2 := by
      simp only [c]; ring
    obtain ⟨_, ht_hi⟩ := tail_bounds_ratio
    obtain ⟨_, hh_hi⟩ := head_prod_bounds
    have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hratio_hi : (∑' d : ℕ, gTerm d) ^ 2 / (6 / Real.pi ^ 2) ≤
        ((107252598087 : ℝ) / 100000000000) * ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) := by
      refine ht_hi.trans ?_
      exact mul_le_mul_of_nonneg_right hh_hi (by norm_num)
    rw [← hc_sq] at hratio_hi
    rw [div_le_iff₀ (by positivity)] at hratio_hi
    have hpi_sq_gt : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have h1 : c ^ 2 ≤ ((107252598087 : ℝ) / 100000000000) *
        ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) * (6 / (4 * Real.pi ^ 2)) := by
      rw [show ((107252598087 : ℝ) / 100000000000) *
          ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) * (6 / (4 * Real.pi ^ 2)) =
          (((107252598087 : ℝ) / 100000000000) *
            ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) * (6 / Real.pi ^ 2)) / 4 by ring]
      linarith
    have h2 : ((107252598087 : ℝ) / 100000000000) *
        ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) * (6 / (4 * Real.pi ^ 2)) <
        ((107252598087 : ℝ) / 100000000000) *
          ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) * (6 / (4 * (3.141592 : ℝ) ^ 2)) := by
      refine mul_lt_mul_of_pos_left ?_ (by norm_num)
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have hnum : ((107252598087 : ℝ) / 100000000000) *
        ((3 * (349 : ℝ) ^ 2) / (3 * (349 : ℝ) ^ 2 - 2)) * (6 / (4 * (3.141592 : ℝ) ^ 2)) <
        (0.40374 : ℝ) ^ 2 := by norm_num
    have hc2_lt : c ^ 2 < (0.40374 : ℝ) ^ 2 := by linarith
    nlinarith

end OeisA328745Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a328745.main :=
  OeisA328745Proof.main_proof
