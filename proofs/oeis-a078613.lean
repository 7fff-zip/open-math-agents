import OMAStatements.S_oeis_a078613
import Mathlib

-- Credit: @jsnider3

/-!
Refutation of the conjecture that the terms have positive density (`a n ~ c n`, `c` around 4).
Let `D m` be the number of distinct prime factors `1 mod 4` minus the number `3 mod 4`. Under the
weights `m ^ (-s)`, every nontrivial Fourier coefficient of `D` tends to `0` as `s` decreases to `1`,
because each odd prime contributes an Euler factor of modulus at most `exp (-(2 - |1 + z|) p ^ (-s))`
and the sum of prime reciprocals diverges. So the Dirichlet density of `{D = 0}` is `0`, while a limit
`a n / (n + 1) -> c > 0` would make it positive. (Counts: 242055 terms up to `10^6`, 2365718 up to
`10^7`; the density decays like `1 / sqrt (log log N)`.)
-/

namespace OMAproof
open Filter Finset Real Topology
open OMA.S_oeis_a078613

def delta (n : ℕ) : ℤ :=
  ((n.primeFactors.filter (fun p => p % 4 = 1)).card : ℤ) -
    (n.primeFactors.filter (fun p => p % 4 = 3)).card

lemma delta_mul {m n : ℕ} (h : m.Coprime n) : delta (m*n) = delta m + delta n := by
  have disj (c : ℕ) : Disjoint (m.primeFactors.filter (fun p => p%4=c))
      (n.primeFactors.filter (fun p => p%4=c)) :=
    h.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)
  simp [delta,h.primeFactors_mul,filter_union,card_union_of_disjoint (disj _)]
  ring

lemma delta_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : delta (p^(k+1)) = delta p := by
  simp [delta,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,hp.primeFactors]

lemma delta_odd_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    delta p = 1 ∨ delta p = -1 := by
  have h := hp.odd_of_ne_two h2
  obtain ⟨k,hk⟩ := h
  have hh : p%4 = 1 ∨ p%4 = 3 := by omega
  rcases hh with hh | hh <;> simp [delta,hp.primeFactors,filter_singleton,hh]

noncomputable def wt (s : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-s)
noncomputable def term (s : ℝ) (z : ℂ) (n : ℕ) : ℂ := wt s n * z ^ delta n
noncomputable def series (s : ℝ) (z : ℂ) := ∑' n : ℕ, term s z n
noncomputable def ratio (s : ℝ) (z : ℂ) := series s z / series s 1

lemma wt_nn (s : ℝ) (n : ℕ) : 0 ≤ wt s n := Real.rpow_nonneg (by positivity) _
lemma wt_sum {s : ℝ} (hs : 1 < s) : Summable (wt s) := Real.summable_nat_rpow.mpr (by linarith)
lemma wt_pp (s : ℝ) (p k : ℕ) : wt s (p^k) = (wt s p)^k := by
  simp only [wt,Nat.cast_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]

lemma wt_lt {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) : wt s p ≤ 1/2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ _ := by rw [Real.rpow_neg_one,inv_eq_one_div]; gcongr

lemma term_norm (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖term s z n‖ = wt s n := by
  simp [term,norm_zpow,hz,abs_of_nonneg (wt_nn s n)]

lemma term_sum {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (term s z) := by
  apply Summable.of_norm
  simpa only [term_norm s hz] using wt_sum hs

lemma euler {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, ∑' k : ℕ, term s z (p^k))
      atTop (𝓝 (series s z)) := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  apply EulerProduct.eulerProduct
  · simp [term,wt,delta]
  · intro m n h
    simp [term,wt,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),delta_mul h,zpow_add₀ hz0]
    ring
  · simpa only [term_norm s hz] using wt_sum hs
  · simp [term,wt,Real.zero_rpow (by linarith : -s ≠ 0)]

lemma real_series (s : ℝ) : series s 1 = ((∑' n : ℕ, wt s n : ℝ) : ℂ) := by
  simp [series,term,Complex.ofReal_tsum]
lemma denom_pos {s : ℝ} (hs : 1 < s) : 0 < ∑' n : ℕ, wt s n :=
  (wt_sum hs).tsum_pos (wt_nn s) 1 (by simp [wt])
lemma denom_ne {s : ℝ} (hs : 1 < s) : series s 1 ≠ 0 := by
  rw [real_series]; exact_mod_cast (denom_pos hs).ne'

noncomputable def factor (s : ℝ) (z : ℂ) (p : ℕ) : ℂ :=
  1 - wt s p + wt s p * z ^ delta p

lemma local_sum {s : ℝ} (hs : 1 < s) (z : ℂ) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, term s z (p^k)) = factor s z p / (1 - wt s p) := by
  let a : ℂ := wt s p
  have ha : ‖a‖ < 1 := by
    simp only [a,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wt_nn _ _)]
    linarith [wt_lt hs.le hp]
  have hne : 1-a ≠ 0 := by
    intro h
    have h1 : a=1 := by linear_combination -h
    simp [h1] at ha
  have hgeom := hasSum_geometric_of_norm_lt_one ha
  have hshift : HasSum (fun k : ℕ => term s z (p^(k+1))) (a * z^delta p * (1-a)⁻¹) := by
    apply (hgeom.mul_left (a * z ^ delta p)).congr_fun
    intro k
    simp only [term,wt_pp,delta_pp hp,Complex.ofReal_pow,a]; rw [pow_succ]; ring
  have h0 := (hasSum_nat_add_iff (f := fun k => term s z (p^k)) 1).mp hshift
  rw [h0.tsum_eq]
  simp only [sum_range_one,pow_zero,term,wt,delta, Nat.primeFactors_one, filter_empty,
    card_empty,Nat.cast_zero,sub_self,zpow_zero,Nat.cast_one,Real.one_rpow,Complex.ofReal_one,mul_one]
  change a * z ^ delta p * (1-a)⁻¹ + 1 = (1-a+a*z^delta p)/(1-a)
  field_simp; ring

lemma factor_tendsto {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, factor s z p) atTop (𝓝 (ratio s z)) := by
  apply ((euler hs hz).div (euler hs (norm_one : ‖(1:ℂ)‖=1)) (denom_ne hs)).congr
  intro n
  simp only [Pi.div_apply]
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primesBelow hp
  rw [local_sum hs _ pp,local_sum hs _ pp]
  have hne : (1:ℂ) - wt s p ≠ 0 := by
    exact_mod_cast (by linarith [wt_lt hs.le pp] : (1:ℝ) - wt s p ≠ 0)
  simp [factor,hne]

lemma gap_pos {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) : 0 < 2 - ‖1+z‖ := by
  have hle := norm_add_le (1:ℂ) z
  rw [hz,norm_one] at hle
  have hlt : ‖1+z‖ ≠ ‖(1:ℂ)‖ + ‖z‖ := by
    intro eq
    have h := norm_add_eq_iff_real.mp eq
    simp [hz] at h
    exact hne h.symm
  simp [hz] at hlt
  linarith [lt_of_le_of_ne hle hlt]

noncomputable def skipTwo (s : ℝ) (p : ℕ) := if p=2 then 0 else wt s p

lemma factor_bound {s : ℝ} (hs : 1 ≤ s) {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : p.Prime) :
    ‖factor s z p‖ ≤ exp (-(2 - ‖1+z‖) * skipTwo s p) := by
  by_cases h2 : p=2
  · subst p
    have h : delta 2 = 0 := by norm_num [delta,Nat.prime_two.primeFactors,filter_singleton]
    simp [factor,h,skipTwo]
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have he : ‖1 + z ^ delta p‖ = ‖1+z‖ := by
    rcases delta_odd_prime hp h2 with h | h
    · simp [h]
    · rw [h,zpow_neg_one,show 1 + z⁻¹ = (1+z)*z⁻¹ by field_simp; ring]
      simp [hz]
  let q := wt s p
  have hq := wt_nn s p
  have hlt := wt_lt hs hp
  have hrepr : factor s z p = ((1-2*q : ℝ) : ℂ) + (q : ℂ) * (1 + z ^ delta p) := by
    simp [factor,q]; ring
  have h := norm_add_le (((1-2*q : ℝ) : ℂ)) ((q:ℂ)*(1+z^delta p))
  rw [hrepr]
  apply h.trans
  rw [norm_mul,he,Complex.norm_real,Complex.norm_real]
  simp only [Real.norm_eq_abs,skipTwo,if_neg h2]
  change |1-2*q| + |q| * ‖1+z‖ ≤ _
  rw [abs_of_nonneg (by dsimp [q]; linarith), abs_of_nonneg hq]
  change _ ≤ exp (-(2-‖1+z‖)*q)
  linarith [Real.add_one_le_exp (-(2-‖1+z‖)*q)]

lemma prime_weight_diverges :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, skipTwo 1 p) atTop atTop := by
  let f := fun p : ℕ => if p.Prime then skipTwo 1 p else 0
  have h : ¬ Summable f := by
    intro hf
    apply not_summable_one_div_on_primes
    apply (summable_congr_atTop ?_).mp hf
    filter_upwards [eventually_ge_atTop 3] with p hp
    have h2 : p ≠ 2 := by omega
    by_cases h : p.Prime <;> simp [f,h,skipTwo,h2,Set.indicator,wt,Real.rpow_neg_one,one_div]
  have hh := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := f)
    (fun p => by dsimp [f,skipTwo]; split_ifs <;> first | exact wt_nn _ _ | positivity)).mp h
  simpa only [Nat.primesBelow,sum_filter,f] using hh

lemma ratio_bound {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (K : ℕ) :
    ‖ratio s z‖ ≤ exp (-(2-‖1+z‖) * ∑ p ∈ K.primesBelow, skipTwo s p) := by
  apply le_of_tendsto (factor_tendsto hs hz).norm
  filter_upwards [eventually_ge_atTop K] with N hn
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ N.primesBelow, exp (-(2-‖1+z‖)*skipTwo s p) :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp => factor_bound hs.le hz (Nat.prime_of_mem_primesBelow hp))
    _ = _ := by rw [← Real.exp_sum, ← mul_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (gap_pos hz hne).le)
      apply sum_le_sum_of_subset_of_nonneg (Nat.primesBelow_mono hn)
      intro p _ _
      simp only [skipTwo]; split <;> first | exact wt_nn _ _ | positivity

lemma ratio_vanish {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun s : ℝ => ratio s z) (𝓝[>] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := 2 - ‖1+z‖
  have hc : 0 < c := gap_pos hz hne
  have hdiv := prime_weight_diverges.const_mul_atTop hc
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  obtain ⟨K,hK⟩ := (hlim.eventually_lt_const hε).exists
  change exp (-(c * ∑ p ∈ K.primesBelow, skipTwo 1 p)) < ε at hK
  have hcont : ContinuousAt (fun s : ℝ => exp (-(c * ∑ p ∈ K.primesBelow, skipTwo s p))) 1 := by
    apply Real.continuous_exp.continuousAt.comp
    apply ContinuousAt.neg
    apply ContinuousAt.const_mul
    apply tendsto_finsetSum
    intro p hp
    by_cases h2 : p=2
    · simp [skipTwo,h2]
    · simp only [skipTwo,if_neg h2,wt]
      have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).ne_zero
      change ContinuousAt (fun s : ℝ => (p:ℝ)^(-s)) 1
      fun_prop
  filter_upwards [self_mem_nhdsWithin, (hcont.tendsto.eventually_lt_const hK).filter_mono nhdsWithin_le_nhds] with s hs he
  rw [dist_zero_right]
  exact (ratio_bound hs hz hne K).trans_lt (by rw [neg_mul]; exact he)

lemma infinite_terms : (Set.ofPred (· ∈ termSet)).Infinite := by
  apply (Set.infinite_range_of_injective (Nat.pow_right_injective (by decide : 1 < 2))).mono
  rintro _ ⟨k,rfl⟩
  change 1 ≤ 2^k ∧ _
  refine ⟨Nat.one_le_pow _ _ (by decide), ?_⟩
  cases k <;> simp [Nat.primeFactors_pow_succ,Nat.prime_two.primeFactors,filter_singleton]

lemma term_info (n : ℕ) : 0 < a n ∧ delta (a n) = 0 := by
  have hm := Nat.nth_mem_of_infinite infinite_terms n
  change 1 ≤ a n ∧ _ at hm
  exact ⟨hm.1, by unfold delta a; rw [hm.2]; simp⟩

lemma lower_mass {C s : ℝ} (hC : 1 ≤ C) (hbound : ∀ n, (a n : ℝ) ≤ C * (n+1 : ℝ))
    (hs : 1 < s) (hs' : s ≤ 2) :
    C ^ (-2 : ℝ) * ∑' n : ℕ, wt s n ≤ ∑' n : ℕ, wt s (a n) := by
  have hsum := wt_sum hs
  have ha : Function.Injective a := (Nat.nth_strictMono infinite_terms).injective
  have hshift : (∑' n : ℕ, wt s (n+1)) = ∑' n : ℕ, wt s n := by
    rw [hsum.tsum_eq_zero_add]; simp [wt,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [← hshift, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((hsum.comp_injective Nat.succ_injective).mul_left _) (hsum.comp_injective ha)
  intro n
  have H := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (term_info n).1 : 0 < (a n : ℝ)) (hbound n)
    (by linarith : -s ≤ 0)
  rw [Real.mul_rpow (by linarith) (by positivity)] at H
  refine le_trans ?_ H
  change C ^ (-2:ℝ) * wt s (n+1) ≤ _
  simp only [wt,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  exact Real.rpow_le_rpow_of_exponent_le hC (by linarith)

lemma commute_exp (z : ℂ) (k : ℤ) (i : ℕ) : (z^i)^k = (z^k)^i := by
  cases k <;> simp [zpow_negSucc] <;> group

noncomputable def major (M : ℕ) (s : ℝ) (z : ℂ) (n : ℕ) : ℝ :=
  (∑ j ∈ range M, term s (z^j) n).re

lemma major_eval (M : ℕ) {z : ℂ} (hz : z^M=1) (s : ℝ) (n : ℕ) :
    major M s z n = if z ^ delta n = 1 then M * wt s n else 0 := by
  unfold major
  simp only [term,commute_exp z,← mul_sum]
  by_cases h : z ^ delta n = 1
  · simp [h,mul_comm]
  · have hpow : (z^delta n)^M=1 := by rw [← commute_exp,hz,one_zpow]
    have he : ∑ i ∈ range M, (z^delta n)^i = 0 := by
      have he := geom_sum_mul (z^delta n) M
      rw [hpow,sub_self] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)
    simp [h,he]

lemma lower_major {C s : ℝ} (hC : 1 ≤ C) (hbound : ∀ n, (a n : ℝ) ≤ C*(n+1 : ℝ))
    (hs : 1 < s) (hs' : s ≤ 2) (M : ℕ) {z : ℂ} (hz : z^M = 1) (hnorm : ‖z‖=1) :
    M * C ^ (-2:ℝ) ≤ (∑ j ∈ range M, ratio s (z^j)).re := by
  have hm (n : ℕ) := major_eval M hz s n
  have hm0 (n : ℕ) : 0 ≤ major M s z n := by rw [hm]; split <;> first | exact mul_nonneg (by positivity) (wt_nn _ _) | positivity
  have hms : Summable (major M s z) := by
    apply Summable.of_nonneg_of_le hm0 _ ((wt_sum hs).mul_left (M:ℝ))
    intro n; rw [hm]; split <;> first | exact le_rfl | exact mul_nonneg (by positivity) (wt_nn _ _)
  have ha : Function.Injective a := (Nat.nth_strictMono infinite_terms).injective
  have H := tsum_comp_le_tsum_of_inj hms hm0 ha
  have heq : (major M s z ∘ a) = fun n => (M:ℝ) * wt s (a n) := by
    funext n; simp [hm, (term_info n).2]
  rw [heq,tsum_mul_left] at H
  have hseries (j : ℕ) : Summable (term s (z^j)) := term_sum hs (by simp [hnorm])
  have hbig := mul_le_mul_of_nonneg_left (lower_mass hC hbound hs hs') (Nat.cast_nonneg M)
  have hsum : ∑' n, major M s z n = (∑ j ∈ range M, series s (z^j)).re := by
    unfold major series
    rw [← Summable.tsum_finsetSum (fun j _ => hseries j),Complex.re_tsum]
    exact summable_sum fun j _ => hseries j
  rw [hsum] at H
  simp only [ratio,← sum_div,real_series,Complex.div_ofReal_re]
  apply (le_div_iff₀ (denom_pos hs)).mpr
  linarith [hbig.trans H]

lemma frequency_limit (M : ℕ) (hM : 0 < M) {z : ℂ} (hz : IsPrimitiveRoot z M) :
    Tendsto (fun s : ℝ => (∑ j ∈ range M, ratio s (z^j)).re) (𝓝[>] 1) (𝓝 1) := by
  have h (j : ℕ) (hj : j ∈ range M) :
      Tendsto (fun s : ℝ => ratio s (z^j)) (𝓝[>] 1) (𝓝 (if j=0 then (1:ℂ) else 0)) := by
    by_cases h0 : j=0
    · subst j
      simp only [pow_zero,if_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [ratio,denom_ne hs]
    · rw [if_neg h0]
      apply ratio_vanish (by simp [hz.norm'_eq_one hM.ne'])
      exact fun hh => (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ((hz.pow_eq_one_iff_dvd _).mp hh)).not_gt (mem_range.mp hj)
  have H := tendsto_finsetSum (range M) h
  simpa [hM,Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp H

end OMAproof
open OMAproof OMA.S_oeis_a078613 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078613.main) := by
  rintro ⟨c,hc,hlim⟩
  obtain ⟨b,hb⟩ := hlim.bddAbove_range
  let C := max 1 b
  have hC : 1 ≤ C := le_max_left _ _
  have hbound (n : ℕ) : (a n : ℝ) ≤ C * (n+1 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact (hb (Set.mem_range_self n)).trans (le_max_right _ _)
  have hp : 0 < C ^ (-2:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / C^(-2:ℝ))
  have hM' := (div_lt_iff₀ hp).mp hM
  have hM0 : 0 < M := by
    by_contra! h
    have hh : M = 0 := by omega
    norm_num [hh] at hM'
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp _ hM0.ne'
  have bad : M * C^(-2:ℝ) ≤ 1 := by
    apply ge_of_tendsto (frequency_limit M hM0 hz)
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ s : ℝ in 𝓝[>] 1, s < 2 from nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1:ℝ) < 2)))] with s hs hs'
    exact lower_major hC hbound hs hs'.le M hz.pow_eq_one (hz.norm'_eq_one hM0.ne')
  linarith
