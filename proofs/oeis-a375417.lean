import OMAStatements.S_oeis_a375417

namespace Proof_S_oeis_a375417

open OMA.S_oeis_a375417 ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Scaling the divisors of 20 gives a lower bound for the divisor sum.
private lemma abundant_mul_twenty {n : ℕ} (hn : 0 < n) (h : 20 ∣ n) :
    2 * n < σ 1 n := by
  obtain ⟨t, rfl⟩ := h
  have ht : 0 < t := by omega
  let emb : ℕ ↪ ℕ := ⟨fun d => d * t, fun _ _ h => Nat.eq_of_mul_eq_mul_right ht h⟩
  have hsub : (Nat.divisors 20).map emb ⊆ (20 * t).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hd).1 t, by omega⟩
  have hs := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_map] at hs
  change (∑ d ∈ Nat.divisors 20, d * t) ≤ _ at hs
  rw [← Finset.sum_mul, ← sigma_one_apply, ← sigma_one_apply] at hs
  have h20 : σ 1 20 = 42 := by decide
  rw [h20] at hs
  omega

private lemma abundant_suffix (p m : ℕ) (hm : 0 < m) (hd : 20 ∣ m) :
    2 * cat p m < σ 1 (cat p m) := by
  have hm20 := Nat.le_of_dvd hm hd
  have hl : 1 ≤ Nat.log 10 m := Nat.le_log_of_pow_le (by decide)
    (by simpa using (show 10 ≤ m by omega))
  have hp : 20 ∣ 10 ^ (Nat.log 10 m + 1) :=
    dvd_trans (show 20 ∣ 10 ^ 2 by decide) (pow_dvd_pow 10 (by omega))
  apply abundant_mul_twenty
  · unfold cat
    omega
  · exact dvd_add (dvd_mul_of_dvd_right hp p) hd

private lemma deficient_pow_two (i : ℕ) : σ 1 (2 ^ i) < 2 * 2 ^ i := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sigma_pow_five_bound (j : ℕ) : 4 * σ 1 (5 ^ j) ≤ 5 * 5 ^ j := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma deficient_divisor_decimal (d g : ℕ) (hg : g ∣ 20 * 10 ^ d)
    (h20 : ¬ 20 ∣ g) : σ 1 g < 2 * g := by
  have hsplit : 20 * 10 ^ d = 2 ^ (d + 2) * 5 ^ (d + 1) := by
    rw [pow_add, pow_add, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    ring
  rw [hsplit] at hg
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hg
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hb
  by_cases hj : j = 0
  · simpa [hj] using deficient_pow_two i
  have hi : i < 2 := by
    by_contra! hi
    apply h20
    exact mul_dvd_mul (pow_dvd_pow 2 hi) (pow_dvd_pow 5 (by omega : 1 ≤ j))
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (Nat.coprime_pow_primes i j Nat.prime_two (by decide) (by decide))]
  have hs := sigma_pow_five_bound j
  have hp : 0 < (5 : ℕ) ^ j := by positivity
  interval_cases i
  · simp only [pow_zero, sigma_one, one_mul]
    omega
  · have h2 : σ 1 2 = 3 := by decide
    simp only [pow_one, h2]
    omega

-- Removing the gcd makes the required residue class eligible for Dirichlet’s theorem.
private lemma exists_multiple_twenty_deficient (m B : ℕ) (hm : 0 < m) (h20 : ¬ 20 ∣ m) :
    ∃ p > B, 20 ∣ p ∧ σ 1 (cat p m) < 2 * cat p m := by
  let d := Nat.log 10 m + 1
  let M := 20 * 10 ^ d
  let g := Nat.gcd m M
  have hM : 0 < M := by dsimp [M]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left M hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m M
  have hgM : g ∣ M := Nat.gcd_dvd_right m M
  have hdef : σ 1 g < 2 * g :=
    deficient_divisor_decimal d g hgM (fun h => h20 (dvd_trans h hgm))
  have hq0 : M / g ≠ 0 := by
    have he := Nat.mul_div_cancel' hgM
    intro h
    rw [h, mul_zero] at he
    omega
  obtain ⟨q, hqB, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (m + M * B + g + σ 1 g) hq0 (Nat.coprime_div_gcd_div_gcd hg)
  have hbig : m + M * B < g * q := by
    have := Nat.le_mul_of_pos_left q hg
    omega
  have hscaled := hmod.symm.mul_left' g
  rw [Nat.mul_div_cancel' hgM, Nat.mul_div_cancel' hgm] at hscaled
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show m ≤ g * q by omega)).mp hscaled
  have he : g * q = m + M * t := by omega
  have hBt : B < t := by
    by_contra! hh
    have := Nat.mul_le_mul_left M hh
    omega
  have hc : cat (20 * t) m = g * q := by
    unfold cat
    change 20 * t * 10 ^ d + m = g * q
    rw [he]
    dsimp only [M]
    ring
  have hcop : g.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd hg h
      omega)).symm
  have hsq : σ 1 q = q + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hq)
  refine ⟨20 * t, by omega, dvd_mul_right 20 t, ?_⟩
  rw [hc, isMultiplicative_sigma.map_mul_of_coprime hcop, hsq, Nat.mul_add, Nat.mul_one]
  have hh := Nat.mul_le_mul_right q (show σ 1 g + 1 ≤ 2 * g by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hh
  omega

private lemma irrational_log_ratio : Irrational (Real.log 2 / Real.log 10) := by
  rintro ⟨r, hr⟩
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrat : (r.num : ℝ) / r.den = Real.log 2 / Real.log 10 := by
    simpa only [Rat.cast_def] using hr
  have he := (div_eq_div_iff hd.ne' hb.ne').mp hrat
  have hn : 0 < r.num := by
    exact_mod_cast (show (0 : ℝ) < (r.num : ℝ) by
      by_contra! h
      have hh := mul_nonpos_of_nonpos_of_nonneg h hb.le
      linarith only [hh, he, mul_pos ha hd])
  have hncast : (r.num.toNat : ℝ) = (r.num : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hn.le)
  have hl : Real.log ((2 : ℝ) ^ r.den) = Real.log ((10 : ℝ) ^ r.num.toNat) := by
    rw [Real.log_pow, Real.log_pow, hncast]
    linarith only [he]
  have hp : (2 : ℕ) ^ r.den = 10 ^ r.num.toNat := by
    exact_mod_cast (Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (by norm_num) _))
      (Set.mem_Ioi.mpr (pow_pos (by norm_num) _)) hl)
  have h5 : 5 ∣ (10 : ℕ) ^ r.num.toNat := by
    exact dvd_trans (show 5 ∣ (10 : ℕ) ^ 1 by decide)
      (pow_dvd_pow 10 (by omega))
  rw [← hp] at h5
  exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)

-- Density modulo log 10 puts arbitrarily large powers of 2 in the desired prefix interval.
private lemma exists_power_two_in_prefix (p B : ℕ) :
    ∃ n k : ℕ, B < k ∧ (10 * p + 1) * 10 ^ k < 2 ^ n ∧
      2 ^ n < (10 * p + 10) * 10 ^ k := by
  let A := Real.log 2
  let P := Real.log 10
  let L : ℝ := 10 * (p : ℝ) + 1
  let U : ℝ := 10 * (p : ℝ) + 10
  have hA : 0 < A := Real.log_pos (by norm_num)
  have hP : 0 < P := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hlu : Real.log L < Real.log U := Real.log_lt_log hL (by dsimp [L, U]; linarith)
  have : Fact (0 < P) := ⟨hP⟩
  have hd : DenseRange (fun i : ℕ => i • (↑A : AddCircle P)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irrational_log_ratio)
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log U + (B : ℝ) * P) / A)
  have hN' := (div_lt_iff₀ hA).mp hN
  let J := Set.Ioo (Real.log L - (N : ℝ) * A) (Real.log U - (N : ℝ) * A)
  let f : ℝ → AddCircle P := (↑)
  have ho : IsOpen (f '' J) := QuotientAddGroup.isOpenMap_coe J isOpen_Ioo
  have hJ : J.Nonempty := Set.nonempty_Ioo.mpr (by linarith)
  obtain ⟨j, x, hx, he⟩ := hd.exists_mem_open ho (hJ.image f)
  change (x : AddCircle P) = j • (↑A : AddCircle P) at he
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at he
  have hm : x ≡ (j : ℝ) * A [PMOD P] := (AddCommGroup.modEq_iff_eq_mod_zmultiples).mpr he
  obtain ⟨z, hz⟩ := AddCommGroup.modEq_iff_eq_add_zsmul.mp hm
  rw [zsmul_eq_mul] at hz
  change Real.log L - (N : ℝ) * A < x ∧ x < Real.log U - (N : ℝ) * A at hx
  have hj0 : 0 ≤ (j : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA.le
  have hzB : (B : ℤ) < z := by
    have hp : (B : ℝ) * P < (z : ℝ) * P := by linarith only [hz, hx.2, hN', hj0]
    exact_mod_cast (lt_of_mul_lt_mul_right hp hP.le)
  have hz0 : 0 ≤ z := by omega
  let k := z.toNat
  have hk : (k : ℝ) = (z : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hz0)
  have hkB : B < k := by dsimp [k]; omega
  let n := N + j
  have hne : (n : ℝ) * A = x + (N : ℝ) * A + (k : ℝ) * P := by
    rw [hk, Nat.cast_add]
    linarith only [hz]
  have hlow : Real.log (L * 10 ^ k) < Real.log ((2 : ℝ) ^ n) := by
    rw [Real.log_mul hL.ne' (by positivity), Real.log_pow, Real.log_pow]
    change Real.log L + (k : ℝ) * P < (n : ℝ) * A
    linarith only [hne, hx.1]
  have hhigh : Real.log ((2 : ℝ) ^ n) < Real.log (U * 10 ^ k) := by
    rw [Real.log_mul hU.ne' (by positivity), Real.log_pow, Real.log_pow]
    change (n : ℝ) * A < Real.log U + (k : ℝ) * P
    linarith only [hne, hx.2]
  refine ⟨n, k, hkB, ?_, ?_⟩
  · have hl := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlow
    dsimp [L] at hl
    exact_mod_cast hl
  · have hh := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hhigh
    dsimp [U] at hh
    exact_mod_cast hh

private lemma exists_deficient_suffix (p B : ℕ) :
    ∃ m > B, σ 1 (cat p m) < 2 * cat p m := by
  obtain ⟨n, k, hk, hlo, hhi⟩ := exists_power_two_in_prefix p B
  have hlo' : p * 10 ^ (k + 1) + 10 ^ k < 2 ^ n := by
    calc
      _ = (10 * p + 1) * 10 ^ k := by rw [pow_succ]; ring
      _ < _ := hlo
  have hhi' : 2 ^ n < p * 10 ^ (k + 1) + 10 ^ (k + 1) := by
    calc
      _ < (10 * p + 10) * 10 ^ k := hhi
      _ = _ := by rw [pow_succ]; ring
  let m := 2 ^ n - p * 10 ^ (k + 1)
  have hmlo : 10 ^ k < m := by dsimp [m]; omega
  have hmhi : m < 10 ^ (k + 1) := by dsimp [m]; omega
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow hmlo.le hmhi
  have hc : cat p m = 2 ^ n := by unfold cat; rw [hlog]; dsimp [m]; omega
  have hpow : k < (10 : ℕ) ^ k := Nat.lt_pow_self (by decide)
  refine ⟨m, by omega, ?_⟩
  rw [hc]
  exact deficient_pow_two n
private noncomputable def term (k : ℕ) : ℕ := a (k + 1)

private def candidates (k : ℕ) : Set ℕ :=
  {m | m ∉ build k ∧ Cond (k + 1) (term k) m}

private lemma term_eq_getD (k : ℕ) : term k = (build k).getD k 0 := by
  simp [term, a]

private lemma build_succ_eq (k : ℕ) : build (k + 1) = build k ++ [sInf (candidates k)] := by
  rw [build]
  simp only [candidates, term_eq_getD]

private lemma length_build (k : ℕ) : (build k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build_succ_eq, ih]

private lemma term_succ_eq (k : ℕ) : term (k + 1) = sInf (candidates k) := by
  rw [term_eq_getD, build_succ_eq, List.getD_append_right _ _ _ _ (by rw [length_build]),
    length_build, Nat.sub_self]
  rfl

private lemma getD_build {i k : ℕ} (h : i ≤ k) : (build k).getD i 0 = term i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact (term_eq_getD 0).symm
  | succ k ih =>
    by_cases hi : i = k + 1
    · subst i
      exact (term_eq_getD _).symm
    · rw [build_succ_eq, List.getD_append _ _ _ _ (by rw [length_build]; omega)]
      exact ih (by omega)

private lemma build_getElem {i k : ℕ} (hi : i < (build k).length) :
    (build k)[i] = term i := by
  have hh : i ≤ k := by rw [length_build] at hi; omega
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using getD_build hh

private lemma term_mem_build {i k : ℕ} (h : i ≤ k) : term i ∈ build k := by
  have hi : i < (build k).length := by rw [length_build]; omega
  exact List.mem_iff_getElem.mpr ⟨i, hi, build_getElem hi⟩

private lemma le_list_sum_of_mem {m : ℕ} {l : List ℕ} (h : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rw [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

private lemma exists_cond_above (n p B : ℕ) : ∃ m > B, Cond n p m := by
  by_cases h : n % 2 = 1
  · refine ⟨20 * (B + 1), by omega, ?_⟩
    rw [Cond, if_pos h]
    exact abundant_suffix p _ (by omega) (dvd_mul_right _ _)
  · obtain ⟨m, hm, hd⟩ := exists_deficient_suffix p B
    exact ⟨m, hm, by rwa [Cond, if_neg h]⟩

private lemma candidates_nonempty (k : ℕ) : (candidates k).Nonempty := by
  obtain ⟨m, hm, hc⟩ := exists_cond_above (k + 1) (term k) (build k).sum
  exact ⟨m, fun h => hm.not_ge (le_list_sum_of_mem h), hc⟩

private lemma term_succ_valid (k : ℕ) : term (k + 1) ∈ candidates k := by
  rw [term_succ_eq]
  exact Nat.sInf_mem (candidates_nonempty k)

private lemma build_nodup (k : ℕ) : (build k).Nodup := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rw [build_succ_eq, ← term_succ_eq, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy he
    simp only [List.mem_singleton] at hy
    exact (term_succ_valid k).1 ((he.trans hy) ▸ hx)

private lemma term_injective : Function.Injective term := by
  intro i j h
  let k := max i j
  have hi : i < (build k).length := by rw [length_build]; exact Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < (build k).length := by rw [length_build]; exact Nat.lt_succ_of_le (le_max_right i j)
  apply ((build_nodup k).getElem_inj_iff (hi := hi) (hj := hj)).mp
  rw [build_getElem hi, build_getElem hj, h]

-- A missed term would force infinitely many distinct selections below a fixed bound.
private lemma appears_of_infinite (m : ℕ)
    (hinf : {k : ℕ | Cond (k + 1) (term k) m}.Infinite) : ∃ k, term k = m := by
  by_contra! hmiss
  have hf : ((fun k : ℕ => term (k + 1)) '' {k : ℕ | Cond (k + 1) (term k) m}).Finite := by
    apply (Set.finite_le_nat m).subset
    rintro _ ⟨k, hc, rfl⟩
    have hnot : m ∉ build k := by
      intro hm
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
      exact hmiss i ((build_getElem hi).symm.trans he)
    exact (term_succ_eq k).trans_le (Nat.sInf_le (show m ∈ candidates k from ⟨hnot, hc⟩))
  exact hinf (hf.of_finite_image (term_injective.comp Nat.succ_injective).injOn)

private lemma appears_twenty {m : ℕ} (hm : 0 < m) (hd : 20 ∣ m) : ∃ k, term k = m := by
  apply appears_of_infinite
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 * i)
    (fun x y he => by change 2 * x = 2 * y at he; omega) ?_
  intro i
  change Cond (2 * i + 1) (term (2 * i)) m
  rw [Cond, if_pos (by omega : (2 * i + 1) % 2 = 1)]
  exact abundant_suffix _ _ hm hd

private lemma term_zero : term 0 = 1 := rfl

private lemma deficient_after_twenty {k p m : ℕ} (hk : term k = p) (hp : 0 < p)
    (hd : 20 ∣ p) (hc : σ 1 (cat p m) < 2 * cat p m) : Cond (k + 1) (term k) m := by
  have hpar : (k + 1) % 2 ≠ 1 := by
    intro hpar
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [term_zero] at hk
      subst p
      exact (by decide : ¬ 20 ∣ 1) hd
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hv : Cond (i + 1) (term i) (term (i + 1)) := (term_succ_valid i).2
    rw [hk, Cond, if_neg (by omega : (i + 1) % 2 ≠ 1)] at hv
    exact (abundant_suffix _ _ hp hd).asymm hv
  rwa [hk, Cond, if_neg hpar]

private lemma appears_positive (m : ℕ) (hm : 0 < m) : ∃ k, term k = m := by
  by_cases hd : 20 ∣ m
  · exact appears_twenty hm hd
  apply appears_of_infinite
  intro hf
  obtain ⟨B, hB⟩ := (hf.image term).bddAbove
  obtain ⟨p, hpB, hp20, hpdef⟩ := exists_multiple_twenty_deficient m B hm hd
  have hp : 0 < p := by omega
  obtain ⟨k, hk⟩ := appears_twenty hp hp20
  have hcond := deficient_after_twenty hk hp hp20 hpdef
  exact hpB.not_ge (hB ⟨k, hcond, hk⟩)

private lemma term_succ_of_least {k m : ℕ} (hm : m ∈ candidates k)
    (hmin : ∀ i < m, i ∉ candidates k) : term (k + 1) = m := by
  have hle := Nat.sInf_le hm
  rw [← term_succ_eq] at hle
  exact le_antisymm hle (le_of_not_gt fun h => hmin _ h (term_succ_valid k))

private lemma appears_zero : ∃ k, term k = 0 := by
  have hc12 : Cond 1 1 2 := by
    change 2 * cat 1 2 < σ 1 (cat 1 2)
    decide
  have hc10 : ¬ Cond 1 1 0 := by
    change ¬ 2 * cat 1 0 < σ 1 (cat 1 0)
    decide
  have hc23 : Cond 2 2 3 := by
    change σ 1 (cat 2 3) < 2 * cat 2 3
    decide
  have hc20 : ¬ Cond 2 2 0 := by
    change ¬ σ 1 (cat 2 0) < 2 * cat 2 0
    decide
  have hc30 : Cond 3 3 0 := by
    change 2 * cat 3 0 < σ 1 (cat 3 0)
    decide
  have h1 : term 1 = 2 := by
    apply term_succ_of_least
    · exact ⟨by simp [build], by simpa only [term_zero] using hc12⟩
    · intro i hi hh
      interval_cases i
      · exact hc10 (by simpa only [term_zero] using hh.2)
      · exact hh.1 (by simp [build])
  have hb1 : build 1 = [1, 2] := by
    rw [build_succ_eq, ← term_succ_eq, h1]
    rfl
  have h2 : term 2 = 3 := by
    apply term_succ_of_least
    · exact ⟨by rw [hb1]; decide, by simpa only [h1] using hc23⟩
    · intro i hi hh
      interval_cases i
      · exact hc20 (by simpa only [h1] using hh.2)
      · exact hh.1 (by rw [hb1]; decide)
      · exact hh.1 (by rw [hb1]; decide)
  have hb2 : build 2 = [1, 2, 3] := by
    rw [build_succ_eq, ← term_succ_eq, hb1, h2]
    rfl
  refine ⟨3, ?_⟩
  apply term_succ_of_least
  · exact ⟨by rw [hb2]; decide, by simpa only [h2] using hc30⟩
  · intro i hi
    omega

end Proof_S_oeis_a375417

theorem OMA.solution : type_of% @OMA.S_oeis_a375417.main := by
  refine ⟨Proof_S_oeis_a375417.term_injective, ?_⟩
  intro m
  cases m with
  | zero => exact Proof_S_oeis_a375417.appears_zero
  | succ m => exact Proof_S_oeis_a375417.appears_positive _ (Nat.succ_pos _)
